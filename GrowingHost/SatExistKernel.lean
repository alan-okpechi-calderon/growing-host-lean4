/-
  GrowingHost/SatExistKernel.lean

  Gaussian kernel calculus on ℝ^d = EuclideanSpace ℝ (Fin d), for the construction of the static
  radial Fisher–KPP solution (piece M1 of `hstat`).

  The heat semigroup is written in scaled form
      P_τ h (x) = ∫ φ(w) h(x - √τ w) dw,     φ(w) = (4π)^{-d/2} e^{-|w|²/4},
  and every derivative is computed by moving the parameter into the kernel (translation or
  dilation of the integration variable), so that only derivatives of the explicit kernels
  φ, ψ₁, ψ₂, ψ_Δ are needed and the datum h is only bounded and continuous.

  Zero `sorry`, zero `axiom`.
-/
import Mathlib

open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatExist

/-- The ambient space ℝ^d. -/
abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ### Gaussian integrability -/

lemma integrable_gauss (b : ℝ) (hb : 0 < b) :
    Integrable (fun w : Sp d => Real.exp (-b * ‖w‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

lemma sq_mul_exp_le (x : ℝ) : x ^ 2 * Real.exp (-x ^ 2 / 8) ≤ 16 * Real.exp (-x ^ 2 / 16) := by
  have h1 : x ^ 2 / 16 + 1 ≤ Real.exp (x ^ 2 / 16) := Real.add_one_le_exp _
  have h2 : Real.exp (-x ^ 2 / 8) = Real.exp (-x ^ 2 / 16) * Real.exp (-x ^ 2 / 16) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x ^ 2 / 16) * Real.exp (-x ^ 2 / 16) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hp := Real.exp_pos (-x ^ 2 / 16)
  rw [h2]
  calc x ^ 2 * (Real.exp (-x ^ 2 / 16) * Real.exp (-x ^ 2 / 16))
      ≤ 16 * (Real.exp (x ^ 2 / 16)) * (Real.exp (-x ^ 2 / 16) * Real.exp (-x ^ 2 / 16)) := by
        gcongr; nlinarith
    _ = 16 * Real.exp (-x ^ 2 / 16) := by
        rw [show 16 * Real.exp (x ^ 2 / 16) * (Real.exp (-x ^ 2 / 16) * Real.exp (-x ^ 2 / 16))
          = 16 * (Real.exp (x ^ 2 / 16) * Real.exp (-x ^ 2 / 16)) * Real.exp (-x ^ 2 / 16) by ring,
          h3]; ring

/-- The dominating functions used throughout: (A + B|w|²) e^{-|w|²/8}. -/
lemma integrable_dom (A B : ℝ) :
    Integrable (fun w : Sp d => (A + B * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 8)) := by
  have h8 : Integrable (fun w : Sp d => Real.exp (-‖w‖ ^ 2 / 8)) := by
    have := integrable_gauss (d := d) (1 / 8) (by norm_num)
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only; congr 1; ring
  have h16 : Integrable (fun w : Sp d => Real.exp (-‖w‖ ^ 2 / 16)) := by
    have := integrable_gauss (d := d) (1 / 16) (by norm_num)
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only; congr 1; ring
  have hsq : Integrable (fun w : Sp d => ‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 8)) := by
    refine (h16.const_mul 16).mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact (by fun_prop : Continuous fun w : Sp d => ‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 8)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact sq_mul_exp_le ‖w‖
  have := (h8.const_mul A).add (hsq.const_mul B)
  refine this.congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply]; ring

/-- Shifted Gaussian bound. -/
lemma shift_bound (w b : Sp d) {R : ℝ} (hb : ‖b‖ ≤ R) :
    (1 + ‖w + b‖ ^ 2) * Real.exp (-‖w + b‖ ^ 2 / 4) ≤
      Real.exp (R ^ 2 / 4) * ((1 + 2 * R ^ 2) + 2 * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 8) := by
  have hR : 0 ≤ R := (norm_nonneg b).trans hb
  have hb2 : ‖b‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
  have t1 : ‖w + b‖ ≤ ‖w‖ + ‖b‖ := norm_add_le w b
  have t2 : ‖w‖ ≤ ‖w + b‖ + ‖b‖ := by
    have := norm_sub_le (w + b) b; simpa using this
  have hnb := norm_nonneg b
  have hnw := norm_nonneg w
  have hnwb := norm_nonneg (w + b)
  have s1 : ‖w + b‖ ^ 2 ≤ (‖w‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ hnwb t1 2
  have s2 : ‖w‖ ^ 2 ≤ (‖w + b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ hnw t2 2
  have e1 : ‖w + b‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (‖w‖ - ‖b‖)]
  have e2 : ‖w‖ ^ 2 ≤ 2 * ‖w + b‖ ^ 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (‖w + b‖ - ‖b‖)]
  have ex : Real.exp (-‖w + b‖ ^ 2 / 4) ≤ Real.exp (R ^ 2 / 4) * Real.exp (-‖w‖ ^ 2 / 8) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  calc (1 + ‖w + b‖ ^ 2) * Real.exp (-‖w + b‖ ^ 2 / 4)
      ≤ ((1 + 2 * R ^ 2) + 2 * ‖w‖ ^ 2) * (Real.exp (R ^ 2 / 4) * Real.exp (-‖w‖ ^ 2 / 8)) :=
        mul_le_mul (by linarith) ex (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Gaussian domination class of kernels. -/
def GDom (k : Sp d → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ w, |k w| ≤ C * ((1 + ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 4))

lemma GDom.integrable {k : Sp d → ℝ} (hk : Continuous k) (hg : GDom k) : Integrable k := by
  obtain ⟨C, hC, hb⟩ := hg
  refine ((integrable_dom (d := d) C C)).mono' hk.aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  refine (hb w).trans ?_
  have : Real.exp (-‖w‖ ^ 2 / 4) ≤ Real.exp (-‖w‖ ^ 2 / 8) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖w‖])
  calc C * ((1 + ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 4))
      ≤ C * ((1 + ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 8)) := by gcongr
    _ = (C + C * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 8) := by ring

/-- Shifted domination: |k(w + b)| ≤ (A + B|w|²) e^{-|w|²/8} for |b| ≤ R. -/
lemma GDom.shift {k : Sp d → ℝ} (hg : GDom k) (R : ℝ) :
    ∃ A B : ℝ, ∀ w b : Sp d, ‖b‖ ≤ R → |k (w + b)| ≤ (A + B * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 8) := by
  obtain ⟨C, hC, hb⟩ := hg
  refine ⟨C * Real.exp (R ^ 2 / 4) * (1 + 2 * R ^ 2), C * Real.exp (R ^ 2 / 4) * 2, fun w b hbR => ?_⟩
  refine (hb (w + b)).trans ?_
  calc C * ((1 + ‖w + b‖ ^ 2) * Real.exp (-‖w + b‖ ^ 2 / 4))
      ≤ C * (Real.exp (R ^ 2 / 4) * ((1 + 2 * R ^ 2) + 2 * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left (shift_bound w b hbR) hC
    _ = _ := by ring

/-! ### The kernels -/

/-- Normalising constant (4π)^{-d/2}. -/
def cd (d : ℕ) : ℝ := ((4 * π) ^ ((d : ℝ) / 2))⁻¹

lemma cd_pos (d : ℕ) : 0 < cd d := inv_pos.2 (Real.rpow_pos_of_pos (by positivity) _)

/-- The heat kernel at time 1: φ(w) = (4π)^{-d/2} e^{-|w|²/4}. -/
def phi (d : ℕ) (w : Sp d) : ℝ := cd d * Real.exp (-‖w‖ ^ 2 / 4)

/-- ψ₁ = ∂_v φ. -/
def psi1 (v w : Sp d) : ℝ := -(⟪w, v⟫_ℝ / 2) * phi d w

/-- ψ₂ = ∂_v ψ₁. -/
def psi2 (v w : Sp d) : ℝ := (⟪w, v⟫_ℝ ^ 2 / 4 - ‖v‖ ^ 2 / 2) * phi d w

/-- ψ_Δ = Δφ = ∂_τ (scaled kernel) at τ = 1. -/
def psiL (d : ℕ) (w : Sp d) : ℝ := (‖w‖ ^ 2 / 4 - (d : ℝ) / 2) * phi d w

lemma phi_pos (w : Sp d) : 0 < phi d w := mul_pos (cd_pos d) (Real.exp_pos _)

@[fun_prop] lemma continuous_phi : Continuous (phi d) := by unfold phi; fun_prop
@[fun_prop] lemma continuous_psi1 (v : Sp d) : Continuous (psi1 v) := by unfold psi1; fun_prop
@[fun_prop] lemma continuous_psi2 (v : Sp d) : Continuous (psi2 v) := by unfold psi2; fun_prop
@[fun_prop] lemma continuous_psiL : Continuous (psiL d) := by unfold psiL; fun_prop

lemma integral_phi : ∫ w, phi d w = 1 := by
  unfold phi
  rw [integral_const_mul]
  have : (fun w : Sp d => Real.exp (-‖w‖ ^ 2 / 4)) = fun w => Real.exp (-(1/4) * ‖w‖ ^ 2) := by
    ext w; congr 1; ring
  rw [this, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ) < 1/4), finrank_euclideanSpace,
    Fintype.card_fin]
  unfold cd
  rw [show π / (1 / 4) = 4 * π by ring]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'


/-! ### Derivatives of the kernels along lines -/

lemma normsq_line (w v : Sp d) (η : ℝ) :
    ‖w + η • v‖ ^ 2 = ‖w‖ ^ 2 + 2 * η * ⟪w, v⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma inner_line (w v : Sp d) (η : ℝ) : ⟪w + η • v, v⟫_ℝ = ⟪w, v⟫_ℝ + η * ‖v‖ ^ 2 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

lemma hasDerivAt_normsq_line (w v : Sp d) (η : ℝ) :
    HasDerivAt (fun η : ℝ => ‖w + η • v‖ ^ 2) (2 * ⟪w + η • v, v⟫_ℝ) η := by
  have h := ((((hasDerivAt_id' η).const_mul (2:ℝ)).mul_const ⟪w, v⟫_ℝ).const_add (‖w‖ ^ 2)).add
    ((hasDerivAt_pow 2 η).mul_const (‖v‖ ^ 2))
  have e : (fun η : ℝ => ‖w + η • v‖ ^ 2) =
      fun η => ‖w‖ ^ 2 + 2 * η * ⟪w, v⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := funext (normsq_line w v)
  rw [e, inner_line]
  refine h.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_inner_line (w v : Sp d) (η : ℝ) :
    HasDerivAt (fun η : ℝ => ⟪w + η • v, v⟫_ℝ) (‖v‖ ^ 2) η := by
  have e : (fun η : ℝ => ⟪w + η • v, v⟫_ℝ) = fun η => ⟪w, v⟫_ℝ + η * ‖v‖ ^ 2 :=
    funext (inner_line w v)
  rw [e]
  exact (((hasDerivAt_id' η).mul_const (‖v‖ ^ 2)).const_add ⟪w, v⟫_ℝ).congr_deriv (by ring)

lemma phi_eq (w : Sp d) : phi d w = cd d * Real.exp (‖w‖ ^ 2 * (-1 / 4)) := by
  unfold phi; congr 2; ring

lemma hasDerivAt_phi_line (v w : Sp d) (η : ℝ) :
    HasDerivAt (fun η : ℝ => phi d (w + η • v)) (psi1 v (w + η • v)) η := by
  have h := (((hasDerivAt_normsq_line w v η).mul_const (-1 / 4 : ℝ)).exp).const_mul (cd d)
  have e : (fun η : ℝ => phi d (w + η • v)) =
      fun η => cd d * Real.exp (‖w + η • v‖ ^ 2 * (-1 / 4)) := funext fun η => phi_eq _
  rw [e]
  refine h.congr_deriv ?_
  unfold psi1; rw [phi_eq]; ring

lemma hasDerivAt_psi1_line (v w : Sp d) (η : ℝ) :
    HasDerivAt (fun η : ℝ => psi1 v (w + η • v)) (psi2 v (w + η • v)) η := by
  have h := ((hasDerivAt_inner_line w v η).const_mul (-1 / 2 : ℝ)).mul (hasDerivAt_phi_line v w η)
  have e : (fun η : ℝ => psi1 v (w + η • v)) =
      fun η => -1 / 2 * ⟪w + η • v, v⟫_ℝ * phi d (w + η • v) := by
    funext η; unfold psi1; ring
  rw [e]
  refine h.congr_deriv ?_
  unfold psi1 psi2; ring

/-! ### Gaussian domination of the kernels -/

lemma le_one_add_sq (x : ℝ) (_hx : 0 ≤ x) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma GDom_phi : GDom (phi d) := by
  refine ⟨cd d, (cd_pos d).le, fun w => ?_⟩
  rw [abs_of_pos (phi_pos w)]
  unfold phi
  have : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have he := Real.exp_pos (-‖w‖ ^ 2 / 4)
  have hc := cd_pos d
  nlinarith [mul_pos hc he]

lemma GDom_psi1 (v : Sp d) : GDom (psi1 v) := by
  refine ⟨‖v‖ / 2 * cd d, by have := cd_pos d; positivity, fun w => ?_⟩
  unfold psi1 phi
  have hi := abs_real_inner_le_norm w v
  have hw := le_one_add_sq ‖w‖ (norm_nonneg w)
  have he := Real.exp_pos (-‖w‖ ^ 2 / 4)
  have hc := cd_pos d
  rw [abs_mul, abs_mul, abs_neg, abs_div, abs_two, abs_of_pos hc, abs_of_pos he]
  have : |⟪w, v⟫_ℝ| ≤ ‖v‖ * (1 + ‖w‖ ^ 2) := by
    calc |⟪w, v⟫_ℝ| ≤ ‖w‖ * ‖v‖ := hi
      _ ≤ (1 + ‖w‖ ^ 2) * ‖v‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg v)
      _ = _ := by ring
  calc |⟪w, v⟫_ℝ| / 2 * (cd d * Real.exp (-‖w‖ ^ 2 / 4))
      ≤ ‖v‖ * (1 + ‖w‖ ^ 2) / 2 * (cd d * Real.exp (-‖w‖ ^ 2 / 4)) := by gcongr
    _ = _ := by ring

lemma GDom_psi2 (v : Sp d) : GDom (psi2 v) := by
  refine ⟨‖v‖ ^ 2 * cd d, by have := cd_pos d; positivity, fun w => ?_⟩
  unfold psi2 phi
  have hi := abs_real_inner_le_norm w v
  have he := Real.exp_pos (-‖w‖ ^ 2 / 4)
  have hc := cd_pos d
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos he]
  have hi2 : ⟪w, v⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq' (abs_le.1 hi).1 (abs_le.1 hi).2
  have : |⟪w, v⟫_ℝ ^ 2 / 4 - ‖v‖ ^ 2 / 2| ≤ ‖v‖ ^ 2 * (1 + ‖w‖ ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪w, v⟫_ℝ, sq_nonneg ‖v‖, sq_nonneg ‖w‖,
      mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
  calc |⟪w, v⟫_ℝ ^ 2 / 4 - ‖v‖ ^ 2 / 2| * (cd d * Real.exp (-‖w‖ ^ 2 / 4))
      ≤ ‖v‖ ^ 2 * (1 + ‖w‖ ^ 2) * (cd d * Real.exp (-‖w‖ ^ 2 / 4)) := by gcongr
    _ = _ := by ring

lemma GDom_psiL : GDom (psiL d) := by
  refine ⟨(1 + (d : ℝ)) * cd d, by have := cd_pos d; positivity, fun w => ?_⟩
  unfold psiL phi
  have he := Real.exp_pos (-‖w‖ ^ 2 / 4)
  have hc := cd_pos d
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos he]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : |‖w‖ ^ 2 / 4 - (d : ℝ) / 2| ≤ (1 + (d : ℝ)) * (1 + ‖w‖ ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖w‖, mul_nonneg hd (sq_nonneg ‖w‖)]
  calc |‖w‖ ^ 2 / 4 - (d : ℝ) / 2| * (cd d * Real.exp (-‖w‖ ^ 2 / 4))
      ≤ (1 + (d : ℝ)) * (1 + ‖w‖ ^ 2) * (cd d * Real.exp (-‖w‖ ^ 2 / 4)) := by gcongr
    _ = _ := by ring

lemma integrable_phi : Integrable (phi d) := GDom_phi.integrable continuous_phi
lemma integrable_psi1 (v : Sp d) : Integrable (psi1 v) := (GDom_psi1 v).integrable (continuous_psi1 v)
lemma integrable_psi2 (v : Sp d) : Integrable (psi2 v) := (GDom_psi2 v).integrable (continuous_psi2 v)
lemma integrable_psiL : Integrable (psiL d) := GDom_psiL.integrable continuous_psiL

/-! ### Kernel integrals -/

/-- Kernel integral ∫ k(w) h(x - a w) dw.  P_τ h = KI φ h · √τ. -/
def KI (k h : Sp d → ℝ) (x : Sp d) (a : ℝ) : ℝ := ∫ w, k w * h (x - a • w)

lemma M_nonneg {h : Sp d → ℝ} {M : ℝ} (hM : ∀ y, |h y| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hM 0)

lemma integrable_KI_integrand {k : Sp d → ℝ} (hk : Integrable k) {h : Sp d → ℝ}
    (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) (x : Sp d) (a : ℝ) :
    Integrable (fun w => k w * h (x - a • w)) := by
  refine (hk.norm.mul_const M).mono' (hk.aestronglyMeasurable.mul
    (hh.comp (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs (h _)]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

lemma abs_KI_le {k : Sp d → ℝ} (hk : Integrable k) {h : Sp d → ℝ}
    (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) (x : Sp d) (a : ℝ) :
    |KI k h x a| ≤ (∫ w, |k w|) * M := by
  unfold KI
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (integrable_KI_integrand hk hh hM x a).abs (hk.abs.mul_const M)
    (fun w => ?_)
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

lemma abs_KI_phi_le {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    (x : Sp d) (a : ℝ) : |KI (phi d) h x a| ≤ M := by
  have := abs_KI_le integrable_phi hh hM x a
  have e : (∫ w, |phi d w|) = 1 := by
    rw [← integral_phi (d := d)]; congr 1; ext w; exact abs_of_pos (phi_pos w)
  rwa [e, one_mul] at this

lemma KI_phi_nonneg {h : Sp d → ℝ} (hh0 : ∀ y, 0 ≤ h y) (x : Sp d) (a : ℝ) :
    0 ≤ KI (phi d) h x a :=
  integral_nonneg fun w => mul_nonneg (phi_pos w).le (hh0 _)

lemma KI_phi_le {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) (_hle : ∀ y, h y ≤ M)
    (x : Sp d) (a : ℝ) : KI (phi d) h x a ≤ M :=
  (le_abs_self _).trans (abs_KI_phi_le hh hM x a)

lemma KI_zero {k h : Sp d → ℝ} (x : Sp d) : KI k h x 0 = (∫ w, k w) * h x := by
  unfold KI; simp [integral_mul_const]

lemma KI_phi_zero (h : Sp d → ℝ) (x : Sp d) : KI (phi d) h x 0 = h x := by
  rw [KI_zero, integral_phi, one_mul]

lemma KI_sub {k : Sp d → ℝ} (hk : Integrable k) {h₁ h₂ : Sp d → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) {M₁ M₂ : ℝ} (hM₁ : ∀ y, |h₁ y| ≤ M₁)
    (hM₂ : ∀ y, |h₂ y| ≤ M₂) (x : Sp d) (a : ℝ) :
    KI k (fun y => h₁ y - h₂ y) x a = KI k h₁ x a - KI k h₂ x a := by
  unfold KI
  rw [← integral_sub (integrable_KI_integrand hk hh₁ hM₁ x a)
    (integrable_KI_integrand hk hh₂ hM₂ x a)]
  congr 1; ext w; ring

/-- Continuity of kernel integrals in parameters. -/
lemma continuousOn_KI_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {k : Sp d → ℝ} (hk : Integrable k)
    {Θ : X → Sp d → ℝ} {S : Set X} {M : ℝ}
    (hΘm : ∀ p ∈ S, Continuous (Θ p)) (hΘb : ∀ p ∈ S, ∀ w, |Θ p w| ≤ M)
    (hΘc : ∀ w, ContinuousOn (fun p => Θ p w) S) :
    ContinuousOn (fun p => ∫ w, k w * Θ p w) S := by
  refine continuousOn_of_dominated (bound := fun w => ‖k w‖ * M) (fun p hp => ?_)
    (fun p hp => Eventually.of_forall fun w => ?_) (hk.norm.mul_const M)
    (Eventually.of_forall fun w => ?_)
  · exact hk.aestronglyMeasurable.mul (hΘm p hp).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs (Θ p w)]
    exact mul_le_mul_of_nonneg_left (hΘb p hp w) (norm_nonneg _)
  · exact continuousOn_const.mul (hΘc w)


/-! ### Spatial derivative through the kernel (shift of the integration variable) -/

lemma KI_shift_rep (k h : Sp d → ℝ) (v x : Sp d) {a : ℝ} (ha : 0 < a) (η : ℝ) :
    KI k h (x + η • v) a = ∫ u, k (u + (η / a) • v) * h (x - a • u) := by
  unfold KI
  rw [← integral_add_right_eq_self (fun w => k w * h (x + η • v - a • w)) ((η / a) • v)]
  congr 1; ext u
  congr 2
  rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
  abel

theorem hasDerivAt_KI_shift {k k' : Sp d → ℝ} (v : Sp d) (hk : Continuous k) (hk' : Continuous k')
    (hkd : ∀ w (η : ℝ), HasDerivAt (fun η => k (w + η • v)) (k' (w + η • v)) η)
    (hgk : GDom k) (hgk' : GDom k') {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) {a : ℝ} (ha : 0 < a) (x : Sp d) :
    HasDerivAt (fun η : ℝ => KI k h (x + η • v) a) (a⁻¹ * KI k' h x a) 0 := by
  have hM0 := M_nonneg hM
  rw [show (fun η : ℝ => KI k h (x + η • v) a) =
    fun η => ∫ u, k (u + (η / a) • v) * h (x - a • u) from funext (KI_shift_rep k h v x ha)]
  obtain ⟨A, B, hAB⟩ := hgk'.shift (‖v‖ / a)
  have hshift : ∀ η ∈ Metric.ball (0:ℝ) 1, ‖(η / a) • v‖ ≤ ‖v‖ / a := by
    intro η hη
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ha, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg v) hη.le) ha.le
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun η u => k (u + (η / a) • v) * h (x - a • u))
    (F' := fun η u => a⁻¹ * k' (u + (η / a) • v) * h (x - a • u))
    (x₀ := (0:ℝ)) (s := Metric.ball 0 1)
    (bound := fun u => a⁻¹ * ((A + B * ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2 / 8)) * M)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun η => (by fun_prop : Continuous fun u =>
      k (u + (η / a) • v) * h (x - a • u)).aestronglyMeasurable)
    (by simpa using integrable_KI_integrand ((hgk.integrable hk)) hh hM x a)
    ((by fun_prop : Continuous fun u =>
      a⁻¹ * k' (u + ((0:ℝ) / a) • v) * h (x - a • u)).aestronglyMeasurable)
    (Eventually.of_forall fun u η hη => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 ha)]
      have h1 := hAB u _ (hshift η hη)
      have h2 := hM (x - a • u)
      have : 0 ≤ (A + B * ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2 / 8) := (abs_nonneg _).trans h1
      calc a⁻¹ * |k' (u + (η / a) • v)| * |h (x - a • u)|
          ≤ a⁻¹ * ((A + B * ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2 / 8)) * M := by
            gcongr)
    (((integrable_dom (d := d) A B).const_mul a⁻¹).mul_const M)
    (Eventually.of_forall fun u η _ => by
      have h1 := hkd u (η / a)
      have h2 : HasDerivAt (fun η : ℝ => η / a) (1 / a) η := (hasDerivAt_id' η).div_const a
      have h3 := (h1.comp η h2).mul_const (h (x - a • u))
      refine h3.congr_deriv ?_
      simp only [one_div]; ring)
  refine key.2.congr_deriv ?_
  simp only [zero_div, zero_smul, add_zero]
  unfold KI
  rw [← integral_const_mul]
  congr 1; ext u; ring

/-- Translated version of `hasDerivAt_KI_shift`. -/
theorem hasDerivAt_KI_shift' {k k' : Sp d → ℝ} (v : Sp d) (hk : Continuous k) (hk' : Continuous k')
    (hkd : ∀ w (η : ℝ), HasDerivAt (fun η => k (w + η • v)) (k' (w + η • v)) η)
    (hgk : GDom k) (hgk' : GDom k') {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) {a : ℝ} (ha : 0 < a) (x : Sp d) (η₀ : ℝ) :
    HasDerivAt (fun η : ℝ => KI k h (x + η • v) a) (a⁻¹ * KI k' h (x + η₀ • v) a) η₀ := by
  have h0 : HasDerivAt (fun η : ℝ => KI k h (x + η₀ • v + η • v) a) (a⁻¹ * KI k' h (x + η₀ • v) a)
      (η₀ - η₀) := by
    rw [sub_self]; exact hasDerivAt_KI_shift v hk hk' hkd hgk hgk' hh hM ha (x + η₀ • v)
  have h2 := h0.comp_sub_const η₀ η₀
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun η => ?_)
  simp only
  congr 1
  rw [add_assoc, ← add_smul]; congr 2; ring

/-! ### Spatial derivative through the datum -/

theorem hasDerivAt_KI_data {k : Sp d → ℝ} (v : Sp d) (hk : Continuous k) (hki : Integrable k)
    {h hv : Sp d → ℝ} (hh : Continuous h) (hhv : Continuous hv) {M0 M : ℝ}
    (hM0 : ∀ y, |h y| ≤ M0) (hMv : ∀ y, |hv y| ≤ M)
    (hd : ∀ y, HasDerivAt (fun η : ℝ => h (y + η • v)) (hv y) 0) (a : ℝ) (x : Sp d) :
    HasDerivAt (fun η : ℝ => KI k h (x + η • v) a) (KI k hv x a) 0 := by
  have hdη : ∀ y (η : ℝ), HasDerivAt (fun η : ℝ => h (y + η • v)) (hv (y + η • v)) η := by
    intro y η
    have h0 : HasDerivAt (fun η' : ℝ => h (y + η • v + η' • v)) (hv (y + η • v)) (η - η) := by
      rw [sub_self]; exact hd (y + η • v)
    have h2 := h0.comp_sub_const η η
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun η' => ?_)
    simp only
    rw [add_assoc, ← add_smul]; congr 2; ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun η w => k w * h (x + η • v - a • w))
    (F' := fun η w => k w * hv (x + η • v - a • w))
    (x₀ := (0:ℝ)) (s := Set.univ) (bound := fun w => ‖k w‖ * M)
    Filter.univ_mem
    (Eventually.of_forall fun η => (by fun_prop : Continuous fun w =>
      k w * h (x + η • v - a • w)).aestronglyMeasurable)
    (by simpa using integrable_KI_integrand hki hh hM0 x a)
    ((by fun_prop : Continuous fun w => k w * hv (x + (0:ℝ) • v - a • w)).aestronglyMeasurable)
    (Eventually.of_forall fun w η _ => by
      rw [norm_mul, Real.norm_eq_abs (hv _)]
      exact mul_le_mul_of_nonneg_left (hMv _) (norm_nonneg _))
    (hki.norm.mul_const M)
    (Eventually.of_forall fun w η _ => by
      have h1 := hdη (x - a • w) η
      have e : (fun η : ℝ => h (x + η • v - a • w)) = fun η => h (x - a • w + η • v) := by
        funext η; congr 1; abel
      rw [show (fun η : ℝ => k w * h (x + η • v - a • w)) = fun η => k w * h (x - a • w + η • v)
        from funext fun η => by congr 2; abel]
      rw [show x + η • v - a • w = x - a • w + η • v by abel]
      exact h1.const_mul (k w))
  refine key.2.congr_deriv ?_
  simp [KI]


/-! ### Time derivative through the kernel (dilation of the integration variable) -/

/-- Dilated kernel: φ at time σ seen from time τ. -/
def mk (d : ℕ) (τ σ : ℝ) (u : Sp d) : ℝ :=
  cd d * Real.exp ((d : ℝ) / 2 * (Real.log τ - Real.log σ) - τ / σ * ‖u‖ ^ 2 / 4)

/-- Its σ-derivative. -/
def mk' (d : ℕ) (τ σ : ℝ) (u : Sp d) : ℝ :=
  mk d τ σ u * ((d : ℝ) / 2 * (0 - σ⁻¹) - τ * (-(σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4)

lemma KI_phi_scale (h : Sp d → ℝ) (x : Sp d) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    KI (phi d) h x (Real.sqrt σ) = ∫ u, mk d τ σ u * h (x - Real.sqrt τ • u) := by
  set R := Real.sqrt (τ / σ) with hRdef
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos hτ hσ)
  have hscale := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Sp d))
    (fun w => phi d w * h (x - Real.sqrt σ • w)) R
  rw [finrank_euclideanSpace, Fintype.card_fin] at hscale
  have hRd : 0 < R ^ d := pow_pos hR d
  rw [abs_of_pos (inv_pos.2 hRd), smul_eq_mul] at hscale
  unfold KI
  rw [show (∫ w, phi d w * h (x - Real.sqrt σ • w)) =
    R ^ d * ∫ u, phi d (R • u) * h (x - Real.sqrt σ • (R • u)) by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hRd.ne', one_mul]]
  rw [← integral_const_mul]
  congr 1; ext u
  have hsR : Real.sqrt σ * R = Real.sqrt τ := by
    rw [hRdef, ← Real.sqrt_mul hσ.le, mul_div_cancel₀ _ hσ.ne']
  rw [smul_smul, hsR, ← mul_assoc]
  congr 1
  unfold mk phi
  have hRsq : R ^ 2 = τ / σ := Real.sq_sqrt (div_pos hτ hσ).le
  have hRpow : R ^ d = Real.exp ((d : ℝ) / 2 * (Real.log τ - Real.log σ)) := by
    rw [← Real.exp_log hRd, Real.log_pow, hRdef, Real.log_sqrt (div_pos hτ hσ).le,
      Real.log_div hτ.ne' hσ.ne']
    congr 1; ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, hRsq, hRpow]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

lemma mk_self {τ : ℝ} (h : τ ≠ 0) (u : Sp d) : mk d τ τ u = phi d u := by
  unfold mk phi; rw [div_self h]; congr 2; ring

lemma mk'_self {τ : ℝ} (hτ : 0 < τ) (u : Sp d) : mk' d τ τ u = τ⁻¹ * psiL d u := by
  unfold mk' psiL
  rw [mk_self hτ.ne']
  field_simp
  ring

lemma hasDerivAt_mk (τ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : Sp d) :
    HasDerivAt (fun σ => mk d τ σ u) (mk' d τ σ u) σ := by
  have h1 : HasDerivAt (fun σ => (d : ℝ) / 2 * (Real.log τ - Real.log σ)) ((d : ℝ) / 2 * (0 - σ⁻¹)) σ :=
    ((hasDerivAt_const σ (Real.log τ)).sub (Real.hasDerivAt_log hσ.ne')).const_mul _
  have h2 : HasDerivAt (fun σ => τ / σ * ‖u‖ ^ 2 / 4) (τ * (-(σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4) σ := by
    have := (((hasDerivAt_inv hσ.ne').const_mul τ).mul_const (‖u‖ ^ 2)).div_const 4
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
    simp only [div_eq_mul_inv]
  have h12 : HasDerivAt (fun σ => (d : ℝ) / 2 * (Real.log τ - Real.log σ) - τ / σ * ‖u‖ ^ 2 / 4)
      ((d : ℝ) / 2 * (0 - σ⁻¹) - τ * (-(σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4) σ := h1.sub h2
  have h3 := (h12.exp).const_mul (cd d)
  unfold mk' mk
  refine h3.congr_deriv ?_
  ring

lemma mk_bound {τ σ : ℝ} (hτ : 0 < τ) (hσ : σ ∈ Metric.ball τ (τ / 2)) (u : Sp d) :
    |mk' d τ σ u| ≤ (cd d * Real.exp ((d : ℝ) / 2 * Real.log 2) * ((d : ℝ) / τ) +
      cd d * Real.exp ((d : ℝ) / 2 * Real.log 2) * (1 / τ) * ‖u‖ ^ 2) *
        Real.exp (-‖u‖ ^ 2 / 8) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
  have hσ1 : τ / 2 < σ := by linarith
  have hσ2 : σ < 3 * τ / 2 := by linarith
  have hσp : 0 < σ := by linarith
  have hdn : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hlog : Real.log τ - Real.log σ ≤ Real.log 2 := by
    rw [← Real.log_div hτ.ne' hσp.ne']
    exact Real.log_le_log (div_pos hτ hσp) (by rw [div_le_iff₀ hσp]; linarith)
  have hq : 1 / 2 ≤ τ / σ := by rw [le_div_iff₀ hσp]; linarith
  have hmk : mk d τ σ u ≤ cd d * Real.exp ((d : ℝ) / 2 * Real.log 2) * Real.exp (-‖u‖ ^ 2 / 8) := by
    unfold mk
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (cd_pos d).le
    have : (1 / 2) * ‖u‖ ^ 2 ≤ τ / σ * ‖u‖ ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ (d : ℝ) / 2)]
  have hmk0 : 0 ≤ mk d τ σ u := by unfold mk; have := cd_pos d; positivity
  have hinv : σ⁻¹ ≤ 2 / τ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hσp hτ]; linarith
  have hinv2 : τ * (σ ^ 2)⁻¹ ≤ 4 / τ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hσp 2) hτ]; nlinarith
  have hbr : |(d : ℝ) / 2 * (0 - σ⁻¹) - τ * (-(σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4| ≤
      (d : ℝ) / τ + (1 / τ) * ‖u‖ ^ 2 := by
    have e : (d : ℝ) / 2 * (0 - σ⁻¹) - τ * (-(σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4 =
        -((d : ℝ) / 2 * σ⁻¹) + (τ * (σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4 := by ring
    rw [e]
    have a1 : 0 ≤ (d : ℝ) / 2 * σ⁻¹ := by positivity
    have a2 : 0 ≤ (τ * (σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4 := by positivity
    have b1 : (d : ℝ) / 2 * σ⁻¹ ≤ (d : ℝ) / τ := by
      calc (d : ℝ) / 2 * σ⁻¹ ≤ (d : ℝ) / 2 * (2 / τ) := by gcongr
        _ = (d : ℝ) / τ := by ring
    have b2 : (τ * (σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4 ≤ (1 / τ) * ‖u‖ ^ 2 := by
      calc (τ * (σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4 ≤ (4 / τ) * ‖u‖ ^ 2 / 4 := by gcongr
        _ = (1 / τ) * ‖u‖ ^ 2 := by ring
    rw [abs_le]; constructor <;> linarith
  unfold mk'
  rw [abs_mul, abs_of_nonneg hmk0]
  calc mk d τ σ u * |(d : ℝ) / 2 * (0 - σ⁻¹) - τ * (-(σ ^ 2)⁻¹) * ‖u‖ ^ 2 / 4|
      ≤ (cd d * Real.exp ((d : ℝ) / 2 * Real.log 2) * Real.exp (-‖u‖ ^ 2 / 8)) *
          ((d : ℝ) / τ + (1 / τ) * ‖u‖ ^ 2) :=
            mul_le_mul hmk hbr (abs_nonneg _) (by have := cd_pos d; positivity)
    _ = _ := by ring

theorem hasDerivAt_KI_phi_tau {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) {τ : ℝ} (hτ : 0 < τ) (x : Sp d) :
    HasDerivAt (fun σ => KI (phi d) h x (Real.sqrt σ))
      (τ⁻¹ * KI (psiL d) h x (Real.sqrt τ)) τ := by
  have hM0 := M_nonneg hM
  set C1 := cd d * Real.exp ((d : ℝ) / 2 * Real.log 2)
  have hball : ∀ σ ∈ Metric.ball τ (τ / 2), 0 < σ := by
    intro σ hσ; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun σ u => mk d τ σ u * h (x - Real.sqrt τ • u))
    (F' := fun σ u => mk' d τ σ u * h (x - Real.sqrt τ • u))
    (x₀ := τ) (s := Metric.ball τ (τ / 2))
    (bound := fun u => ((C1 * ((d : ℝ) / τ) + C1 * (1 / τ) * ‖u‖ ^ 2) *
        Real.exp (-‖u‖ ^ 2 / 8)) * M)
    (Metric.ball_mem_nhds τ (by linarith))
    (Eventually.of_forall fun σ => (by unfold mk; fun_prop : Continuous fun u =>
      mk d τ σ u * h (x - Real.sqrt τ • u)).aestronglyMeasurable)
    (by
      have := integrable_KI_integrand integrable_phi hh hM x (Real.sqrt τ)
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp only [mk_self hτ.ne'])
    ((by unfold mk' mk; fun_prop : Continuous fun u =>
      mk' d τ τ u * h (x - Real.sqrt τ • u)).aestronglyMeasurable)
    (Eventually.of_forall fun u σ hσ => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (mk_bound hτ hσ u) (hM _) (abs_nonneg _) (by
        have := mk_bound hτ hσ u; exact (abs_nonneg _).trans this))
    ((integrable_dom (d := d) _ _).mul_const M)
    (Eventually.of_forall fun u σ hσ => (hasDerivAt_mk τ (hball σ hσ) u).mul_const _)
  have e : (fun σ => KI (phi d) h x (Real.sqrt σ)) =ᶠ[𝓝 τ]
      fun σ => ∫ u, mk d τ σ u * h (x - Real.sqrt τ • u) := by
    filter_upwards [Ioi_mem_nhds hτ] with σ hσ
    exact KI_phi_scale h x hτ hσ
  refine (key.2.congr_of_eventuallyEq e).congr_deriv ?_
  unfold KI
  rw [← integral_const_mul]
  congr 1; ext u
  rw [mk'_self hτ]; ring

/-! ### Rotation invariance and the Laplacian kernel -/

theorem KI_phi_isometry (Q : Sp d ≃ₗᵢ[ℝ] Sp d) (h : Sp d → ℝ) (x : Sp d) (a : ℝ) :
    KI (phi d) (fun y => h (Q y)) x a = KI (phi d) h (Q x) a := by
  unfold KI
  conv_rhs => rw [← (Q.measurePreserving).integral_comp Q.toHomeomorph.measurableEmbedding]
  congr 1; ext w
  unfold phi
  simp only [LinearIsometryEquiv.norm_map, map_sub, map_smul]

/-- Unit coordinate vectors. -/
def ev (i : Fin d) : Sp d := EuclideanSpace.single i 1

lemma norm_ev (i : Fin d) : ‖ev i‖ = 1 := by simp [ev]

lemma inner_ev (w : Sp d) (i : Fin d) : ⟪w, ev i⟫_ℝ = w i := by
  simp [ev, EuclideanSpace.inner_single_right]

lemma psiL_eq_sum (w : Sp d) : psiL d w = ∑ i : Fin d, psi2 (ev i) w := by
  unfold psiL psi2
  rw [← Finset.sum_mul]
  congr 1
  simp only [inner_ev, norm_ev, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp


/-- Continuity of kernel integrals of a jointly continuous family F(·, s), s ∈ T, with
continuously varying centre, scale and time. -/
theorem contOn_KI_comp {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {k : Sp d → ℝ} (hk : Integrable k) {F : Sp d → ℝ → ℝ} {T : Set ℝ}
    (hF : ContinuousOn (fun q : Sp d × ℝ => F q.1 q.2) (univ ×ˢ T)) {M : ℝ}
    (hFb : ∀ y, ∀ s ∈ T, |F y s| ≤ M) {xf : X → Sp d} {af sf : X → ℝ} {S : Set X}
    (hx : ContinuousOn xf S) (ha : ContinuousOn af S) (hs : ContinuousOn sf S)
    (hsT : ∀ p ∈ S, sf p ∈ T) :
    ContinuousOn (fun p => KI k (fun y => F y (sf p)) (xf p) (af p)) S := by
  unfold KI
  refine continuousOn_KI_param (Θ := fun p w => F (xf p - af p • w) (sf p)) hk (M := M)
    (fun p hp => ?_) (fun p hp w => hFb _ _ (hsT p hp)) (fun w => ?_)
  · have : Continuous fun w : Sp d => (xf p - af p • w, sf p) := by fun_prop
    refine continuousOn_univ.1 (hF.comp this.continuousOn fun w _ => ⟨mem_univ _, hsT p hp⟩)
  · refine hF.comp ((hx.sub (ha.smul continuousOn_const)).prodMk hs) fun p hp => ⟨mem_univ _, hsT p hp⟩

/-- Slice continuity. -/
lemma continuous_slice {F : Sp d → ℝ → ℝ} {T : Set ℝ}
    (hF : ContinuousOn (fun q : Sp d × ℝ => F q.1 q.2) (univ ×ˢ T)) {s : ℝ} (hs : s ∈ T) :
    Continuous fun y => F y s :=
  continuousOn_univ.1 (hF.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ _ => ⟨mem_univ _, hs⟩)

end GrowingHost.SatExist

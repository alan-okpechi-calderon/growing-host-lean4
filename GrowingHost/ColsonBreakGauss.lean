/-
  GrowingHost/ColsonBreakGauss.lean

  Gaussian-type lower bound for the Colson Case M1 tumour density at a fixed time, without
  Nash–Aronson theory.  A moving bump in the adapted coordinate Z (ColsonBreakZ.lean),
      ψ(y, t) = η₁ e^{-λ (t - t₀)} b_ℓ(Z(y, t) - c(t)),   c(t) = Z(y_a, t₀) + v (t - t₀),
  is a sub-solution: (1 - M̂) ψ_yy - M̂_y ψ_y = η₁ e^{..} b_ℓ''/(1 - M̂), so M̂_y cancels, while
  the remaining first-order coefficient (d-1)/y g⁻² - ∂_t Z + v is bounded by O(1 + Y) on the
  space-time box, and `Spread.bump_ineq` absorbs it.  The comparison is the weak maximum principle
  `dirichlet_mp_var` on a fixed box [y_lo, y_hi] × [t₀, t_f].  Result (`gauss_lower`):
      N̂(Y, t_f) ≥ exp(-C (1 + Y²))   for all Y ≥ y_a/(1 - m̄).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.ColsonBreakZ
import GrowingHost.ColsonBreakMP

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.ColsonBreak

open MaxPrinciple (slice)
open MovingMP (Dom)

variable {L : GrowthLaw} {d : ℕ} {κ : ℝ}

/-- Amplitude E(t) = A₀ e^{-λ(t - t₀)}. -/
def Eamp (A0 lam t0 t : ℝ) : ℝ := A0 * Real.exp (-lam * (t - t0))

/-- Centre c(t) = c₀ + v (t - t₀). -/
def cenB (c0 v t0 t : ℝ) : ℝ := c0 + v * (t - t0)

section psi
variable (sol : ColsonSol L d κ .M1) (A0 lam t0 c0 v l : ℝ)

def psiB (y t : ℝ) : ℝ :=
  Eamp A0 lam t0 t * Spread.bump l (Zf sol y t - cenB c0 v t0 t)

def psiBt (y t : ℝ) : ℝ :=
  Eamp A0 lam t0 t * ((-lam) * Spread.bump l (Zf sol y t - cenB c0 v t0 t) +
    Spread.bump1 l (Zf sol y t - cenB c0 v t0 t) * (Ztf sol y t - v))

def psiBy (y t : ℝ) : ℝ :=
  Eamp A0 lam t0 t * (Spread.bump1 l (Zf sol y t - cenB c0 v t0 t) * (1 - sol.MHat y t)⁻¹)

def psiByy (y t : ℝ) : ℝ :=
  Eamp A0 lam t0 t * (Spread.bump2 l (Zf sol y t - cenB c0 v t0 t) * (1 - sol.MHat y t)⁻¹ *
    (1 - sol.MHat y t)⁻¹ +
    Spread.bump1 l (Zf sol y t - cenB c0 v t0 t) * (sol.MHat_y y t * ((1 - sol.MHat y t)⁻¹) ^ 2))

end psi

lemma Eamp_hasDerivAt (A0 lam t0 t : ℝ) :
    HasDerivAt (Eamp A0 lam t0) (Eamp A0 lam t0 t * (-lam)) t := by
  unfold Eamp
  have h : HasDerivAt (fun τ => -lam * (τ - t0)) (-lam * 1) t :=
    ((hasDerivAt_id t).sub_const t0).const_mul (-lam)
  have := (h.exp).const_mul A0
  refine this.congr_deriv ?_
  ring

lemma cenB_hasDerivAt (c0 v t0 t : ℝ) : HasDerivAt (cenB c0 v t0) v t := by
  unfold cenB
  have := (((hasDerivAt_id t).sub_const t0).const_mul v).const_add c0
  simpa using this

section deriv
variable {sol : ColsonSol L d κ .M1} {mb : ℝ} (hmb1 : mb < 1)
  (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb) (hκ : 0 ≤ κ) {B : ℝ}
  (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
include hmb1 hM

lemma psiB_hasDerivAt_t (A0 lam t0 c0 v l : ℝ) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t)
    (hκ : 0 ≤ κ) (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B) :
    HasDerivAt (fun τ => psiB sol A0 lam t0 c0 v l y τ) (psiBt sol A0 lam t0 c0 v l y t) t := by
  have hz : HasDerivAt (fun τ => Zf sol y τ - cenB c0 v t0 τ) (Ztf sol y t - v) t :=
    (Z_hasDerivAt_t hmb1 hM hκ hB hy ht).sub (cenB_hasDerivAt c0 v t0 t)
  have hb := (Spread.hasDerivAt_bump l _).comp t hz
  have he := Eamp_hasDerivAt A0 lam t0 t
  refine (he.mul hb).congr_deriv ?_
  unfold psiBt
  simp only [Function.comp_apply]
  ring

lemma psiB_hasDerivAt_y (A0 lam t0 c0 v l : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun r => psiB sol A0 lam t0 c0 v l r t) (psiBy sol A0 lam t0 c0 v l y t) y := by
  have hz : HasDerivAt (fun r => Zf sol r t - cenB c0 v t0 t) ((1 - sol.MHat y t)⁻¹) y :=
    (Z_hasDerivAt_y hmb1 hM hy ht).sub_const _
  have hb := (Spread.hasDerivAt_bump l _).comp y hz
  exact (hb.const_mul (Eamp A0 lam t0 t)).congr_deriv (by unfold psiBy; rfl)

lemma psiBy_hasDerivAt_y (A0 lam t0 c0 v l : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun r => psiBy sol A0 lam t0 c0 v l r t) (psiByy sol A0 lam t0 c0 v l y t) y := by
  have hz : HasDerivAt (fun r => Zf sol r t - cenB c0 v t0 t) ((1 - sol.MHat y t)⁻¹) y :=
    (Z_hasDerivAt_y hmb1 hM hy ht).sub_const _
  have hb1 := (Spread.hasDerivAt_bump1 l _).comp y hz
  have hi := Zy_hasDerivAt hmb1 hM hy ht
  refine ((hb1.mul hi).const_mul (Eamp A0 lam t0 t)).congr_deriv ?_
  unfold psiByy
  simp only [Function.comp_apply]

end deriv

/-- The scalar bump inequality with a variable diffusion coefficient σ ∈ (0, S]. -/
lemma bump_var_ineq {l σ S β β0 z : ℝ} (hl : 0 < l) (hσ : 0 < σ) (hσS : σ ≤ S)
    (hβ : |β| ≤ β0 * σ) :
    -(S * ((3 / 8) * (5 / l + β0) ^ 2)) * Spread.bump l z ≤
      σ * Spread.bump2 l z + β * Spread.bump1 l z := by
  have hβ' : |β / σ| ≤ β0 := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; exact hβ
  have h := Spread.bump_ineq (z := z) hl hβ'
  have hb := Spread.bump_nonneg l z
  have hμ : 0 ≤ (3 / 8) * (5 / l + β0) ^ 2 * Spread.bump l z := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hσ.le
  have h3 : σ * (Spread.bump2 l z + β / σ * Spread.bump1 l z) =
      σ * Spread.bump2 l z + β * Spread.bump1 l z := by
    field_simp
  rw [h3] at h2
  have h4 : σ * ((3 / 8) * (5 / l + β0) ^ 2 * Spread.bump l z) ≤
      S * ((3 / 8) * (5 / l + β0) ^ 2 * Spread.bump l z) := mul_le_mul_of_nonneg_right hσS hμ
  nlinarith

lemma psi_zero_of {sol : ColsonSol L d κ .M1} {A0 lam t0 c0 v l y t : ℝ} (hl : 0 < l)
    (hz : l ≤ |Zf sol y t - cenB c0 v t0 t|) : psiB sol A0 lam t0 c0 v l y t = 0 := by
  unfold psiB; rw [Spread.bump_eq_zero hl hz, mul_zero]

lemma psi_contOn (sol : ColsonSol L d κ .M1) {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb) (hκ : 0 ≤ κ) {B : ℝ}
    (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B) (A0 lam t0 c0 v l : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => psiB sol A0 lam t0 c0 v l p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  have hZc := Z_contOn hmb1 hM hκ hB
  have hEc : ContinuousOn (fun p : ℝ × ℝ => Eamp A0 lam t0 p.2) (Ici 0 ×ˢ Ioi 0) := by
    unfold Eamp; fun_prop
  have hcc : ContinuousOn (fun p : ℝ × ℝ => cenB c0 v t0 p.2) (Ici 0 ×ˢ Ioi 0) := by
    unfold cenB; fun_prop
  exact hEc.mul ((Spread.continuous_bump l).comp_continuousOn (hZc.sub hcc))

/-- Initial comparison at t₀. -/
lemma psi_init (sol : ColsonSol L d κ .M1) {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {t0 ya l η1 lam v y : ℝ} (ht0 : 0 < t0) (hya : 0 < ya) (hl : 0 < l) (hη1 : 0 < η1)
    (hy0 : 0 ≤ y) (hseed : ∀ y ∈ Icc (ya - l) (ya + l), η1 ≤ sol.NHat y t0) :
    psiB sol η1 lam t0 (Zf sol ya t0) v l y t0 - sol.NHat y t0 ≤ 0 := by
  have hN0 := sol.N_nonneg y hy0 t0 ht0.le
  unfold psiB
  have hE0 : Eamp η1 lam t0 t0 = η1 := by unfold Eamp; simp
  have hc00 : cenB (Zf sol ya t0) v t0 t0 = Zf sol ya t0 := by unfold cenB; ring
  rw [hE0, hc00]
  rcases (Spread.bump_nonneg l (Zf sol y t0 - Zf sol ya t0)).lt_or_eq with hbpos | hb0
  · have habs := Spread.abs_lt_of_bump_pos hl hbpos
    have hyl : |y - ya| < l := by
      rcases le_total ya y with h | h
      · have h1 := Z_sub_ge hmb1 hM hya.le h ht0
        rw [abs_of_nonneg (by linarith)] at habs ⊢
        linarith
      · have h1 := Z_sub_ge hmb1 hM hy0 h ht0
        rw [abs_of_nonpos (by linarith)] at habs ⊢
        linarith
    have hmem : y ∈ Icc (ya - l) (ya + l) := by
      rw [abs_lt] at hyl; constructor <;> linarith
    have h1 := hseed y hmem
    have hb1 := Spread.bump_le_one l (Zf sol y t0 - Zf sol ya t0)
    have : η1 * Spread.bump l (Zf sol y t0 - Zf sol ya t0) ≤ η1 * 1 :=
      mul_le_mul_of_nonneg_left hb1 hη1.le
    linarith
  · rw [← hb0, mul_zero]; linarith

/-- σ = g⁻² (1 - M̂)⁻¹ ≤ (1 - m̄)⁻¹. -/
lemma sigma_le (sol : ColsonSol L d κ .M1) {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    (L.g t)⁻¹ ^ 2 * (1 - sol.MHat y t)⁻¹ ≤ (1 - mb)⁻¹ := by
  obtain ⟨hG0, hG1⟩ := L.diffCoef_mem ht
  obtain ⟨hib1, hib2⟩ := inv_one_sub_M_bounds hmb1 hM hy ht
  calc (L.g t)⁻¹ ^ 2 * (1 - sol.MHat y t)⁻¹ ≤ 1 * (1 - mb)⁻¹ :=
        mul_le_mul hG1 hib2 (by linarith) zero_le_one
    _ = (1 - mb)⁻¹ := one_mul _

/-- The first-order coefficient bound |β| ≤ β₀ σ on the box. -/
lemma beta_bound (sol : ColsonSol L d κ .M1) (hd : 0 < d) {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb) (hκ : 0 ≤ κ) {B : ℝ}
    (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    {t0 tf ylo yhi v CZ β0 y t : ℝ} (hylo0 : 0 < ylo) (hy : y ∈ Ioo ylo yhi) (ht0 : 0 < t0)
    (ht : t ∈ Ioc t0 tf) (hv0 : 0 ≤ v) (hCZ : CZ = κ * B * ((1 - mb)⁻¹) ^ 2)
    (hβ0 : β0 = ((d : ℝ) - 1) / ylo + (CZ * yhi + v) * (L.g tf) ^ 2) :
    |(L.g t)⁻¹ ^ 2 * (((d : ℝ) - 1) / y) - Ztf sol y t + v| ≤
      β0 * ((L.g t)⁻¹ ^ 2 * (1 - sol.MHat y t)⁻¹) := by
  have hy0 : 0 < y := lt_trans hylo0 hy.1
  have ht0' : 0 < t := lt_trans ht0 ht.1
  obtain ⟨hG0, hG1⟩ := L.diffCoef_mem ht0'.le
  obtain ⟨hib1, hib2⟩ := inv_one_sub_M_bounds hmb1 hM hy0.le ht0'.le
  set G := (L.g t)⁻¹ ^ 2
  have hB0 : 0 ≤ B := le_trans (sol.N_nonneg 0 le_rfl 0 le_rfl) (hB 0 le_rfl 0 le_rfl)
  have hCZ0 : 0 ≤ CZ := by rw [hCZ]; positivity
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hZt := Zt_abs_le hmb1 hM hκ hB hy0.le ht0'
  rw [← hCZ] at hZt
  have hdy1 : ((d : ℝ) - 1) / y ≤ ((d : ℝ) - 1) / ylo :=
    div_le_div_of_nonneg_left hd1 hylo0 hy.1.le
  have hdy0 : 0 ≤ ((d : ℝ) - 1) / y := div_nonneg hd1 hy0.le
  have hyhi0 : 0 ≤ yhi := le_trans hylo0.le (le_trans hy.1.le hy.2.le)
  have hA : 0 ≤ CZ * yhi + v := add_nonneg (mul_nonneg hCZ0 hyhi0) hv0
  have hdlo : 0 ≤ ((d : ℝ) - 1) / ylo := div_nonneg hd1 hylo0.le
  have h1 : |G * (((d : ℝ) - 1) / y) - Ztf sol y t + v| ≤
      G * (((d : ℝ) - 1) / y) + |Ztf sol y t| + v := by
    have e1 := abs_add_le (G * (((d : ℝ) - 1) / y) - Ztf sol y t) v
    have e2 := abs_add_le (G * (((d : ℝ) - 1) / y)) (-(Ztf sol y t))
    rw [abs_neg, ← sub_eq_add_neg] at e2
    rw [abs_of_nonneg (mul_nonneg hG0.le hdy0)] at e2
    rw [abs_of_nonneg hv0] at e1
    linarith
  have h2 : CZ * y ≤ CZ * yhi := mul_le_mul_of_nonneg_left hy.2.le hCZ0
  have h3 : G * (((d : ℝ) - 1) / y) ≤ G * (((d : ℝ) - 1) / ylo) :=
    mul_le_mul_of_nonneg_left hdy1 hG0.le
  have hgl : 1 ≤ (L.g tf) ^ 2 * G := by
    have hgt := L.g_pos t ht0'.le
    have hmono : L.g t ≤ L.g tf := L.g_monotoneOn (mem_Ici.mpr ht0'.le)
      (mem_Ici.mpr (by linarith [ht.1, ht.2])) ht.2
    show 1 ≤ (L.g tf) ^ 2 * (L.g t)⁻¹ ^ 2
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hgt.le hmono 2
  have hβ00 : 0 ≤ β0 := by rw [hβ0]; exact add_nonneg hdlo (mul_nonneg hA (sq_nonneg _))
  have e3 : β0 * G ≤ β0 * (G * (1 - sol.MHat y t)⁻¹) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hG0.le hib1) hβ00
  have e4 : β0 * G = G * (((d : ℝ) - 1) / ylo) + (CZ * yhi + v) * ((L.g tf) ^ 2 * G) := by
    rw [hβ0]; ring
  have e5 : (CZ * yhi + v) * 1 ≤ (CZ * yhi + v) * ((L.g tf) ^ 2 * G) :=
    mul_le_mul_of_nonneg_left hgl hA
  linarith

/-- Pointwise sub-solution inequality for w = ψ - N̂ (pure algebra). -/
lemma subsol_point (sol : ColsonSol L d κ .M1) {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {A0 lam t0 c0 v l S β0 Kc : ℝ} (hA0 : 0 < A0) (hl : 0 < l)
    {y t : ℝ} (hy : 0 < y) (ht : 0 < t)
    (hσS : (L.g t)⁻¹ ^ 2 * (1 - sol.MHat y t)⁻¹ ≤ S)
    (hβσ : |(L.g t)⁻¹ ^ 2 * (((d : ℝ) - 1) / y) - Ztf sol y t + v| ≤
      β0 * ((L.g t)⁻¹ ^ 2 * (1 - sol.MHat y t)⁻¹))
    (hlam : lam = S * ((3 / 8) * (5 / l + β0) ^ 2) + Kc)
    (hreact : 0 ≤ (Kc + 1 - (d : ℝ) * L.gamma t - sol.NHat y t) * sol.NHat y t) :
    psiBt sol A0 lam t0 c0 v l y t - sol.NHat_t y t ≤
      ((L.g t)⁻¹ ^ 2 * (1 - sol.MHat y t)) *
          (psiByy sol A0 lam t0 c0 v l y t - sol.NHat_yy y t) +
        ((L.g t)⁻¹ ^ 2 * ((1 - sol.MHat y t) * (((d : ℝ) - 1) / y) - sol.MHat_y y t)) *
          (psiBy sol A0 lam t0 c0 v l y t - sol.NHat_y y t) +
        (-Kc) * (psiB sol A0 lam t0 c0 v l y t - sol.NHat y t) := by
  have hpde := sol.tumour_pde y hy t ht
  set G := (L.g t)⁻¹ ^ 2 with hGdef
  obtain ⟨hG0, _⟩ := L.diffCoef_mem ht.le
  set ib := (1 - sol.MHat y t)⁻¹ with hibdef
  have hp := one_sub_M_pos hmb1 hM hy.le ht.le
  have hibm : (1 - sol.MHat y t) * ib = 1 := mul_inv_cancel₀ hp.ne'
  have hib0 : 0 < ib := inv_pos.mpr hp
  set ξ := Zf sol y t - cenB c0 v t0 t with hξ
  set b0 := Spread.bump l ξ
  set b1 := Spread.bump1 l ξ
  set b2 := Spread.bump2 l ξ
  set E := Eamp A0 lam t0 t with hEdef
  have hE : 0 < E := by rw [hEdef]; unfold Eamp; positivity
  set σ := G * ib with hσdef
  set β := G * (((d : ℝ) - 1) / y) - Ztf sol y t + v with hβdef
  have hσ0 : 0 < σ := by positivity
  have hkey := bump_var_ineq (z := ξ) hl hσ0 hσS hβσ
  have hop : (G * (1 - sol.MHat y t)) * psiByy sol A0 lam t0 c0 v l y t +
      (G * ((1 - sol.MHat y t) * (((d : ℝ) - 1) / y) - sol.MHat_y y t)) *
        psiBy sol A0 lam t0 c0 v l y t =
      E * (σ * b2 + G * (((d : ℝ) - 1) / y) * b1) := by
    unfold psiByy psiBy
    rw [← hEdef, ← hξ]
    linear_combination (G * E * b2 * ib + G * E * b1 * sol.MHat_y y t * ib +
      G * E * b1 * (((d : ℝ) - 1) / y)) * hibm
  have hpt : psiBt sol A0 lam t0 c0 v l y t = E * ((-lam) * b0 + b1 * (Ztf sol y t - v)) := by
    unfold psiBt; rw [← hEdef, ← hξ]
  have hps : psiB sol A0 lam t0 c0 v l y t = E * b0 := by unfold psiB; rw [← hEdef, ← hξ]
  have hscal : (-lam) * b0 + b1 * (Ztf sol y t - v) ≤
      σ * b2 + G * (((d : ℝ) - 1) / y) * b1 - Kc * b0 := by
    have e4 : β * b1 = G * (((d : ℝ) - 1) / y) * b1 - b1 * (Ztf sol y t - v) := by
      rw [hβdef]; ring
    have e5 : (-lam) * b0 = -(S * ((3 / 8) * (5 / l + β0) ^ 2)) * b0 - Kc * b0 := by
      rw [hlam]; ring
    linarith
  have hfin := mul_le_mul_of_nonneg_left hscal hE.le
  have e6 : E * (σ * b2 + G * (((d : ℝ) - 1) / y) * b1 - Kc * b0) =
      E * (σ * b2 + G * (((d : ℝ) - 1) / y) * b1) - Kc * (E * b0) := by ring
  rw [e6] at hfin
  set a' := G * (1 - sol.MHat y t)
  set b' := G * ((1 - sol.MHat y t) * (((d : ℝ) - 1) / y) - sol.MHat_y y t)
  have hpde' : sol.NHat_t y t = (a' * sol.NHat_yy y t + b' * sol.NHat_y y t) +
      (1 - (d : ℝ) * L.gamma t) * sol.NHat y t - sol.NHat y t ^ 2 := by
    rw [hpde]; ring
  have hexp : a' * (psiByy sol A0 lam t0 c0 v l y t - sol.NHat_yy y t) +
      b' * (psiBy sol A0 lam t0 c0 v l y t - sol.NHat_y y t) =
      (a' * psiByy sol A0 lam t0 c0 v l y t + b' * psiBy sol A0 lam t0 c0 v l y t) -
      (a' * sol.NHat_yy y t + b' * sol.NHat_y y t) := by ring
  rw [hexp, hop, hpt, hps, hpde']
  linarith [hfin, hreact]

/-- **Core comparison.**  With the explicit rate λ (depending on Y through v and y_hi),
η₁ e^{-λ (t_f - t₀)} ≤ N̂(Y, t_f). -/
theorem gauss_core (sol : ColsonSol L d κ .M1) (hd : 0 < d) (hκ : 0 ≤ κ) {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb) {B : ℝ}
    (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    {t0 ya l η1 tf Γ : ℝ} (ht0 : 0 < t0) (hya : 0 < ya) (hl : 0 < l) (hη1 : 0 < η1)
    (hlya : l ≤ ya / 2) (hseed : ∀ y ∈ Icc (ya - l) (ya + l), η1 ≤ sol.NHat y t0)
    (htf : t0 < tf) (hΓ : ∀ t ∈ Icc 0 tf, L.gamma t ≤ Γ)
    {Y v ylo yhi CZ β0 lam : ℝ} (hY : ya * (1 - mb)⁻¹ ≤ Y)
    (hv : v = (Zf sol Y tf - Zf sol ya t0) / (tf - t0))
    (hylo : ylo = (1 - mb) * ya / 2) (hyhi : yhi = Y * (1 - mb)⁻¹ + l)
    (hCZ : CZ = κ * B * ((1 - mb)⁻¹) ^ 2)
    (hβ0 : β0 = ((d : ℝ) - 1) / ylo + (CZ * yhi + v) * (L.g tf) ^ 2)
    (hlam : lam = (1 - mb)⁻¹ * ((3 / 8) * (5 / l + β0) ^ 2) + ((d : ℝ) * Γ + B)) :
    η1 * Real.exp (-lam * (tf - t0)) ≤ sol.NHat Y tf := by
  have h1mb : 0 < 1 - mb := by linarith
  have hinv1 : 1 ≤ (1 - mb)⁻¹ := by
    rw [one_le_inv₀ h1mb]
    have h0 := sol.M_nonneg 0 le_rfl 0 le_rfl
    have h1 := hM 0 le_rfl 0 le_rfl
    linarith
  have hτ : 0 < tf - t0 := by linarith
  have hylo0 : 0 < ylo := by rw [hylo]; positivity
  have hylo_inv : ylo * (1 - mb)⁻¹ = ya / 2 := by rw [hylo]; field_simp
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY
  have hyloY : ylo < Y := by
    have h1 : ylo ≤ ya / 2 := by rw [← hylo_inv]; exact le_mul_of_one_le_right hylo0.le hinv1
    have h2 : ya ≤ ya * (1 - mb)⁻¹ := le_mul_of_one_le_right hya.le hinv1
    linarith
  have hYyhi : Y < yhi := by
    rw [hyhi]; have := le_mul_of_one_le_right hY0 hinv1; linarith
  have hylohi : ylo ≤ yhi := by linarith
  set c0 := Zf sol ya t0 with hc0
  set c1 := Zf sol Y tf with hc1
  have hc0ge : ya ≤ c0 := Z_ge_self hmb1 hM hya.le ht0
  have hc1le : c1 ≤ Y * (1 - mb)⁻¹ := Z_le hmb1 hM hY0 (lt_trans ht0 htf)
  have hc1ge : Y ≤ c1 := Z_ge_self hmb1 hM hY0 (lt_trans ht0 htf)
  have hc0le : c0 ≤ ya * (1 - mb)⁻¹ := Z_le hmb1 hM hya.le ht0
  have hv0 : 0 ≤ v := by
    rw [hv]; exact div_nonneg (by linarith) hτ.le
  have hcen_lo : ∀ t, t0 ≤ t → c0 ≤ cenB c0 v t0 t := fun t ht => by
    unfold cenB
    have := mul_nonneg hv0 (sub_nonneg.mpr ht)
    linarith
  have hcen_hi : ∀ t, t ≤ tf → cenB c0 v t0 t ≤ c1 := fun t ht => by
    unfold cenB
    have : v * (t - t0) ≤ v * (tf - t0) := mul_le_mul_of_nonneg_left (by linarith) hv0
    have h2 : v * (tf - t0) = c1 - c0 := by rw [hv]; field_simp
    linarith
  have hcen_tf : cenB c0 v t0 tf = c1 := by
    unfold cenB; rw [hv]; field_simp; ring
  have hsub : Dom t0 tf (fun _ => ylo) (fun _ => yhi) ⊆ Ici 0 ×ˢ Ioi 0 :=
    fun p hp => ⟨le_trans hylo0.le hp.2.1, lt_of_lt_of_le ht0 hp.1.1⟩
  have hmp := dirichlet_mp_var (t0 := t0) (T := tf) htf.le (α := fun _ => ylo) (β := fun _ => yhi)
    (fun _ _ => hylohi) continuousOn_const continuousOn_const
    (w := fun y t => psiB sol η1 lam t0 c0 v l y t - sol.NHat y t)
    (wt := fun y t => psiBt sol η1 lam t0 c0 v l y t - sol.NHat_t y t)
    (wy := fun y t => psiBy sol η1 lam t0 c0 v l y t - sol.NHat_y y t)
    (wyy := fun y t => psiByy sol η1 lam t0 c0 v l y t - sol.NHat_yy y t)
    (a := fun y t => (L.g t)⁻¹ ^ 2 * (1 - sol.MHat y t))
    (b := fun y t => (L.g t)⁻¹ ^ 2 * ((1 - sol.MHat y t) * (((d : ℝ) - 1) / y) - sol.MHat_y y t))
    (K := -((d : ℝ) * Γ + B))
    (((psi_contOn sol hmb1 hM hκ hB η1 lam t0 c0 v l).mono hsub).sub (sol.N_cont.mono hsub))
    (fun t ht y hy => by
      have := one_sub_M_pos hmb1 hM (y := y) (t := t) (le_trans hylo0.le hy.1.le)
        (by linarith [ht.1])
      obtain ⟨hG0, _⟩ := L.diffCoef_mem (t := t) (by linarith [ht.1])
      positivity)
    (fun t ht y hy => (psiB_hasDerivAt_t hmb1 hM η1 lam t0 c0 v l
        (le_trans hylo0.le hy.1.le) (lt_trans ht0 ht.1) hκ hB).sub
      (sol.hasDeriv_Nt y (le_trans hylo0.le hy.1.le) t (lt_trans ht0 ht.1)))
    (fun t ht y hy => (psiB_hasDerivAt_y hmb1 hM η1 lam t0 c0 v l (lt_trans hylo0 hy.1)
        (lt_trans ht0 ht.1)).sub
      ((sol.hasDeriv_Ny y (lt_trans hylo0 hy.1).le t (lt_trans ht0 ht.1)).hasDerivAt
        (Ici_mem_nhds (lt_trans hylo0 hy.1))))
    (fun t ht y hy => (psiBy_hasDerivAt_y hmb1 hM η1 lam t0 c0 v l (lt_trans hylo0 hy.1)
        (lt_trans ht0 ht.1)).sub (sol.hasDeriv_Nyy y (lt_trans hylo0 hy.1) t (lt_trans ht0 ht.1)))
    (fun t ht y hy _ => by
      have hy0 : 0 < y := lt_trans hylo0 hy.1
      have ht0' : 0 < t := lt_trans ht0 ht.1
      have hγ := hΓ t ⟨ht0'.le, ht.2⟩
      have hN0 := sol.N_nonneg y hy0.le t ht0'.le
      have hNB := hB y hy0.le t ht0'.le
      have hdγ : (d : ℝ) * L.gamma t ≤ (d : ℝ) * Γ :=
        mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg d)
      have hreact : 0 ≤ ((d : ℝ) * Γ + B + 1 - (d : ℝ) * L.gamma t - sol.NHat y t) *
          sol.NHat y t := mul_nonneg (by linarith) hN0
      exact subsol_point sol hmb1 hM hη1 hl hy0 ht0' (sigma_le sol hmb1 hM hy0.le ht0'.le)
        (beta_bound sol hd hmb1 hM hκ hB hylo0 hy ht0 ht hv0 hCZ hβ0) hlam hreact)
    (fun t ht => by
      have ht0' : 0 < t := lt_of_lt_of_le ht0 ht.1
      have hZ := Z_le hmb1 hM hylo0.le ht0' (y := ylo)
      rw [hylo_inv] at hZ
      have hc := hcen_lo t ht.1
      have hge : l ≤ -(Zf sol ylo t - cenB c0 v t0 t) := by linarith only [hZ, hc, hc0ge, hlya]
      have hz : l ≤ |Zf sol ylo t - cenB c0 v t0 t| := le_trans hge (neg_le_abs _)
      show psiB sol η1 lam t0 c0 v l ylo t - sol.NHat ylo t ≤ 0
      rw [psi_zero_of hl hz]
      linarith only [sol.N_nonneg ylo hylo0.le t ht0'.le])
    (fun t ht => by
      have ht0' : 0 < t := lt_of_lt_of_le ht0 ht.1
      have hyhi0 : 0 ≤ yhi := le_trans hylo0.le hylohi
      have hZ := Z_ge_self hmb1 hM hyhi0 ht0'
      have hc := hcen_hi t ht.2
      have hge : l ≤ Zf sol yhi t - cenB c0 v t0 t := by linarith only [hZ, hc, hc1le, hyhi]
      have hz : l ≤ |Zf sol yhi t - cenB c0 v t0 t| := le_trans hge (le_abs_self _)
      show psiB sol η1 lam t0 c0 v l yhi t - sol.NHat yhi t ≤ 0
      rw [psi_zero_of hl hz]
      linarith only [sol.N_nonneg yhi hyhi0 t ht0'.le])
    (fun y hy => psi_init sol hmb1 hM ht0 hya hl hη1 (le_trans hylo0.le hy.1) hseed)
  have hres := hmp tf ⟨htf.le, le_rfl⟩ Y ⟨hyloY.le, hYyhi.le⟩
  unfold psiB at hres
  rw [hcen_tf, sub_self, Spread.bump_zero, mul_one] at hres
  unfold Eamp at hres
  linarith

/-- **Gaussian lower bound.**  For every t_f > t₀ there is C with
N̂(Y, t_f) ≥ exp(-C (1 + Y²)) for all Y ≥ y_a/(1 - m̄). -/
theorem gauss_lower (sol : ColsonSol L d κ .M1) (hd : 0 < d) (hκ : 0 ≤ κ) {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb) {B : ℝ}
    (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    {t0 ya l η1 : ℝ} (ht0 : 0 < t0) (hya : 0 < ya) (hl : 0 < l) (hη1 : 0 < η1)
    (hlya : l ≤ ya / 2) (hseed : ∀ y ∈ Icc (ya - l) (ya + l), η1 ≤ sol.NHat y t0)
    {tf : ℝ} (htf : t0 < tf) :
    ∃ C, ∀ Y ≥ ya * (1 - mb)⁻¹, Real.exp (-C * (1 + Y ^ 2)) ≤ sol.NHat Y tf := by
  obtain ⟨Γ, _, hΓ⟩ := gamma_bdd L tf
  have h1mb : 0 < 1 - mb := by linarith
  set S := (1 - mb)⁻¹ with hS
  have hS0 : 0 < S := inv_pos.mpr h1mb
  have hτ : 0 < tf - t0 := by linarith
  set τ := tf - t0 with hτdef
  have hB0 : 0 ≤ B := le_trans (sol.N_nonneg 0 le_rfl 0 le_rfl) (hB 0 le_rfl 0 le_rfl)
  set CZ := κ * B * S ^ 2 with hCZ
  have hCZ0 : 0 ≤ CZ := by positivity
  set ylo := (1 - mb) * ya / 2 with hylo
  have hylo0 : 0 < ylo := by positivity
  set D := ((d : ℝ) - 1) / ylo with hD
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hD0 : 0 ≤ D := div_nonneg hd1 hylo0.le
  set g2 := (L.g tf) ^ 2 with hg2
  have hg20 : 0 ≤ g2 := sq_nonneg _
  set P' := 5 / l + (D + CZ * l * g2) with hP'
  have hP'0 : 0 ≤ P' := by positivity
  set Q := (CZ * S + S / τ) * g2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Kc := (d : ℝ) * Γ + B with hKc
  set C0 := τ * (S * (3 / 4) * P' ^ 2 + |Kc|) + τ * S * (3 / 4) * Q ^ 2 with hC0
  refine ⟨|Real.log η1| + C0, fun Y hY => ?_⟩
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY
  set v := (Zf sol Y tf - Zf sol ya t0) / τ with hv
  set yhi := Y * S + l with hyhi
  set β0 := D + (CZ * yhi + v) * g2 with hβ0
  set lam := S * ((3 / 8) * (5 / l + β0) ^ 2) + Kc with hlam
  have hcore := gauss_core sol hd hκ hmb1 hM hB ht0 hya hl hη1 hlya hseed htf hΓ hY hv hylo hyhi
    hCZ hβ0 hlam
  -- bound on v
  have hc1le : Zf sol Y tf ≤ Y * S := Z_le hmb1 hM hY0 (lt_trans ht0 htf)
  have hc0ge : ya ≤ Zf sol ya t0 := Z_ge_self hmb1 hM hya.le ht0
  have hc1ge : Y ≤ Zf sol Y tf := Z_ge_self hmb1 hM hY0 (lt_trans ht0 htf)
  have hc0le : Zf sol ya t0 ≤ ya * S := Z_le hmb1 hM hya.le ht0
  have hv0 : 0 ≤ v := div_nonneg (by linarith) hτ.le
  have hvle : v ≤ Y * S / τ := div_le_div_of_nonneg_right (by linarith) hτ.le
  -- bound on β0
  have hβ0le : 5 / l + β0 ≤ P' + Q * Y := by
    have h1 : (CZ * yhi + v) * g2 ≤ (CZ * (Y * S + l) + Y * S / τ) * g2 :=
      mul_le_mul_of_nonneg_right (by rw [hyhi]; linarith) hg20
    have h2 : (CZ * (Y * S + l) + Y * S / τ) * g2 = CZ * l * g2 + Q * Y := by
      rw [hQ]; ring
    rw [hβ0, hP']; linarith
  have hβ0nn : 0 ≤ 5 / l + β0 := by
    have : 0 ≤ (CZ * yhi + v) * g2 := mul_nonneg (add_nonneg (mul_nonneg hCZ0 (by positivity)) hv0) hg20
    rw [hβ0]; positivity
  have hsq : (5 / l + β0) ^ 2 ≤ 2 * P' ^ 2 + 2 * Q ^ 2 * Y ^ 2 := by
    have h1 := pow_le_pow_left₀ hβ0nn hβ0le 2
    have e : 2 * P' ^ 2 + 2 * Q ^ 2 * Y ^ 2 - (P' + Q * Y) ^ 2 = (P' - Q * Y) ^ 2 := by ring
    linarith [sq_nonneg (P' - Q * Y)]
  have hlamτ : lam * τ ≤ C0 * (1 + Y ^ 2) := by
    have h1 : lam ≤ S * ((3 / 8) * (2 * P' ^ 2 + 2 * Q ^ 2 * Y ^ 2)) + |Kc| := by
      rw [hlam]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 3 / 8)) hS0.le
      linarith [le_abs_self Kc]
    have h2 := mul_le_mul_of_nonneg_right h1 hτ.le
    have h3 : (S * ((3 / 8) * (2 * P' ^ 2 + 2 * Q ^ 2 * Y ^ 2)) + |Kc|) * τ =
        τ * (S * (3 / 4) * P' ^ 2 + |Kc|) + τ * S * (3 / 4) * Q ^ 2 * Y ^ 2 := by ring
    have h4 : 0 ≤ τ * (S * (3 / 4) * P' ^ 2 + |Kc|) := by positivity
    have h5 : 0 ≤ τ * S * (3 / 4) * Q ^ 2 := by positivity
    have h6 : C0 * (1 + Y ^ 2) = τ * (S * (3 / 4) * P' ^ 2 + |Kc|) * (1 + Y ^ 2) +
        τ * S * (3 / 4) * Q ^ 2 * (1 + Y ^ 2) := by rw [hC0]; ring
    have h7 : 0 ≤ τ * (S * (3 / 4) * P' ^ 2 + |Kc|) * Y ^ 2 := mul_nonneg h4 (sq_nonneg Y)
    have h8 : τ * S * (3 / 4) * Q ^ 2 * (1 + Y ^ 2) =
        τ * S * (3 / 4) * Q ^ 2 + τ * S * (3 / 4) * Q ^ 2 * Y ^ 2 := by ring
    have h9 : τ * (S * (3 / 4) * P' ^ 2 + |Kc|) * (1 + Y ^ 2) =
        τ * (S * (3 / 4) * P' ^ 2 + |Kc|) + τ * (S * (3 / 4) * P' ^ 2 + |Kc|) * Y ^ 2 := by ring
    linarith
  calc Real.exp (-(|Real.log η1| + C0) * (1 + Y ^ 2))
      ≤ Real.exp (Real.log η1 + -lam * τ) := by
        apply Real.exp_le_exp.mpr
        have h1 : -|Real.log η1| ≤ Real.log η1 := neg_abs_le _
        have h2 : |Real.log η1| ≤ |Real.log η1| * (1 + Y ^ 2) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg Y])
        have e : -(|Real.log η1| + C0) * (1 + Y ^ 2) =
            -(|Real.log η1| * (1 + Y ^ 2)) - C0 * (1 + Y ^ 2) := by ring
        have e2 : -lam * τ = -(lam * τ) := by ring
        rw [e, e2]
        linarith
    _ = η1 * Real.exp (-lam * τ) := by rw [Real.exp_add, Real.exp_log hη1]
    _ ≤ sol.NHat Y tf := hcore

end GrowingHost.ColsonBreak

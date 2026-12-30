/-
  GrowingHost/SatExistPicard.lean

  Existence of a continuous radial mild solution with values in [0, 1] of
      U(t) = e^{-t} P_t U₀ + ∫₀ᵗ e^{-(t-s)} P_{t-s} g(U(s)) ds,   g(u) = 2u - u²,
  by Picard iteration from 0: |u_{n+1} - u_n| ≤ (2t)ⁿ/n!, uniform convergence on bounded
  time intervals, invariance of [0, 1] (g maps [0, 1] into [0, 1] and P is a Markov operator)
  and rotation invariance (the kernel is radial).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatExistDefs

open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatExist

variable {d : ℕ}

lemma gR_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ gR u := by unfold gR; nlinarith
lemma gR_le_one (u : ℝ) : gR u ≤ 1 := by unfold gR; nlinarith [sq_nonneg (u - 1)]
lemma abs_gR_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |gR u| ≤ 1 := by
  rw [abs_le]; constructor <;> [linarith [gR_nonneg h0 h1]; exact gR_le_one u]
lemma abs_gR_sub {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |gR u - gR v| ≤ 2 * |u - v| := by
  have e : gR u - gR v = (u - v) * (2 - u - v) := by unfold gR; ring
  rw [e, abs_mul, mul_comm]
  gcongr
  rw [abs_le]; constructor <;> linarith
@[fun_prop] lemma continuous_gR : Continuous gR := by unfold gR; fun_prop

/-- Admissible functions: continuous on ℝ^d × [0, ∞) with values in [0, 1] there. -/
def Adm (U : Sp d → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : Sp d × ℝ => U p.1 p.2) (univ ×ˢ Ici 0) ∧
    ∀ x, ∀ t ≥ 0, 0 ≤ U x t ∧ U x t ≤ 1

lemma Adm.contG {U : Sp d → ℝ → ℝ} (hU : Adm U) :
    ContinuousOn (fun p : Sp d × ℝ => gR (U p.1 p.2)) (univ ×ˢ Ici 0) :=
  continuous_gR.comp_continuousOn hU.1

lemma Adm.boundG {U : Sp d → ℝ → ℝ} (hU : Adm U) : ∀ y, ∀ s ∈ Ici (0:ℝ), |gR (U y s)| ≤ 1 :=
  fun y s hs => abs_gR_le (hU.2 y s hs).1 (hU.2 y s hs).2

/-! ### Change of variables s = tθ -/

lemma integral_scale (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in (0:ℝ)..t, f s = t * ∫ θ in (0:ℝ)..1, f (t * θ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [intervalIntegral.integral_comp_mul_left (fun s => f s) ht, mul_zero, mul_one, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- Continuity of the Duhamel term of a bounded continuous family. -/
theorem contOn_duhamel {F : Sp d → ℝ → ℝ}
    (hF : ContinuousOn (fun p : Sp d × ℝ => F p.1 p.2) (univ ×ˢ Ici 0))
    (hFb : ∀ y, ∀ s ∈ Ici (0:ℝ), |F y s| ≤ 1) :
    ContinuousOn (fun p : Sp d × ℝ => ∫ s in (0:ℝ)..p.2,
      Real.exp (-(p.2 - s)) * KI (phi d) (fun y => F y s) p.1 (Real.sqrt (p.2 - s)))
      (univ ×ˢ Ici 0) := by
  simp_rw [integral_scale _ (Prod.snd _)]
  refine continuousOn_snd.mul ?_
  -- joint continuity in (p, θ)
  have hjoint : ContinuousOn (fun q : (Sp d × ℝ) × ℝ =>
      Real.exp (-(q.1.2 - q.1.2 * q.2)) *
        KI (phi d) (fun y => F y (q.1.2 * q.2)) q.1.1 (Real.sqrt (q.1.2 - q.1.2 * q.2)))
      ((univ ×ˢ Ici 0) ×ˢ Icc 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    refine contOn_KI_comp integrable_phi hF hFb (by fun_prop) (by fun_prop) (by fun_prop) ?_
    rintro ⟨⟨x, t⟩, θ⟩ ⟨⟨-, ht⟩, hθ0, -⟩
    exact mul_nonneg ht hθ0
  have hθ : ∀ p ∈ (univ ×ˢ Ici (0:ℝ) : Set (Sp d × ℝ)), ContinuousOn (fun θ : ℝ =>
      Real.exp (-(p.2 - p.2 * θ)) *
        KI (phi d) (fun y => F y (p.2 * θ)) p.1 (Real.sqrt (p.2 - p.2 * θ))) (Icc 0 1) := by
    intro p hp
    exact hjoint.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hp, hθ⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine continuousOn_of_dominated (bound := fun _ => (1:ℝ)) (fun p hp => ?_)
    (fun p hp => ?_) (integrable_const _) ?_
  · exact ((hθ p hp).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun θ hθ => ?_
    obtain ⟨-, ht⟩ := hp
    have ht' : (0:ℝ) ≤ p.2 := ht
    have h1 : 0 ≤ p.2 - p.2 * θ := by nlinarith [hθ.2]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : Real.exp (-(p.2 - p.2 * θ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := abs_KI_phi_le (continuous_slice hF (show p.2 * θ ∈ Ici 0 from
      mul_nonneg ht' hθ.1.le)) (fun y => hFb y _ (mul_nonneg ht' hθ.1.le)) p.1
      (Real.sqrt (p.2 - p.2 * θ))
    calc Real.exp (-(p.2 - p.2 * θ)) * |KI (phi d) (fun y => F y (p.2 * θ)) p.1
          (Real.sqrt (p.2 - p.2 * θ))| ≤ 1 * 1 :=
          mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun θ hθ => ?_
    exact hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun p hp =>
      ⟨hp, hθ.1.le, hθ.2⟩


/-! ### The Duhamel map on admissible functions -/

lemma integral_exp_sub {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, Real.exp (-(t - s)) = 1 - Real.exp (-t) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (-(t - s)))
    (fun s _ => ?_) ((by fun_prop : Continuous fun s => Real.exp (-(t - s))).intervalIntegrable _ _)]
  · simp
  · have h1 : HasDerivAt (fun s : ℝ => -(t - s)) 1 s := by
      have := ((hasDerivAt_id' s).const_sub t).neg
      refine this.congr_deriv (by ring)
    simpa using h1.exp


section PhiMap

variable {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
include hU0c hU0

lemma abs_U0 : ∀ y, |U0 y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hU0 y).1], (hU0 y).2⟩

lemma contOn_term1 :
    ContinuousOn (fun p : Sp d × ℝ => Real.exp (-p.2) * KI (phi d) U0 p.1 (Real.sqrt p.2))
      (univ ×ˢ Ici 0) := by
  have hF : ContinuousOn (fun q : Sp d × ℝ => (fun y (_ : ℝ) => U0 y) q.1 q.2) (univ ×ˢ Ici 0) :=
    (hU0c.comp continuous_fst).continuousOn
  have := contOn_KI_comp (X := Sp d × ℝ) integrable_phi hF (M := 1) (fun y s _ => abs_U0 hU0c hU0 y)
    (xf := Prod.fst) (sf := Prod.snd) (af := (fun p => Real.sqrt p.2))
    (S := univ ×ˢ Ici 0) continuousOn_fst
    (by fun_prop) continuousOn_snd (fun p hp => hp.2)
  exact ContinuousOn.mul (by fun_prop) this

/-- The s-integrand of the Duhamel term is continuous on [0, t]. -/
lemma contOn_integrand {U : Sp d → ℝ → ℝ} (hU : Adm U) (x : Sp d) (t : ℝ) :
    ContinuousOn (fun s => Real.exp (-(t - s)) * KI (phi d) (fun y => gR (U y s)) x
      (Real.sqrt (t - s))) (Icc 0 t) := by
  refine ContinuousOn.mul (by fun_prop) ?_
  exact contOn_KI_comp (X := ℝ) integrable_phi hU.contG hU.boundG (xf := (fun _ => x))
    (sf := id) (af := (fun s => Real.sqrt (t - s))) continuousOn_const (by fun_prop)
    continuousOn_id (fun s hs => hs.1)

theorem Adm.Phi {U : Sp d → ℝ → ℝ} (hU : Adm U) : Adm (Phi U0 U) := by
  refine ⟨(contOn_term1 hU0c hU0).add (contOn_duhamel hU.contG hU.boundG), fun x t ht => ?_⟩
  have hint := (contOn_integrand hU0c hU0 hU x t).intervalIntegrable_of_Icc (μ := volume) ht
  have hP0 : 0 ≤ KI (phi d) U0 x (Real.sqrt t) := KI_phi_nonneg (fun y => (hU0 y).1) x _
  have hP1 : KI (phi d) U0 x (Real.sqrt t) ≤ 1 :=
    KI_phi_le hU0c (abs_U0 hU0c hU0) (fun y => (hU0 y).2) x _
  have hIs : ∀ s ∈ Icc 0 t, 0 ≤ Real.exp (-(t - s)) * KI (phi d) (fun y => gR (U y s)) x
      (Real.sqrt (t - s)) ∧ Real.exp (-(t - s)) * KI (phi d) (fun y => gR (U y s)) x
      (Real.sqrt (t - s)) ≤ Real.exp (-(t - s)) := by
    intro s hs
    have hk0 := KI_phi_nonneg (fun y => gR_nonneg (hU.2 y s hs.1).1 (hU.2 y s hs.1).2) x
      (Real.sqrt (t - s))
    have hk1 := KI_phi_le (continuous_slice (F := fun y s => gR (U y s)) hU.contG (show s ∈ Ici 0 from hs.1))
      (fun y => hU.boundG y s hs.1) (fun y => gR_le_one _) x (Real.sqrt (t - s))
    exact ⟨mul_nonneg (Real.exp_pos _).le hk0,
      mul_le_of_le_one_right (Real.exp_pos _).le hk1⟩
  unfold GrowingHost.SatExist.Phi
  constructor
  · exact add_nonneg (mul_nonneg (Real.exp_pos _).le hP0)
      (intervalIntegral.integral_nonneg ht fun s hs => (hIs s hs).1)
  · have h2 := intervalIntegral.integral_mono_on ht hint
      ((by fun_prop : Continuous fun s => Real.exp (-(t - s))).intervalIntegrable _ _)
      fun s hs => (hIs s hs).2
    rw [integral_exp_sub ht] at h2
    have h1 : Real.exp (-t) * KI (phi d) U0 x (Real.sqrt t) ≤ Real.exp (-t) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hP1
    linarith

/-- Lipschitz estimate of the Duhamel map. -/
theorem Phi_sub_le {U V : Sp d → ℝ → ℝ} (hU : Adm U) (hV : Adm V) {t : ℝ} (ht : 0 ≤ t)
    {B : ℝ → ℝ} (hBc : Continuous B) (hB : ∀ y, ∀ s ∈ Icc 0 t, |U y s - V y s| ≤ B s)
    (x : Sp d) : |Phi U0 U x t - Phi U0 V x t| ≤ 2 * ∫ s in (0:ℝ)..t, B s := by
  unfold GrowingHost.SatExist.Phi
  have hiU := (contOn_integrand hU0c hU0 hU x t).intervalIntegrable_of_Icc (μ := volume) ht
  have hiV := (contOn_integrand hU0c hU0 hV x t).intervalIntegrable_of_Icc (μ := volume) ht
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hiU hiV,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  refine intervalIntegral.integral_mono_on ht (hiU.sub hiV).abs
    ((hBc.intervalIntegrable _ _).const_mul 2) fun s hs => ?_
  have hs0 : s ∈ Ici (0:ℝ) := hs.1
  rw [← mul_sub, ← KI_sub (h₁ := fun y => gR (U y s)) (h₂ := fun y => gR (V y s)) integrable_phi (continuous_slice (F := fun y s => gR (U y s)) hU.contG hs0)
    (continuous_slice (F := fun y s => gR (V y s)) hV.contG hs0) (fun y => hU.boundG y s hs0) (fun y => hV.boundG y s hs0)]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hbd : ∀ y, |gR (U y s) - gR (V y s)| ≤ 2 * B s := fun y =>
    (abs_gR_sub (hU.2 y s hs0).1 (hU.2 y s hs0).2 (hV.2 y s hs0).1 (hV.2 y s hs0).2).trans
      (by linarith [hB y s hs])
  have hk := abs_KI_phi_le ((continuous_slice (F := fun y s => gR (U y s)) hU.contG hs0).sub (continuous_slice (F := fun y s => gR (V y s)) hV.contG hs0))
    hbd x (Real.sqrt (t - s))
  have he : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.2])
  calc Real.exp (-(t - s)) * |KI (phi d) (fun y => gR (U y s) - gR (V y s)) x (Real.sqrt (t - s))|
      ≤ 1 * (2 * B s) := mul_le_mul he hk (abs_nonneg _) zero_le_one
    _ = 2 * B s := one_mul _

end PhiMap


/-! ### Picard iteration -/

/-- Picard iterates from 0. -/
def pic (U0 : Sp d → ℝ) : ℕ → Sp d → ℝ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => Phi U0 (pic U0 n)

lemma integral_pow_fact (n : ℕ) (t : ℝ) :
    2 * ∫ s in (0:ℝ)..t, (2 * s) ^ n / (n.factorial : ℝ) =
      (2 * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have e : (fun s : ℝ => (2 * s) ^ n / (n.factorial : ℝ)) =
      fun s => (2 ^ n / (n.factorial : ℝ)) * s ^ n := by
    funext s; rw [mul_pow]; ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma summable_bound (T : ℝ) : Summable fun n : ℕ => (2 * T) ^ n / (n.factorial : ℝ) :=
  Real.summable_pow_div_factorial (2 * T)

/-- Tail of the exponential series. -/
def tail (T : ℝ) (N : ℕ) : ℝ := ∑' n : ℕ, (2 * T) ^ (n + N) / ((n + N).factorial : ℝ)

lemma tail_tendsto (T : ℝ) : Tendsto (tail T) atTop (𝓝 0) :=
  tendsto_sum_nat_add fun n => (2 * T) ^ n / (n.factorial : ℝ)

lemma tail_nonneg (T : ℝ) (hT : 0 ≤ T) (N : ℕ) : 0 ≤ tail T N :=
  tsum_nonneg fun n => by positivity

section Iter

variable {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
include hU0c hU0

lemma adm_pic (n : ℕ) : Adm (pic U0 n) := by
  induction n with
  | zero => exact ⟨continuousOn_const, fun _ _ _ => ⟨le_rfl, zero_le_one⟩⟩
  | succ n ih => exact Adm.Phi hU0c hU0 ih

lemma pic_diff (n : ℕ) (x : Sp d) {t : ℝ} (ht : 0 ≤ t) :
    |pic U0 (n + 1) x t - pic U0 n x t| ≤ (2 * t) ^ n / (n.factorial : ℝ) := by
  induction n generalizing x t with
  | zero =>
    have h := (adm_pic hU0c hU0 1).2 x t ht
    simp only [pic, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_zero] at h ⊢
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  | succ n ih =>
    have := Phi_sub_le hU0c hU0 (adm_pic hU0c hU0 (n + 1)) (adm_pic hU0c hU0 n) ht
      (B := fun s => (2 * s) ^ n / (n.factorial : ℝ)) (by fun_prop)
      (fun y s hs => ih y hs.1) x
    rw [integral_pow_fact] at this
    simpa only [pic] using this

lemma diff_le_T (n : ℕ) (x : Sp d) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    |pic U0 (n + 1) x s - pic U0 n x s| ≤ (2 * T) ^ n / (n.factorial : ℝ) := by
  refine (pic_diff hU0c hU0 n x hs).trans ?_
  gcongr

/-- The limit of the Picard iterates. -/
def picLim (U0 : Sp d → ℝ) (x : Sp d) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (pic U0 (n + 1) x t - pic U0 n x t)

lemma summable_diff (x : Sp d) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n : ℕ => pic U0 (n + 1) x t - pic U0 n x t :=
  Summable.of_norm_bounded (summable_bound t) fun n => by
    rw [Real.norm_eq_abs]; exact pic_diff hU0c hU0 n x ht

lemma tendsto_pic (x : Sp d) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => pic U0 N x t) atTop (𝓝 (picLim U0 x t)) := by
  have h := (summable_diff hU0c hU0 x ht).hasSum.tendsto_sum_nat
  refine h.congr fun N => ?_
  rw [Finset.sum_range_sub (fun n => pic U0 n x t)]
  simp [pic]

lemma lim_sub_pic_le (N : ℕ) (x : Sp d) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    |picLim U0 x s - pic U0 N x s| ≤ tail T N := by
  have hsum := summable_diff hU0c hU0 x hs
  have e : picLim U0 x s - pic U0 N x s =
      ∑' n : ℕ, (pic U0 (n + N + 1) x s - pic U0 (n + N) x s) := by
    unfold picLim
    rw [← hsum.sum_add_tsum_nat_add N, Finset.sum_range_sub (fun n => pic U0 n x s)]
    simp [pic]
  rw [e]
  have hb : Summable fun n : ℕ => (2 * T) ^ (n + N) / ((n + N).factorial : ℝ) :=
    (summable_nat_add_iff N).2 (summable_bound T)
  have hs' := ((summable_nat_add_iff N).2 hsum).norm
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum (fun n => ?_) hs' hb)
  rw [Real.norm_eq_abs]; exact diff_le_T hU0c hU0 (n + N) x hs hsT

lemma picLim_bounds (x : Sp d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ picLim U0 x t ∧ picLim U0 x t ≤ 1 :=
  ⟨ge_of_tendsto' (tendsto_pic hU0c hU0 x ht) fun N => ((adm_pic hU0c hU0 N).2 x t ht).1,
    le_of_tendsto' (tendsto_pic hU0c hU0 x ht) fun N => ((adm_pic hU0c hU0 N).2 x t ht).2⟩

lemma picLim_contOn_T (T : ℝ) :
    ContinuousOn (fun p : Sp d × ℝ => picLim U0 p.1 p.2) (univ ×ˢ Icc 0 T) := by
  unfold picLim
  refine continuousOn_tsum (fun n => ?_) (summable_bound T) (fun n p hp => ?_)
  · exact ((adm_pic hU0c hU0 (n + 1)).1.sub (adm_pic hU0c hU0 n).1).mono
      (prod_mono subset_rfl Icc_subset_Ici_self)
  · rw [Real.norm_eq_abs]; exact diff_le_T hU0c hU0 n p.1 hp.2.1 hp.2.2

lemma picLim_contOn :
    ContinuousOn (fun p : Sp d × ℝ => picLim U0 p.1 p.2) (univ ×ˢ Ici 0) := by
  intro p hp
  have h := (picLim_contOn_T hU0c hU0 (p.2 + 1)) p ⟨mem_univ _, hp.2, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨univ ×ˢ Iio (p.2 + 1), isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, by
    simp only [mem_Iio]; linarith⟩, ?_⟩
  rintro q ⟨⟨-, hq1⟩, -, hq2⟩
  exact ⟨mem_univ _, hq2, (mem_Iio.1 hq1).le⟩

lemma adm_picLim : Adm (picLim U0) :=
  ⟨picLim_contOn hU0c hU0, fun x _ ht => picLim_bounds hU0c hU0 x ht⟩

lemma picLim_fixed (x : Sp d) {t : ℝ} (ht : 0 ≤ t) :
    picLim U0 x t = Phi U0 (picLim U0) x t := by
  have h1 : Tendsto (fun N => pic U0 (N + 1) x t) atTop (𝓝 (picLim U0 x t)) :=
    (tendsto_pic hU0c hU0 x ht).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N => pic U0 (N + 1) x t) atTop (𝓝 (Phi U0 (picLim U0) x t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (g := fun N => 2 * (t * tail t N))
      (by simpa using ((tail_tendsto t).const_mul t).const_mul 2)
    rw [Real.norm_eq_abs, abs_sub_comm]
    have := Phi_sub_le hU0c hU0 (adm_picLim hU0c hU0) (adm_pic hU0c hU0 N) ht
      (B := fun _ => tail t N) continuous_const
      (fun y s hs => lim_sub_pic_le hU0c hU0 N y hs.1 hs.2) x
    simpa [pic, intervalIntegral.integral_const] using this
  exact tendsto_nhds_unique h1 h2

end Iter

lemma pic_radial {U0 : Sp d → ℝ} (hrad : ∀ (Q : Sp d ≃ₗᵢ[ℝ] Sp d) y, U0 (Q y) = U0 y)
    (Q : Sp d ≃ₗᵢ[ℝ] Sp d) (n : ℕ) : ∀ x t, pic U0 n (Q x) t = pic U0 n x t := by
  induction n with
  | zero => intro x t; rfl
  | succ n ih =>
    intro x t
    simp only [pic, GrowingHost.SatExist.Phi]
    rw [← KI_phi_isometry Q U0 x, show (fun y => U0 (Q y)) = U0 from funext (hrad Q)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← KI_phi_isometry Q, show (fun y => gR (pic U0 n (Q y) s)) = fun y => gR (pic U0 n y s)
      from funext fun y => by rw [ih]]

/-- **Existence of the mild solution.** -/
theorem exists_mildSol (U0 : Sp d → ℝ) (hU0c : Continuous U0) (h0 : ∀ y, 0 ≤ U0 y)
    (h1 : ∀ y, U0 y ≤ 1) (hrad : ∀ (Q : Sp d ≃ₗᵢ[ℝ] Sp d) y, U0 (Q y) = U0 y) :
    Nonempty (MildSol d U0) := by
  have hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1 := fun y => ⟨h0 y, h1 y⟩
  exact ⟨{
    U := picLim U0
    cont := picLim_contOn hU0c hU0
    nonneg := fun x t ht => (picLim_bounds hU0c hU0 x ht).1
    le_one := fun x t ht => (picLim_bounds hU0c hU0 x ht).2
    mild := fun x t ht => picLim_fixed hU0c hU0 x ht
    radial := fun Q x t _ => by
      unfold picLim
      congr 1; ext n
      rw [pic_radial hrad Q, pic_radial hrad Q] }⟩

end GrowingHost.SatExist

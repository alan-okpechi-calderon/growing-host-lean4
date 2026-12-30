/-
  GrowingHost/SpreadBump.lean

  A C² compactly supported bump b_R(z) = ((1 - z²/R²)⁺)³ and the tilted, moving bump
  sub-solution
      S(y, t) = A(t) e^{-λ (y - Y(t))} b_R(y - Y(t)),   Y(t) = Y₀ + 2 λ s(t),
  of the growing-host Fisher–KPP equation.  The drift (d-1)/y ∂_y is absorbed through the
  elementary inequality b'' + β b' ≥ -(3/8)(5/R + β₀)² b for |β| ≤ β₀.  Used by
  `GrowingHost/Spreading.lean` (rev3 Theorem (unbdd-spread)(c)).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SpreadCompare

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.Spread

open MaxPrinciple

/-! ### The bump -/

/-- b_R(z) = ((1 - z²/R²)⁺)³. -/
def bump (R z : ℝ) : ℝ := psi (1 - z ^ 2 / R ^ 2)
/-- b_R'. -/
def bump1 (R z : ℝ) : ℝ := psi1 (1 - z ^ 2 / R ^ 2) * (-(2 * z / R ^ 2))
/-- b_R''. -/
def bump2 (R z : ℝ) : ℝ :=
  psi2 (1 - z ^ 2 / R ^ 2) * (-(2 * z / R ^ 2)) ^ 2 + psi1 (1 - z ^ 2 / R ^ 2) * (-(2 / R ^ 2))

lemma hasDerivAt_q (R z : ℝ) :
    HasDerivAt (fun z : ℝ => 1 - z ^ 2 / R ^ 2) (-(2 * z / R ^ 2)) z := by
  have h := ((hasDerivAt_pow 2 z).div_const (R ^ 2)).const_sub 1
  refine h.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_bump (R z : ℝ) : HasDerivAt (bump R) (bump1 R z) z :=
  (hasDerivAt_psi _).comp z (hasDerivAt_q R z)

lemma hasDerivAt_bump1 (R z : ℝ) : HasDerivAt (bump1 R) (bump2 R z) z := by
  have h1 := (hasDerivAt_psi1 (1 - z ^ 2 / R ^ 2)).comp z (hasDerivAt_q R z)
  have h2 : HasDerivAt (fun z : ℝ => -(2 * z / R ^ 2)) (-(2 / R ^ 2)) z := by
    have := ((hasDerivAt_id z).const_mul 2).div_const (R ^ 2)
    refine this.neg.congr_deriv ?_
    simp
  exact (h1.mul h2).congr_deriv (by unfold bump2; simp only [Function.comp_apply]; ring)

lemma continuous_bump (R : ℝ) : Continuous (bump R) :=
  continuous_psi.comp (by fun_prop)
lemma continuous_bump1 (R : ℝ) : Continuous (bump1 R) :=
  (continuous_psi1.comp (by fun_prop)).mul (by fun_prop)
lemma continuous_bump2 (R : ℝ) : Continuous (bump2 R) :=
  ((continuous_psi2.comp (by fun_prop)).mul (by fun_prop)).add
    ((continuous_psi1.comp (by fun_prop)).mul continuous_const)

lemma bump_nonneg (R z : ℝ) : 0 ≤ bump R z := psi_nonneg _

lemma bump_le_one (R z : ℝ) : bump R z ≤ 1 := by
  unfold bump psi
  have h1 : 1 - z ^ 2 / R ^ 2 ≤ 1 := by
    have : 0 ≤ z ^ 2 / R ^ 2 := by positivity
    linarith
  have h2 : max (1 - z ^ 2 / R ^ 2) 0 ≤ 1 := max_le h1 zero_le_one
  have h3 : 0 ≤ max (1 - z ^ 2 / R ^ 2) 0 := le_max_right _ _
  exact pow_le_one₀ h3 h2

lemma bump_zero (R : ℝ) : bump R 0 = 1 := by
  simp [bump, psi]

lemma q_nonpos_of {R z : ℝ} (hR : 0 < R) (hz : R ≤ |z|) : 1 - z ^ 2 / R ^ 2 ≤ 0 := by
  have h : R ^ 2 ≤ z ^ 2 := by
    have := pow_le_pow_left₀ hR.le hz 2
    simpa [sq_abs] using this
  have : 1 ≤ z ^ 2 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma bump_eq_zero {R z : ℝ} (hR : 0 < R) (hz : R ≤ |z|) : bump R z = 0 := by
  simp [bump, psi, max_eq_right (q_nonpos_of hR hz)]

lemma bump1_eq_zero {R z : ℝ} (hR : 0 < R) (hz : R ≤ |z|) : bump1 R z = 0 := by
  simp [bump1, psi1, max_eq_right (q_nonpos_of hR hz)]

lemma abs_lt_of_bump_pos {R z : ℝ} (hR : 0 < R) (hb : 0 < bump R z) : |z| < R := by
  by_contra h
  rw [not_lt] at h
  rw [bump_eq_zero hR h] at hb
  exact lt_irrefl _ hb

/-- **The drift inequality.**  For |β| ≤ β₀: b'' + β b' ≥ -(3/8)(5/R + β₀)² b. -/
lemma bump_ineq {R z β β0 : ℝ} (hR : 0 < R) (hβ : |β| ≤ β0) :
    -((3 / 8) * (5 / R + β0) ^ 2) * bump R z ≤ bump2 R z + β * bump1 R z := by
  set q := 1 - z ^ 2 / R ^ 2 with hq
  rcases le_or_gt q 0 with h | h
  · simp [bump, bump1, bump2, psi, psi1, psi2, ← hq, max_eq_right h]
  · have hm : max q 0 = q := max_eq_left h.le
    have hz : |z| ≤ R := by
      have h1 : z ^ 2 / R ^ 2 < 1 := by linarith
      rw [div_lt_one (by positivity)] at h1
      refine abs_le.mpr ⟨?_, ?_⟩
      · by_contra hc; push Not at hc; nlinarith
      · by_contra hc; push Not at hc; nlinarith
    have hβz : β * z ≤ β0 * R := by
      have h1 : |β * z| ≤ β0 * R := by
        rw [abs_mul]
        exact mul_le_mul hβ hz (abs_nonneg _) ((abs_nonneg _).trans hβ)
      exact (le_abs_self _).trans h1
    have hid : bump2 R z + β * bump1 R z - (-((3 / 8) * (5 / R + β0) ^ 2) * bump R z) =
        6 * q * ((2 / R - (5 / R + β0) * q / 4) ^ 2 + q * (β0 * R - β * z) / R ^ 2) := by
      simp only [bump, bump1, bump2, psi, psi1, psi2, ← hq, hm]
      rw [hq]
      field_simp
      ring
    have hnn : 0 ≤ 6 * q * ((2 / R - (5 / R + β0) * q / 4) ^ 2 + q * (β0 * R - β * z) / R ^ 2) := by
      have : 0 ≤ β0 * R - β * z := by linarith
      positivity
    linarith

/-! ### The tilted moving bump sub-solution -/

variable (L : GrowthLaw)

/-- Centre Y(t) = Y₀ + 2 λ s(t). -/
def cen (lam Y0 t : ℝ) : ℝ := Y0 + 2 * lam * L.s t

/-- S(y, t) = A(t) e^{-λ (y - Y(t))} b_R(y - Y(t)). -/
def Sb (A : ℝ → ℝ) (lam R Y0 y t : ℝ) : ℝ :=
  A t * Real.exp (-lam * (y - cen L lam Y0 t)) * bump R (y - cen L lam Y0 t)

def Sbt (A A' : ℝ → ℝ) (lam R Y0 y t : ℝ) : ℝ :=
  A' t * Real.exp (-lam * (y - cen L lam Y0 t)) * bump R (y - cen L lam Y0 t) +
  A t * (Real.exp (-lam * (y - cen L lam Y0 t)) * (lam * (2 * lam * (L.g t)⁻¹ ^ 2))) *
    bump R (y - cen L lam Y0 t) +
  A t * Real.exp (-lam * (y - cen L lam Y0 t)) *
    (bump1 R (y - cen L lam Y0 t) * (-(2 * lam * (L.g t)⁻¹ ^ 2)))

def Sby (A : ℝ → ℝ) (lam R Y0 y t : ℝ) : ℝ :=
  A t * Real.exp (-lam * (y - cen L lam Y0 t)) *
    (bump1 R (y - cen L lam Y0 t) - lam * bump R (y - cen L lam Y0 t))

def Sbyy (A : ℝ → ℝ) (lam R Y0 y t : ℝ) : ℝ :=
  A t * Real.exp (-lam * (y - cen L lam Y0 t)) *
    (bump2 R (y - cen L lam Y0 t) - 2 * lam * bump1 R (y - cen L lam Y0 t) +
      lam ^ 2 * bump R (y - cen L lam Y0 t))

lemma hasDerivAt_cen (lam Y0 : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cen L lam Y0) (2 * lam * (L.g t)⁻¹ ^ 2) t :=
  ((L.hasDerivAt_s ht).const_mul (2 * lam)).const_add Y0

lemma cen_contOn (lam Y0 : ℝ) : ContinuousOn (cen L lam Y0) (Ici 0) :=
  continuousOn_const.add (continuousOn_const.mul (BernoulliComp.s_contOn L))

lemma Sb_hasDerivAt_y (A : ℝ → ℝ) (lam R Y0 y t : ℝ) :
    HasDerivAt (fun r => Sb L A lam R Y0 r t) (Sby L A lam R Y0 y t) y := by
  unfold Sb Sby
  have hz : HasDerivAt (fun r : ℝ => r - cen L lam Y0 t) 1 y := (hasDerivAt_id y).sub_const _
  have hE : HasDerivAt (fun r : ℝ => Real.exp (-lam * (r - cen L lam Y0 t)))
      (Real.exp (-lam * (y - cen L lam Y0 t)) * (-lam * 1)) y := (hz.const_mul (-lam)).exp
  have hb : HasDerivAt (fun r : ℝ => bump R (r - cen L lam Y0 t))
      (bump1 R (y - cen L lam Y0 t) * 1) y := (hasDerivAt_bump R _).comp y hz
  exact ((hE.const_mul (A t)).mul hb).congr_deriv (by ring)

lemma Sby_hasDerivAt_y (A : ℝ → ℝ) (lam R Y0 y t : ℝ) :
    HasDerivAt (fun r => Sby L A lam R Y0 r t) (Sbyy L A lam R Y0 y t) y := by
  unfold Sby Sbyy
  have hz : HasDerivAt (fun r : ℝ => r - cen L lam Y0 t) 1 y := (hasDerivAt_id y).sub_const _
  have hE : HasDerivAt (fun r : ℝ => Real.exp (-lam * (r - cen L lam Y0 t)))
      (Real.exp (-lam * (y - cen L lam Y0 t)) * (-lam * 1)) y := (hz.const_mul (-lam)).exp
  have hb : HasDerivAt (fun r : ℝ => bump R (r - cen L lam Y0 t))
      (bump1 R (y - cen L lam Y0 t) * 1) y := (hasDerivAt_bump R _).comp y hz
  have hb1 : HasDerivAt (fun r : ℝ => bump1 R (r - cen L lam Y0 t))
      (bump2 R (y - cen L lam Y0 t) * 1) y := (hasDerivAt_bump1 R _).comp y hz
  exact ((hE.const_mul (A t)).mul (hb1.sub (hb.const_mul lam))).congr_deriv
    (by simp only [Pi.sub_apply]; ring)

lemma Sb_hasDerivAt_t (A A' : ℝ → ℝ) (lam R Y0 y : ℝ) {t : ℝ} (ht : 0 < t)
    (hA : HasDerivAt A (A' t) t) :
    HasDerivAt (fun τ => Sb L A lam R Y0 y τ) (Sbt L A A' lam R Y0 y t) t := by
  unfold Sb Sbt
  have hc := hasDerivAt_cen L lam Y0 ht
  have hz : HasDerivAt (fun τ : ℝ => y - cen L lam Y0 τ) (-(2 * lam * (L.g t)⁻¹ ^ 2)) t :=
    hc.const_sub y
  have hE : HasDerivAt (fun τ : ℝ => Real.exp (-lam * (y - cen L lam Y0 τ)))
      (Real.exp (-lam * (y - cen L lam Y0 t)) * (-lam * -(2 * lam * (L.g t)⁻¹ ^ 2))) t :=
    (hz.const_mul (-lam)).exp
  have hb : HasDerivAt (fun τ : ℝ => bump R (y - cen L lam Y0 τ))
      (bump1 R (y - cen L lam Y0 t) * -(2 * lam * (L.g t)⁻¹ ^ 2)) t :=
    (hasDerivAt_bump R _).comp t hz
  exact ((hA.mul hE).mul hb).congr_deriv (by simp only [Pi.mul_apply]; ring)

/-- **The bump comparison lemma.**  Let `A ≥ 0` be continuous on `[t₀, ∞)`, bounded, differentiable
on `(t₀, ∞)` with continuous derivative `A'`, and let `κ(t)` bound `u` at the points where `u < S`.
If `A' + A (g⁻² (λ² + β₀ λ + μ) + κ - (1 - dγ)) ≤ 0` with `μ = (3/8)(5/R + β₀)²`,
`β₀ ≥ (d-1)/(Y₀ - R)`, `λ ≥ 0`, `0 < R < Y₀`, and `S ≤ u` at `t₀`, then `S ≤ u` for `t > t₀`. -/
theorem bump_le_sol (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (A A' κ : ℝ → ℝ) {lam R Y0 β0 AB : ℝ} (hlam : 0 ≤ lam) (hR : 0 < R) (hRY : R < Y0)
    (hβ0 : ((d : ℝ) - 1) / (Y0 - R) ≤ β0)
    (hAc : ContinuousOn A (Ici t0)) (hA'c : ContinuousOn A' (Ioi t0))
    (hA : ∀ t > t0, HasDerivAt A (A' t) t)
    (hA0 : ∀ t ≥ t0, 0 ≤ A t) (hAB : ∀ t > t0, A t ≤ AB)
    (hκ : ∀ y > 0, ∀ t > t0, sol.uHat y t < Sb L A lam R Y0 y t → sol.uHat y t ≤ κ t)
    (hgrow : ∀ t > t0, A' t + A t * ((L.g t)⁻¹ ^ 2 *
      (lam ^ 2 + β0 * lam + (3 / 8) * (5 / R + β0) ^ 2) + κ t - (1 - (d : ℝ) * L.gamma t)) ≤ 0)
    (hinit : ∀ y ≥ 0, Sb L A lam R Y0 y t0 ≤ sol.uHat y t0) :
    ∀ y ≥ 0, ∀ t > t0, Sb L A lam R Y0 y t ≤ sol.uHat y t := by
  have hcen_c : ContinuousOn (cen L lam Y0) (Ici t0) :=
    (cen_contOn L lam Y0).mono (Ici_subset_Ici.mpr ht0)
  have hgc : ContinuousOn (fun t => (L.g t)⁻¹ ^ 2) (Ioi t0) :=
    (BernoulliComp.diff_contOn L).mono (fun t ht => le_of_lt (lt_of_le_of_lt ht0 ht))
  -- joint continuity of the pieces
  have hz2 : ∀ {T : Set ℝ}, ContinuousOn (cen L lam Y0) T →
      ContinuousOn (fun p : ℝ × ℝ => p.1 - cen L lam Y0 p.2) (Ici 0 ×ˢ T) :=
    fun h => continuousOn_fst.sub (contOn_snd h)
  have hE2 : ∀ {T : Set ℝ}, ContinuousOn (cen L lam Y0) T →
      ContinuousOn (fun p : ℝ × ℝ => Real.exp (-lam * (p.1 - cen L lam Y0 p.2))) (Ici 0 ×ˢ T) :=
    fun h => continuous_exp.comp_continuousOn (continuousOn_const.mul (hz2 h))
  have hcI : ContinuousOn (cen L lam Y0) (Ioi t0) := hcen_c.mono Ioi_subset_Ici_self
  have hS_c : ContinuousOn (fun p : ℝ × ℝ => Sb L A lam R Y0 p.1 p.2) (Ici 0 ×ˢ Ici t0) :=
    ((contOn_snd hAc).mul (hE2 hcen_c)).mul ((continuous_bump R).comp_continuousOn (hz2 hcen_c))
  have hSt_c : ContinuousOn (fun p : ℝ × ℝ => Sbt L A A' lam R Y0 p.1 p.2) (Ici 0 ×ˢ Ioi t0) := by
    unfold Sbt
    have hA2 := contOn_snd (S := Ioi t0) (hAc.mono Ioi_subset_Ici_self)
    have hA'2 := contOn_snd hA'c
    have hg2 := contOn_snd hgc
    have hb := (continuous_bump R).comp_continuousOn (hz2 hcI)
    have hb1 := (continuous_bump1 R).comp_continuousOn (hz2 hcI)
    exact ((hA'2.mul (hE2 hcI)).mul hb).add
      ((hA2.mul ((hE2 hcI).mul (continuousOn_const.mul (continuousOn_const.mul hg2)))).mul hb) |>.add
      ((hA2.mul (hE2 hcI)).mul (hb1.mul (continuousOn_const.mul hg2).neg))
  have hSy_c : ContinuousOn (fun p : ℝ × ℝ => Sby L A lam R Y0 p.1 p.2) (Ici 0 ×ˢ Ioi t0) := by
    unfold Sby
    have hA2 := contOn_snd (S := Ioi t0) (hAc.mono Ioi_subset_Ici_self)
    have hb := (continuous_bump R).comp_continuousOn (hz2 hcI)
    have hb1 := (continuous_bump1 R).comp_continuousOn (hz2 hcI)
    exact (hA2.mul (hE2 hcI)).mul (hb1.sub (continuousOn_const.mul hb))
  have hSyy_c : ContinuousOn (fun p : ℝ × ℝ => Sbyy L A lam R Y0 p.1 p.2) (Ici 0 ×ˢ Ioi t0) := by
    unfold Sbyy
    have hA2 := contOn_snd (S := Ioi t0) (hAc.mono Ioi_subset_Ici_self)
    have hb := (continuous_bump R).comp_continuousOn (hz2 hcI)
    have hb1 := (continuous_bump1 R).comp_continuousOn (hz2 hcI)
    have hb2 := (continuous_bump2 R).comp_continuousOn (hz2 hcI)
    exact (hA2.mul (hE2 hcI)).mul ((hb2.sub (continuousOn_const.mul hb1)).add
      (continuousOn_const.mul hb))
  -- the u-side continuity on Ioi t0
  have hsub : Ici (0:ℝ) ×ˢ Ioi t0 ⊆ Ici 0 ×ˢ Ioi 0 :=
    fun p hp => ⟨hp.1, lt_of_le_of_lt ht0 hp.2⟩
  have hcen_ge : ∀ t ≥ t0, Y0 ≤ cen L lam Y0 t := by
    intro t ht
    have := L.s_nonneg (le_trans ht0 ht)
    unfold cen; nlinarith
  -- support facts
  have hsupp : ∀ y t, t ≥ t0 → 0 < bump R (y - cen L lam Y0 t) → Y0 - R < y := by
    intro y t ht hb
    have h1 := abs_lt_of_bump_pos hR hb
    have h2 := hcen_ge t ht
    have := (abs_lt.mp h1).1
    linarith
  refine compare_general L d hd ht0 (Sb L A lam R Y0) (Sbt L A A' lam R Y0) (Sby L A lam R Y0)
    (Sbyy L A lam R Y0) sol.uHat sol.uHat_t sol.uHat_y sol.uHat_yy
    (trace_shift_of_contOn hS_c) (trace_shift_sol sol ht0)
    (hS_c.mono (prod_mono le_rfl Ioi_subset_Ici_self)) hSt_c hSy_c hSyy_c
    (sol.cont.mono hsub) (sol.cont_t.mono hsub) (sol.cont_y.mono hsub) (sol.cont_yy.mono hsub)
    (fun y _ t ht => Sb_hasDerivAt_t L A A' lam R Y0 y (lt_of_le_of_lt ht0 ht) (hA t ht))
    (fun y _ t _ => (Sb_hasDerivAt_y L A lam R Y0 y t).hasDerivWithinAt)
    (fun y _ t _ => Sby_hasDerivAt_y L A lam R Y0 y t) ?_
    (fun y hy t ht => sol.hasDeriv_t y hy t (lt_of_le_of_lt ht0 ht))
    (fun y hy t ht => sol.hasDeriv_y y hy t (lt_of_le_of_lt ht0 ht))
    (fun y hy t ht => sol.hasDeriv_yy y hy t (lt_of_le_of_lt ht0 ht))
    (fun t ht => sol.neumann t (lt_of_le_of_lt ht0 ht))
    (B := max AB 0 * Real.exp (lam * R)) ?_
    (fun y hy t ht => sol.nonneg y hy t (le_of_lt (lt_of_le_of_lt ht0 ht))) ?_ ?_ hinit
  · -- Neumann for S: the bump vanishes near y = 0
    intro t ht
    have h2 := hcen_ge t ht.le
    have hz : R ≤ |0 - cen L lam Y0 t| := by
      rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
    unfold Sby
    rw [bump_eq_zero hR hz, bump1_eq_zero hR hz]
    ring
  · -- upper bound for S
    intro y _ t ht
    unfold Sb
    set z := y - cen L lam Y0 t
    have hb0 := bump_nonneg R z
    have hb1 := bump_le_one R z
    have hAt := hA0 t ht.le
    rcases hb0.lt_or_eq with hb | hb
    · have hzR := abs_lt_of_bump_pos hR hb
      have hE : Real.exp (-lam * z) ≤ Real.exp (lam * R) := by
        apply Real.exp_le_exp.mpr
        have := (abs_lt.mp hzR).1
        nlinarith
      have h1 : A t ≤ max AB 0 := (hAB t ht).trans (le_max_left _ _)
      calc A t * Real.exp (-lam * z) * bump R z ≤ A t * Real.exp (-lam * z) * 1 :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ ≤ max AB 0 * Real.exp (lam * R) := by
            rw [mul_one]; exact mul_le_mul h1 hE (by positivity) (le_max_right _ _)
    · rw [← hb, mul_zero]; positivity
  · -- the sub-solution inequality
    intro y hy t ht hlt
    have ht0' : 0 < t := lt_of_le_of_lt ht0 ht
    have hu0 := sol.nonneg y hy.le t ht0'.le
    have hSpos : 0 < Sb L A lam R Y0 y t := lt_of_le_of_lt hu0 hlt
    set z := y - cen L lam Y0 t with hzdef
    set E := Real.exp (-lam * (y - cen L lam Y0 t)) with hEdef
    have hEpos : 0 < E := Real.exp_pos _
    have hAt := hA0 t ht.le
    have hb0 := bump_nonneg R z
    have hbpos : 0 < bump R z := by
      rcases hb0.lt_or_eq with h | h
      · exact h
      · exfalso; unfold Sb at hSpos; rw [← hzdef, ← h, mul_zero] at hSpos; exact lt_irrefl _ hSpos
    have hyY := hsupp y t ht.le hbpos
    set β := ((d : ℝ) - 1) / y with hβdef
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hβnn : 0 ≤ β := div_nonneg hd1 hy.le
    have hββ0 : β ≤ β0 := by
      refine le_trans ?_ hβ0
      exact div_le_div_of_nonneg_left hd1 (by linarith) hyY.le
    have hβabs : |β| ≤ β0 := by rw [abs_of_nonneg hβnn]; exact hββ0
    have hineq := bump_ineq (z := z) hR hβabs
    have huκ := hκ y hy t ht hlt
    have hg := hgrow t ht
    set a := (L.g t)⁻¹ ^ 2 with hadef
    have ha : 0 ≤ a := by positivity
    set μ := (3 / 8) * (5 / R + β0) ^ 2 with hμ
    set r := 1 - (d : ℝ) * L.gamma t with hr
    set b := bump R z
    set b1 := bump1 R z
    set b2 := bump2 R z
    have h1 : -(a * A t * μ * b) ≤ a * A t * (b2 + β * b1) := by
      have := mul_le_mul_of_nonneg_left hineq (mul_nonneg ha hAt)
      linarith
    have h2 : a * A t * β * lam * b ≤ a * A t * β0 * lam * b := by
      have : a * A t * β * (lam * b) ≤ a * A t * β0 * (lam * b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hββ0 (mul_nonneg ha hAt))
          (mul_nonneg hlam hb0)
      linarith
    have h3 : sol.uHat y t * A t * b ≤ κ t * A t * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huκ hAt) hb0
    have h4 : (A' t + A t * (a * (lam ^ 2 + β0 * lam + μ) + κ t - r)) * b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hg hb0
    have hbr : 0 ≤ a * A t * (b2 + β * b1) - a * A t * lam ^ 2 * b - a * A t * β * lam * b +
        (r - sol.uHat y t) * A t * b - A' t * b := by nlinarith
    have hfin := mul_nonneg hEpos.le hbr
    unfold Sb Sbt Sby Sbyy
    rw [← hzdef, ← hEdef]
    nlinarith
  · -- u is a solution
    intro y hy t ht _
    rw [sol.pde y hy t (lt_of_le_of_lt ht0 ht)]

end GrowingHost.Spread

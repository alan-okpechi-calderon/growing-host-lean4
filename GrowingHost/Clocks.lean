/-
  GrowingHost/Clocks.lean

  Host growth laws g(t), strain rate γ(t) = ġ(t)/g(t), d-dimensional net growth
  G_d(t) = t - d ln g(t), diffusive clock s(t) = ∫₀ᵗ g(τ)⁻² dτ, and exact closed-form
  identities for exponential, linear, logistic, and Gompertz growth laws, including
  the exact clock-shift constant C_g = 80/3 for g(t) = 3 / (1 + 2 e^{-0.225 t}).

  Source: rev3, Section "Model formulation" (clocks and growth laws) and the radial logarithmic-delay theorem.
-/
import Mathlib

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-- Helper: e^{-c t} → 0 as t → ∞ for any c > 0. -/
lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -c * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => c * t) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    have hneg : Tendsto (fun t : ℝ => -(c * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    simpa [neg_mul] using hneg
  exact Real.tendsto_exp_atBot.comp h1

/-- A C¹ non-decreasing isotropic host growth law g : [0, ∞) → [1, ∞) with g(0) = 1. -/
structure GrowthLaw where
  g : ℝ → ℝ
  g' : ℝ → ℝ
  g_zero : g 0 = 1
  g_pos : ∀ t ≥ 0, 0 < g t
  hasDeriv : ∀ t ≥ 0, HasDerivAt g (g' t) t
  g'_nonneg : ∀ t ≥ 0, 0 ≤ g' t
  g'_cont : ContinuousOn g' (Ici 0)

namespace GrowthLaw

/-- Strain rate γ(t) := ġ(t) / g(t). -/
def gamma (L : GrowthLaw) (t : ℝ) : ℝ := L.g' t / L.g t

/-- d-dimensional net growth clock G_d(t) := t - d ln g(t). -/
def Gd (L : GrowthLaw) (d : ℕ) (t : ℝ) : ℝ := t - (d : ℝ) * Real.log (L.g t)

/-- 1D net growth clock G(t) := t - ln g(t). -/
def G (L : GrowthLaw) (t : ℝ) : ℝ := L.Gd 1 t

/-- Diffusive clock s(t) := ∫₀ᵗ g(τ)⁻² dτ. -/
def s (L : GrowthLaw) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, (L.g τ)⁻¹ ^ 2

lemma gamma_nonneg (L : GrowthLaw) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ L.gamma t :=
  div_nonneg (L.g'_nonneg t ht) (L.g_pos t ht).le

lemma g_continuousOn (L : GrowthLaw) : ContinuousOn L.g (Ici 0) :=
  fun t ht => (L.hasDeriv t ht).continuousAt.continuousWithinAt

lemma g_monotoneOn (L : GrowthLaw) : MonotoneOn L.g (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) L.g_continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    exact (L.hasDeriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have h0 : 0 ≤ t := le_of_lt ht
    rw [(L.hasDeriv t h0).deriv]
    exact L.g'_nonneg t h0

lemma one_le_g (L : GrowthLaw) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ L.g t := by
  rw [← L.g_zero]
  exact L.g_monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht

lemma Gd_zero (L : GrowthLaw) (d : ℕ) : L.Gd d 0 = 0 := by
  simp [Gd, L.g_zero]

lemma G_eq (L : GrowthLaw) (t : ℝ) : L.G t = t - Real.log (L.g t) := by
  simp [G, Gd]

lemma hasDerivAt_Gd (L : GrowthLaw) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (L.Gd d) (1 - (d : ℝ) * L.gamma t) t := by
  unfold Gd gamma
  have hlog : HasDerivAt (fun τ => Real.log (L.g τ)) (L.g' t / L.g t) t :=
    (L.hasDeriv t ht).log (L.g_pos t ht).ne'
  have hmul : HasDerivAt (fun τ => (d : ℝ) * Real.log (L.g τ)) ((d : ℝ) * (L.g' t / L.g t)) t :=
    hlog.const_mul (d : ℝ)
  exact (hasDerivAt_id t).sub hmul

lemma s_zero (L : GrowthLaw) : L.s 0 = 0 := by
  simp [s]

lemma s_nonneg (L : GrowthLaw) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ L.s t := by
  unfold s
  apply intervalIntegral.integral_nonneg ht
  intro τ _
  positivity

lemma hasDerivAt_s (L : GrowthLaw) {t : ℝ} (ht : 0 < t) :
    HasDerivAt L.s ((L.g t)⁻¹ ^ 2) t := by
  unfold s
  have hcont : ContinuousOn (fun τ => (L.g τ)⁻¹ ^ 2) (Ici 0) := by
    refine ContinuousOn.pow ?_ 2
    exact L.g_continuousOn.inv₀ (fun τ hτ => (L.g_pos τ hτ).ne')
  have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have hint : IntervalIntegrable (fun τ => (L.g τ)⁻¹ ^ 2) volume 0 t :=
    (hcont.mono (fun x hx => hx.1)).intervalIntegrable_of_Icc ht.le
  have hsm : StronglyMeasurableAtFilter (fun τ => (L.g τ)⁻¹ ^ 2) (𝓝 t) volume := by
    have h : StronglyMeasurableAtFilter (fun τ => (L.g τ)⁻¹ ^ 2) (𝓝[Ici 0] t) volume :=
      hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t
    rwa [nhdsWithin_eq_nhds.mpr hmem] at h
  exact intervalIntegral.integral_hasDerivAt_right hint hsm (hcont.continuousAt hmem)

end GrowthLaw

/-! ### 1. Exponential growth g(t) = exp(γ t) -/

/-- Exponential growth law g(t) = exp(γ t) for γ ≥ 0. -/
def expGrowth (γ : ℝ) (hγ : 0 ≤ γ) : GrowthLaw where
  g t := Real.exp (γ * t)
  g' t := γ * Real.exp (γ * t)
  g_zero := by simp
  g_pos t _ := Real.exp_pos _
  hasDeriv t _ := by
    have h := (hasDerivAt_id t).const_mul γ
    simpa [mul_comm] using h.exp
  g'_nonneg t _ := mul_nonneg hγ (Real.exp_pos _).le
  g'_cont := (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn

lemma expGrowth_gamma {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    (expGrowth γ hγ).gamma t = γ := by
  simp [GrowthLaw.gamma, expGrowth, (Real.exp_pos _).ne']

lemma expGrowth_Gd {γ : ℝ} (hγ : 0 ≤ γ) (d : ℕ) (t : ℝ) :
    (expGrowth γ hγ).Gd d t = (1 - (d : ℝ) * γ) * t := by
  simp [GrowthLaw.Gd, expGrowth, Real.log_exp]
  ring

lemma expGrowth_G {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    (expGrowth γ hγ).G t = (1 - γ) * t := by
  simpa [GrowthLaw.G] using expGrowth_Gd hγ 1 t

lemma expGrowth_s {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    (expGrowth γ hγ.le).s t = (1 - Real.exp (-2 * γ * t)) / (2 * γ) := by
  unfold GrowthLaw.s expGrowth
  have hfn : ∀ τ : ℝ, (Real.exp (γ * τ))⁻¹ ^ 2 = Real.exp (-2 * γ * τ) := by
    intro τ
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; ring
  simp_rw [hfn]
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => -Real.exp (-2 * γ * x) / (2 * γ)) (Real.exp (-2 * γ * τ)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x => -2 * γ * x) (-2 * γ) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-2 * γ)
    have h2 : HasDerivAt (fun x => -Real.exp (-2 * γ * x) / (2 * γ))
        (-(Real.exp (-2 * γ * τ) * (-2 * γ)) / (2 * γ)) τ := (h1.exp.neg).div_const (2 * γ)
    have h2γ : (2 : ℝ) * γ ≠ 0 := by positivity
    refine h2.congr_deriv ?_
    field_simp [h2γ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  ring

lemma expGrowth_s_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (expGrowth γ hγ.le).s atTop (𝓝 (1 / (2 * γ))) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * γ * t)) atTop (𝓝 0) := by
    have h := tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * γ)
    simpa [neg_mul] using h
  have h2 : Tendsto (fun t : ℝ => (1 - Real.exp (-2 * γ * t)) / (2 * γ)) atTop
      (𝓝 ((1 - 0) / (2 * γ))) :=
    (tendsto_const_nhds.sub hexp).div_const (2 * γ)
  rw [sub_zero] at h2
  refine h2.congr (fun t => (expGrowth_s hγ t).symm)

/-! ### 2. Linear growth g(t) = 1 + α t -/

/-- Linear growth law g(t) = 1 + α t for α ≥ 0. -/
def linGrowth (α : ℝ) (hα : 0 ≤ α) : GrowthLaw where
  g t := 1 + α * t
  g' _ := α
  g_zero := by simp
  g_pos t ht := by nlinarith
  hasDeriv t _ := by
    have h : HasDerivAt (fun x => α * x) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    exact h.const_add 1
  g'_nonneg _ _ := hα
  g'_cont := continuousOn_const

lemma linGrowth_gamma {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    (linGrowth α hα).gamma t = α / (1 + α * t) := rfl

lemma linGrowth_Gd {α : ℝ} (hα : 0 ≤ α) (d : ℕ) (t : ℝ) :
    (linGrowth α hα).Gd d t = t - (d : ℝ) * Real.log (1 + α * t) := rfl

lemma linGrowth_s {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    (linGrowth α hα).s t = t / (1 + α * t) := by
  unfold GrowthLaw.s linGrowth
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => x / (1 + α * x)) ((1 + α * τ)⁻¹ ^ 2) τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hpos : 0 < 1 + α * τ := by nlinarith [hτ.1]
    have hd1 : HasDerivAt (fun x => x) 1 τ := hasDerivAt_id τ
    have hd2 : HasDerivAt (fun x => 1 + α * x) α τ :=
      (by simpa using (hasDerivAt_id τ).const_mul α : HasDerivAt (fun x => α * x) α τ).const_add 1
    refine (hd1.div hd2 hpos.ne').congr_deriv ?_
    rw [inv_pow]
    ring
  have hcont : ContinuousOn (fun τ => (1 + α * τ)⁻¹ ^ 2) (uIcc 0 t) := by
    refine ContinuousOn.pow ?_ 2
    refine ContinuousOn.inv₀ (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    linarith [mul_nonneg hα hτ.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp

lemma linGrowth_s_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (linGrowth α hα.le).s atTop (𝓝 (1 / α)) := by
  have hlim : Tendsto (fun t : ℝ => t / (1 + α * t)) atTop (𝓝 (1 / α)) := by
    have h1 : Tendsto (fun t : ℝ => (1 / t + α)⁻¹) atTop (𝓝 ((0 + α)⁻¹)) := by
      refine Tendsto.inv₀ ?_ (by positivity)
      exact (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add, inv_eq_one_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < 1 + α * t := by nlinarith
    field_simp [ht.ne', hpos.ne']
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (linGrowth_s hα.le ht).symm

/-! ### 3. Logistic growth g(t) = g∞ / (1 + (g∞ - 1) e^{-r t}) and exact C_g = 80/3 -/

/-- Logistic saturating growth law g(t) = g∞ / (1 + (g∞ - 1) e^{-r t}) with g∞ ≥ 1, r ≥ 0. -/
def logisticGrowth (gInf r : ℝ) (hg : 1 ≤ gInf) (hr : 0 ≤ r) : GrowthLaw where
  g t := gInf / (1 + (gInf - 1) * Real.exp (-r * t))
  g' t := gInf * (gInf - 1) * r * Real.exp (-r * t) /
      (1 + (gInf - 1) * Real.exp (-r * t)) ^ 2
  g_zero := by
    have hg0 : gInf ≠ 0 := by linarith
    simp [hg0]
  g_pos t _ := by
    have hd : 0 < 1 + (gInf - 1) * Real.exp (-r * t) := by
      have : 0 ≤ (gInf - 1) * Real.exp (-r * t) := mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    exact div_pos (by linarith) hd
  hasDeriv t _ := by
    have hd : 0 < 1 + (gInf - 1) * Real.exp (-r * t) := by
      have : 0 ≤ (gInf - 1) * Real.exp (-r * t) := mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    have hexp : HasDerivAt (fun x => Real.exp (-r * x)) (Real.exp (-r * t) * (-r)) t := by
      have h1 : HasDerivAt (fun x => -r * x) (-r) t := by
        simpa using (hasDerivAt_id t).const_mul (-r)
      exact h1.exp
    have hden : HasDerivAt (fun x => 1 + (gInf - 1) * Real.exp (-r * x))
        ((gInf - 1) * (Real.exp (-r * t) * (-r))) t :=
      (hexp.const_mul (gInf - 1)).const_add 1
    refine ((hasDerivAt_const t gInf).div hden hd.ne').congr_deriv ?_
    ring
  g'_nonneg t _ := by
    have h1 : 0 ≤ gInf - 1 := by linarith
    have h2 : 0 ≤ gInf := by linarith
    positivity
  g'_cont := by
    have hd : ∀ t ∈ Ici (0 : ℝ), (1 + (gInf - 1) * Real.exp (-r * t)) ^ 2 ≠ 0 := by
      intro t _
      have : 0 < 1 + (gInf - 1) * Real.exp (-r * t) := by
        have := mul_nonneg (show 0 ≤ gInf - 1 by linarith) (Real.exp_pos (-r * t)).le
        linarith
      positivity
    refine ContinuousOn.div ?_ ?_ hd
    · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · exact ((continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).pow 2).continuousOn

lemma logisticGrowth_tendsto {gInf r : ℝ} (hg : 1 ≤ gInf) (hr : 0 < r) :
    Tendsto (logisticGrowth gInf r hg hr.le).g atTop (𝓝 gInf) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hr
  have h2 : Tendsto (fun t : ℝ => 1 + (gInf - 1) * Real.exp (-r * t)) atTop (𝓝 (1 + (gInf - 1) * 0)) :=
    tendsto_const_nhds.add (h1.const_mul (gInf - 1))
  rw [mul_zero, add_zero] at h2
  have h3 : Tendsto (fun t => gInf / (1 + (gInf - 1) * Real.exp (-r * t))) atTop (𝓝 (gInf / 1)) :=
    (tendsto_const_nhds (x := gInf)).div h2 one_ne_zero
  simpa [logisticGrowth] using h3

/-- Exact integrand identity for the logistic clock-shift constant C_g:
    g∞² / g(t)² - 1 = 2(g∞ - 1) e^{-rt} + (g∞ - 1)² e^{-2rt}. -/
lemma logisticGrowth_Cg_integrand {gInf r : ℝ} (hg : 1 ≤ gInf) (hr : 0 ≤ r) (t : ℝ) :
    gInf ^ 2 / ((logisticGrowth gInf r hg hr).g t) ^ 2 - 1 =
      2 * (gInf - 1) * Real.exp (-r * t) + (gInf - 1) ^ 2 * Real.exp (-2 * r * t) := by
  have hg0 : gInf ≠ 0 := by linarith
  have hden : (1 + (gInf - 1) * Real.exp (-r * t)) ≠ 0 := by
    have := mul_nonneg (show 0 ≤ gInf - 1 by linarith) (Real.exp_pos (-r * t)).le
    linarith
  have hexp2 : Real.exp (-2 * r * t) = (Real.exp (-r * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [logisticGrowth]
  rw [hexp2]
  field_simp [hg0, hden]
  ring

/-- Finite-horizon integral ∫₀ᵀ (g∞² / g(t)² - 1) dt for logistic growth. -/
lemma logisticGrowth_Cg_finite {gInf r : ℝ} (hg : 1 ≤ gInf) (hr : 0 < r) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, (gInf ^ 2 / ((logisticGrowth gInf r hg hr.le).g t) ^ 2 - 1)) =
      2 * (gInf - 1) * (1 - Real.exp (-r * T)) / r +
      (gInf - 1) ^ 2 * (1 - Real.exp (-2 * r * T)) / (2 * r) := by
  simp_rw [logisticGrowth_Cg_integrand hg hr.le]
  let F : ℝ → ℝ := fun x =>
    -2 * (gInf - 1) * Real.exp (-r * x) / r - (gInf - 1) ^ 2 * Real.exp (-2 * r * x) / (2 * r)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt F (2 * (gInf - 1) * Real.exp (-r * t) + (gInf - 1) ^ 2 * Real.exp (-2 * r * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => Real.exp (-r * x)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    have h2 : HasDerivAt (fun x => Real.exp (-2 * r * x)) (Real.exp (-2 * r * t) * (-2 * r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 * r)).exp
    have hF1 : HasDerivAt (fun x => -2 * (gInf - 1) * Real.exp (-r * x) / r)
        (-2 * (gInf - 1) * (Real.exp (-r * t) * (-r)) / r) t :=
      (h1.const_mul (-2 * (gInf - 1))).div_const r
    have hF2 : HasDerivAt (fun x => (gInf - 1) ^ 2 * Real.exp (-2 * r * x) / (2 * r))
        ((gInf - 1) ^ 2 * (Real.exp (-2 * r * t) * (-2 * r)) / (2 * r)) t :=
      (h2.const_mul ((gInf - 1) ^ 2)).div_const (2 * r)
    refine (hF1.sub hF2).congr_deriv ?_
    field_simp [hr.ne']
    ring
  have hcont : Continuous (fun t => 2 * (gInf - 1) * Real.exp (-r * t) +
      (gInf - 1) ^ 2 * Real.exp (-2 * r * t)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  simp only [F, mul_zero, Real.exp_zero]
  field_simp [hr.ne']
  ring

/-- **Exact clock-shift constant C_g for logistic growth** (rev3: C_g := ∫₀^∞ (g∞²/g(σ)² - 1) dσ):
    ∫₀^∞ (g∞² / g(t)² - 1) dt = (g∞ - 1)(g∞ + 3) / (2 r). -/
theorem logisticGrowth_Cg {gInf r : ℝ} (hg : 1 ≤ gInf) (hr : 0 < r) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, (gInf ^ 2 / ((logisticGrowth gInf r hg hr.le).g t) ^ 2 - 1))
      atTop (𝓝 ((gInf - 1) * (gInf + 3) / (2 * r))) := by
  simp_rw [logisticGrowth_Cg_finite hg hr]
  have h1 : Tendsto (fun T : ℝ => Real.exp (-r * T)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hr
  have h2 : Tendsto (fun T : ℝ => Real.exp (-2 * r * T)) atTop (𝓝 0) := by
    have h := tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * r)
    simpa [neg_mul] using h
  have hlim : Tendsto (fun T => 2 * (gInf - 1) * (1 - Real.exp (-r * T)) / r +
      (gInf - 1) ^ 2 * (1 - Real.exp (-2 * r * T)) / (2 * r)) atTop
      (𝓝 (2 * (gInf - 1) * (1 - 0) / r + (gInf - 1) ^ 2 * (1 - 0) / (2 * r))) :=
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (2 * (gInf - 1))).div_const r).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub h2).const_mul ((gInf - 1) ^ 2)).div_const (2 * r))
  have heq : 2 * (gInf - 1) * (1 - 0) / r + (gInf - 1) ^ 2 * (1 - 0) / (2 * r) =
      (gInf - 1) * (gInf + 3) / (2 * r) := by
    field_simp [hr.ne']
    ring
  rw [heq] at hlim
  exact hlim

/-- **Logistic benchmark** (rev3 numerics use this logistic law): for g(t) = 3 / (1 + 2 e^{-0.225 t}) (g∞ = 3, r = 9/40),
    C_g = 80/3 (and 2 C_g = 160/3). -/
theorem logisticGrowth_Cg_benchmark :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      ((3 : ℝ) ^ 2 / ((logisticGrowth 3 (9 / 40 : ℝ) (by norm_num) (by norm_num)).g t) ^ 2 - 1))
      atTop (𝓝 (80 / 3 : ℝ)) := by
  have h := logisticGrowth_Cg (gInf := 3) (r := 9 / 40) (by norm_num) (by norm_num)
  have hval : (3 - 1 : ℝ) * (3 + 3) / (2 * (9 / 40)) = 80 / 3 := by norm_num
  rw [hval] at h
  exact h

/-- **Logistic benchmark satisfies integrable saturation** (rev3 eq:int-sat for the numerics law
    g(t) = 3 / (1 + 2 e^{-0.225 t})): ∫₀^∞ (3 - g(t)) dt < ∞, since 0 ≤ 3 - g(t) ≤ 6 e^{-9t/40}.
    (Discharges the hypothesis that v1.0.0 carried in `goal3_thm_sat_logistic_benchmark`, audit
    finding GH-L9.) -/
theorem logisticGrowth_benchmark_intSat :
    IntegrableOn (fun t => 3 - (logisticGrowth 3 (9 / 40) (by norm_num) (by norm_num)).g t)
      (Ici 0) := by
  show IntegrableOn (fun t : ℝ => 3 - 3 / (1 + (3 - 1) * Real.exp (-(9 / 40) * t))) (Ici 0)
  have hI : IntegrableOn (fun x : ℝ => Real.exp (-(9 / 40) * x)) (Ici 0) :=
    (exp_neg_integrableOn_Ioi (-1) (by norm_num : (0 : ℝ) < 9 / 40)).mono_set
      (Ici_subset_Ioi.mpr (by norm_num))
  have hexp : IntegrableOn (fun t : ℝ => 6 * Real.exp (-(9 / 40) * t)) (Ici 0) :=
    Integrable.const_mul hI 6
  have hmeas : Measurable (fun t : ℝ => 3 - 3 / (1 + (3 - 1) * Real.exp (-(9 / 40) * t))) := by
    fun_prop
  refine Integrable.mono' hexp hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  show ‖3 - 3 / (1 + (3 - 1) * Real.exp (-(9 / 40) * t))‖ ≤ 6 * Real.exp (-(9 / 40) * t)
  have he : 0 < Real.exp (-(9 / 40) * t) := Real.exp_pos _
  have hD : 0 < 1 + (3 - 1) * Real.exp (-(9 / 40) * t) := by linarith
  have h1 : 3 / (1 + (3 - 1) * Real.exp (-(9 / 40) * t)) ≤ 3 :=
    div_le_self (by norm_num) (by linarith)
  have h2 : 3 - 6 * Real.exp (-(9 / 40) * t) ≤ 3 / (1 + (3 - 1) * Real.exp (-(9 / 40) * t)) := by
    rw [le_div_iff₀ hD]
    nlinarith [he]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-! ### 4. Gompertz growth g(t) = g∞^{1 - e^{-r t}} -/

/-- Gompertz saturating growth law g(t) = exp(ln(g∞) (1 - e^{-rt})) for g∞ ≥ 1, r ≥ 0. -/
def gompertzGrowth (gInf r : ℝ) (hg : 1 ≤ gInf) (hr : 0 ≤ r) : GrowthLaw where
  g t := Real.exp (Real.log gInf * (1 - Real.exp (-r * t)))
  g' t := Real.log gInf * r * Real.exp (-r * t) *
      Real.exp (Real.log gInf * (1 - Real.exp (-r * t)))
  g_zero := by simp
  g_pos t _ := Real.exp_pos _
  hasDeriv t _ := by
    have h1 : HasDerivAt (fun x => Real.exp (-r * x)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    have h1' : HasDerivAt (fun x => 1 - Real.exp (-r * x)) (-(Real.exp (-r * t) * (-r))) t :=
      h1.const_sub 1
    have h2 : HasDerivAt (fun x => Real.log gInf * (1 - Real.exp (-r * x)))
        (Real.log gInf * -(Real.exp (-r * t) * (-r))) t :=
      h1'.const_mul (Real.log gInf)
    refine h2.exp.congr_deriv ?_
    ring
  g'_nonneg t _ := by
    have hlog : 0 ≤ Real.log gInf := Real.log_nonneg hg
    positivity
  g'_cont := by
    refine ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul ?_).continuousOn
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

lemma gompertzGrowth_tendsto {gInf r : ℝ} (hg : 1 ≤ gInf) (hr : 0 < r) :
    Tendsto (gompertzGrowth gInf r hg hr.le).g atTop (𝓝 gInf) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hr
  have h2 : Tendsto (fun t => Real.exp (Real.log gInf * (1 - Real.exp (-r * t)))) atTop
      (𝓝 (Real.exp (Real.log gInf * (1 - 0)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (Real.log gInf))
  have hgpos : 0 < gInf := by linarith
  simpa [gompertzGrowth, Real.exp_log hgpos] using h2

/-- **Integrable saturation implies the tail condition** (rev3, theorem on radial logarithmic delay,
    parenthetical remark after the integrability condition): if g(t) → g∞ and
    ∫₀^∞ (g∞ - g(t)) dt < ∞, then (g∞ - g(t)) · t → 0.  Proof: g is non-decreasing, so
    g ≤ g∞ and f := g∞ - g is non-negative and non-increasing; hence
    (t/2) f(t) ≤ ∫_{t/2}^{t} f → 0.  Fully proved (no sorry). -/
theorem int_sat_tail (L : GrowthLaw) {gInf : ℝ} (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0)) :
    Tendsto (fun t => (gInf - L.g t) * t) atTop (𝓝 0) := by
  have hmono := L.g_monotoneOn
  have hle : ∀ t ≥ 0, L.g t ≤ gInf := by
    intro t ht
    refine ge_of_tendsto hg ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hmono ht (ht.trans hs) hs
  set f := fun t => gInf - L.g t with hf
  have hfnn : ∀ t ≥ 0, 0 ≤ f t := fun t ht => by simp only [hf]; linarith [hle t ht]
  have hanti : ∀ a b, 0 ≤ a → a ≤ b → f b ≤ f a := fun a b ha hab => by
    simp only [hf]; linarith [hmono ha (ha.trans hab) hab]
  have hIoi : IntegrableOn f (Ioi 0) := hint.mono_set Ioi_subset_Ici_self
  have hintv : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hint.mono_set (fun x hx => ha.trans hx.1)
  have hA : Tendsto (fun t => ∫ σ in (0 : ℝ)..t, f σ) atTop (𝓝 (∫ σ in Ioi (0 : ℝ), f σ)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id
  have hB : Tendsto (fun t => ∫ σ in (0 : ℝ)..t / 2, f σ) atTop (𝓝 (∫ σ in Ioi (0 : ℝ), f σ)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hIoi (tendsto_id.atTop_div_const (by norm_num))
  have hdiff : Tendsto (fun t => ∫ σ in (t / 2)..t, f σ) atTop (𝓝 0) := by
    have h := hA.sub hB
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact intervalIntegral.integral_interval_sub_left (hintv 0 t le_rfl ht) (hintv 0 (t / 2) le_rfl (by linarith))
  refine squeeze_zero' ?_ ?_ (by simpa using hdiff.const_mul 2)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (hfnn t ht) ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hlow : (t / 2) * f t ≤ ∫ σ in (t / 2)..t, f σ := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (a := t / 2) (b := t)
        (f := fun _ => f t) (g := f) (by linarith) intervalIntegrable_const
        (hintv (t / 2) t (by linarith) (by linarith))
        (fun x hx => hanti x t ((by linarith : 0 ≤ t / 2).trans hx.1) hx.2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith [h]
    linarith [hlow]

end GrowingHost

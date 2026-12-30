/-
  GrowingHost/SatLiouApprox.lean

  Liouville lemma, part B3: the half-line Dirichlet kernel is an approximate identity:
  for continuous ω with |ω(τ,x)| ≤ C(1+x) (x ≥ 0) and y > 0,
      ∫₀^∞ K(δ,y,x) ω(s-δ,x) dx → ω(s,y)   as δ → 0⁺.
  (Substitute x = y + 2√δ u and use dominated convergence with 2|C|(1+y+2|u|)e^{-u²}.)

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatLiouKernel

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

lemma integral_affine (h : ℝ → ℝ) (y a : ℝ) (ha : 0 < a) :
    ∫ x, h x = a * ∫ u, h (y + a * u) := by
  have h1 := Measure.integral_comp_mul_left (fun v => h (y + v)) a
  have h2 := integral_add_left_eq_self (μ := volume) h y
  rw [h1, h2, smul_eq_mul, abs_inv, abs_of_pos ha, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

lemma two_sqrt_mul_gk {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    2 * Real.sqrt δ * gk δ (2 * Real.sqrt δ * v) = Real.exp (-(v ^ 2)) / Real.sqrt π := by
  unfold gk
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have h4 : Real.sqrt (4 * π * δ) = 2 * Real.sqrt π * Real.sqrt δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  rw [h4]
  have e : -(2 * Real.sqrt δ * v) ^ 2 / (4 * δ) = -(v ^ 2) := by
    rw [mul_pow, mul_pow, hsq]; field_simp; ring
  rw [e]
  field_simp

lemma two_sqrt_mul_gk' {δ : ℝ} (hδ : 0 < δ) (y u : ℝ) :
    2 * Real.sqrt δ * gk δ (y + 2 * Real.sqrt δ * u + y) =
      Real.exp (-((y / Real.sqrt δ + u) ^ 2)) / Real.sqrt π := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have e : y + 2 * Real.sqrt δ * u + y = 2 * Real.sqrt δ * (y / Real.sqrt δ + u) := by
    field_simp; ring
  rw [e, two_sqrt_mul_gk hδ]

/-- The substituted integrand. -/
def Hδ (ω : ℝ → ℝ → ℝ) (s y δ u : ℝ) : ℝ :=
  2 * Real.sqrt δ * (Ioi 0).indicator (fun x => K δ y x * ω (s - δ) x) (y + 2 * Real.sqrt δ * u)

lemma Hδ_eq (ω : ℝ → ℝ → ℝ) {s y δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    Hδ ω s y δ u = if 0 < y + 2 * Real.sqrt δ * u then
      (Real.exp (-(u ^ 2)) - Real.exp (-((y / Real.sqrt δ + u) ^ 2))) / Real.sqrt π *
        ω (s - δ) (y + 2 * Real.sqrt δ * u) else 0 := by
  unfold Hδ
  split_ifs with h
  · rw [indicator_of_mem (show y + 2 * Real.sqrt δ * u ∈ Ioi 0 from h)]
    unfold K
    have e1 : y + 2 * Real.sqrt δ * u - y = 2 * Real.sqrt δ * u := by ring
    rw [e1]
    have := two_sqrt_mul_gk hδ u
    have := two_sqrt_mul_gk' hδ y u
    rw [sub_div]
    linear_combination (ω (s - δ) (y + 2 * Real.sqrt δ * u)) * (two_sqrt_mul_gk hδ u) -
      (ω (s - δ) (y + 2 * Real.sqrt δ * u)) * (two_sqrt_mul_gk' hδ y u)
  · rw [indicator_of_notMem (show y + 2 * Real.sqrt δ * u ∉ Ioi 0 from h), mul_zero]

/-- **Approximate identity.** -/
theorem approx_identity {ω : ℝ → ℝ → ℝ} (hcont : Continuous (fun p : ℝ × ℝ => ω p.1 p.2))
    {C : ℝ} (hgrow : ∀ τ, ∀ x ≥ 0, |ω τ x| ≤ C * (1 + x)) {s y : ℝ} (hy : 0 < y) :
    Tendsto (fun δ => ∫ x in Ioi 0, K δ y x * ω (s - δ) x) (𝓝[>] 0) (𝓝 (ω s y)) := by
  -- rewrite as an integral of Hδ
  have hrw : ∀ δ > 0, ∫ x in Ioi 0, K δ y x * ω (s - δ) x = ∫ u, Hδ ω s y δ u := by
    intro δ hδ
    rw [← integral_indicator measurableSet_Ioi,
      integral_affine _ y (2 * Real.sqrt δ) (by positivity), ← integral_const_mul]
    rfl
  have hlim_int : ∫ u, Real.exp (-(u ^ 2)) / Real.sqrt π * ω s y = ω s y := by
    have hg := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at hg
    rw [integral_mul_const, integral_div, hg]
    have : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  rw [← hlim_int]
  refine Tendsto.congr' (f₁ := fun δ => ∫ u, Hδ ω s y δ u) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hrw δ hδ).symm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => 2 * |C| * ((1 + y) * Real.exp (-(u ^ 2)) + 2 * (|u| * Real.exp (-(u ^ 2))))) ?_ ?_ ?_ ?_
  · -- measurability
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0:ℝ) < δ := hδ
    have hK : Continuous (fun x => K δ y x * ω (s - δ) x) := by
      have h1 : Continuous (fun x => K δ y x) :=
        (continuousOn_K y).comp_continuous (f := fun x : ℝ => (δ, x)) (by fun_prop)
          (fun x => ⟨hδ', trivial⟩)
      exact h1.mul (hcont.comp (f := fun x : ℝ => (s - δ, x)) (by fun_prop))
    have hm : Measurable ((Ioi (0:ℝ)).indicator (fun x => K δ y x * ω (s - δ) x)) :=
      hK.measurable.indicator measurableSet_Ioi
    exact (measurable_const.mul (hm.comp (by fun_prop))).aestronglyMeasurable
  · -- domination
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
    refine Eventually.of_forall fun u => ?_
    have hδ0 : 0 < δ := hδ.1
    have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
    have hsd1 : Real.sqrt δ ≤ 1 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hδ.2.le
    rw [Hδ_eq ω hδ0 u, Real.norm_eq_abs]
    have hb0 : 0 ≤ 2 * |C| * ((1 + y) * Real.exp (-(u ^ 2)) + 2 * (|u| * Real.exp (-(u ^ 2)))) := by
      positivity
    split_ifs with h
    · have hx0 : 0 ≤ y + 2 * Real.sqrt δ * u := h.le
      have hω := hgrow (s - δ) _ hx0
      have hω' : |ω (s - δ) (y + 2 * Real.sqrt δ * u)| ≤ |C| * (1 + y + 2 * |u|) := by
        refine hω.trans ?_
        have : 2 * Real.sqrt δ * u ≤ 2 * |u| := by
          have := le_abs_self u
          have := abs_nonneg u
          nlinarith
        calc C * (1 + (y + 2 * Real.sqrt δ * u)) ≤ |C| * (1 + (y + 2 * Real.sqrt δ * u)) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
          _ ≤ |C| * (1 + y + 2 * |u|) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      have hexp : Real.exp (-((y / Real.sqrt δ + u) ^ 2)) ≤ Real.exp (-(u ^ 2)) := by
        apply Real.exp_le_exp.2
        have h2 : 0 < y / Real.sqrt δ + 2 * u := by
          have : 0 < (y + 2 * Real.sqrt δ * u) / Real.sqrt δ := div_pos h hsd
          have e : (y + 2 * Real.sqrt δ * u) / Real.sqrt δ = y / Real.sqrt δ + 2 * u := by
            field_simp
          rwa [e] at this
        have h3 : 0 < y / Real.sqrt δ := div_pos hy hsd
        nlinarith
      have hπ : 1 ≤ Real.sqrt π := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hfac : |(Real.exp (-(u ^ 2)) - Real.exp (-((y / Real.sqrt δ + u) ^ 2))) /
          Real.sqrt π| ≤ 2 * Real.exp (-(u ^ 2)) := by
        rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < Real.sqrt π)]
        rw [div_le_iff₀ (by linarith)]
        have := Real.exp_pos (-((y / Real.sqrt δ + u) ^ 2))
        have := Real.exp_pos (-(u ^ 2))
        rw [abs_le]; constructor <;> nlinarith
      rw [abs_mul]
      calc |(Real.exp (-(u ^ 2)) - Real.exp (-((y / Real.sqrt δ + u) ^ 2))) / Real.sqrt π| *
            |ω (s - δ) (y + 2 * Real.sqrt δ * u)|
          ≤ (2 * Real.exp (-(u ^ 2))) * (|C| * (1 + y + 2 * |u|)) :=
            mul_le_mul hfac hω' (abs_nonneg _) (by positivity)
        _ = 2 * |C| * ((1 + y) * Real.exp (-(u ^ 2)) + 2 * (|u| * Real.exp (-(u ^ 2)))) := by
            ring
    · rw [abs_zero]; exact hb0
  · -- integrability of the bound
    have h1 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) := by
      have := integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
      simpa using this
    have h2 : Integrable (fun u : ℝ => |u| * Real.exp (-(u ^ 2))) := by
      have := (integrable_mul_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)).abs
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact ((h1.const_mul (1 + y)).add (h2.const_mul 2)).const_mul (2 * |C|)
  · -- pointwise limit
    refine Eventually.of_forall fun u => ?_
    have hsq0 : Tendsto (fun δ : ℝ => Real.sqrt δ) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < y + 2 * Real.sqrt δ * u := by
      have : Tendsto (fun δ : ℝ => y + 2 * Real.sqrt δ * u) (𝓝[>] 0) (𝓝 y) := by
        have := ((hsq0.const_mul 2).mul_const u).const_add y
        simpa using this
      exact this.eventually (lt_mem_nhds hy)
    have hinf : Tendsto (fun δ : ℝ => y / Real.sqrt δ + u) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun δ : ℝ => (Real.sqrt δ)⁻¹) (𝓝[>] 0) atTop := by
        have := Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero
        refine this.congr fun δ => ?_
        simp [Function.comp, Real.sqrt_inv]
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      exact (h1.const_mul_atTop hy).congr fun δ => by rw [div_eq_mul_inv]
    have hexp0 : Tendsto (fun δ : ℝ => Real.exp (-((y / Real.sqrt δ + u) ^ 2))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (two_ne_zero)).comp hinf))
    have hω : Tendsto (fun δ : ℝ => ω (s - δ) (y + 2 * Real.sqrt δ * u)) (𝓝[>] 0) (𝓝 (ω s y)) := by
      have hc : Continuous (fun δ : ℝ => (s - δ, y + 2 * Real.sqrt δ * u)) := by fun_prop
      have := ((hcont.comp hc).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [Function.comp, sub_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero] at this
      exact this
    have hmain : Tendsto (fun δ : ℝ => (Real.exp (-(u ^ 2)) -
        Real.exp (-((y / Real.sqrt δ + u) ^ 2))) / Real.sqrt π *
          ω (s - δ) (y + 2 * Real.sqrt δ * u)) (𝓝[>] 0)
        (𝓝 (Real.exp (-(u ^ 2)) / Real.sqrt π * ω s y)) := by
      have := (((tendsto_const_nhds (x := Real.exp (-(u ^ 2)))).sub hexp0).div_const
        (Real.sqrt π)).mul hω
      simpa using this
    refine hmain.congr' ?_
    filter_upwards [hpos, self_mem_nhdsWithin] with δ h1 h2
    rw [Hδ_eq ω h2 u, if_pos h1]

end GrowingHost.SatLiou

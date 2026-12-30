/-
  GrowingHost/SatLiouSlope.lean

  Liouville lemma, part B5: uniform asymptotic slope.  From the representation inequality
  (`GreenData.rep`), letting T → ∞ with a common base time,
    |ω(s,y)/y - ω(s',y')/y'| ≤ 3πC (y^{-1/2} + y'^{-1/2})     (y, y' ≥ 1, all s, s'),
  because ∫₀^∞ |K(T,y,x)/y - K(T+c,y',x)/y'| (1+x) dx → 0 as T → ∞ (substitute x = √T u and use
  dominated convergence; both rescaled kernels tend to u² e^{-u²/4}/√(4π)).  Hence there is α with
    |ω(s,y)/y - α| ≤ 3πC / √y   for all s and y ≥ 1.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatLiouRep

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

/-- The rescaled kernel √T (1 + √T u) K(T+c, y, √T u) / y. -/
def Ek (c y u T : ℝ) : ℝ := Real.sqrt T * (1 + Real.sqrt T * u) * K (T + c) y (Real.sqrt T * u) / y

lemma Ek_eq {c y u T : ℝ} (hy : 0 < y) (hT : 0 < T) (hS : 0 < T + c) :
    Ek c y u T = (Real.sqrt T / Real.sqrt (T + c)) *
      Real.exp (-((T * u ^ 2 + y ^ 2) / (4 * (T + c)))) * (1 / Real.sqrt T + u) *
      (Real.sqrt T * (Real.exp (Real.sqrt T * u * y / (2 * (T + c))) -
        Real.exp (-(Real.sqrt T * u * y / (2 * (T + c))))) / y) / Real.sqrt (4 * π) := by
  unfold Ek K gk
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsS : 0 < Real.sqrt (T + c) := Real.sqrt_pos.2 hS
  have hT2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have h4 : Real.sqrt (4 * π * (T + c)) = Real.sqrt (4 * π) * Real.sqrt (T + c) :=
    Real.sqrt_mul (by positivity) _
  have hπ : 0 < Real.sqrt (4 * π) := Real.sqrt_pos.2 (by positivity)
  have e1 : Real.exp (-(Real.sqrt T * u - y) ^ 2 / (4 * (T + c))) =
      Real.exp (-((T * u ^ 2 + y ^ 2) / (4 * (T + c)))) *
        Real.exp (Real.sqrt T * u * y / (2 * (T + c))) := by
    rw [← Real.exp_add]; congr 1
    field_simp
    linear_combination (-2 * u ^ 2) * hT2
  have e2 : Real.exp (-(Real.sqrt T * u + y) ^ 2 / (4 * (T + c))) =
      Real.exp (-((T * u ^ 2 + y ^ 2) / (4 * (T + c)))) *
        Real.exp (-(Real.sqrt T * u * y / (2 * (T + c)))) := by
    rw [← Real.exp_add]; congr 1
    field_simp
    linear_combination (-2 * u ^ 2) * hT2
  rw [e1, e2, h4]
  field_simp

lemma tendsto_slope_sinh : Tendsto (fun b : ℝ => (Real.exp b - Real.exp (-b)) / b) (𝓝[≠] 0)
    (𝓝 2) := by
  have hd : HasDerivAt (fun b : ℝ => Real.exp b - Real.exp (-b)) 2 0 := by
    have := (Real.hasDerivAt_exp 0).sub ((hasDerivAt_neg' (0:ℝ)).exp)
    exact this.congr_deriv (by norm_num)
  have := hasDerivAt_iff_tendsto_slope.1 hd
  refine this.congr fun b => ?_
  simp [slope_def_field]

lemma Ek_tendsto {c y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    Tendsto (fun T => Ek c y u T) atTop
      (𝓝 (1 * Real.exp (-(u ^ 2 / 4)) * (0 + u) * (u / 2 * 2) / Real.sqrt (4 * π))) := by
  have hTS : Tendsto (fun T : ℝ => T / (T + c)) atTop (𝓝 1) := by
    have h : Tendsto (fun T : ℝ => 1 - c / (T + c)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ c tendsto_id))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (-c)] with T hT
    have : T + c ≠ 0 := by linarith
    field_simp
    ring
  have hSinv : Tendsto (fun T : ℝ => 1 / (T + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_id)
  have hsqinv : Tendsto (fun T : ℝ => 1 / Real.sqrt T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  -- factor 1
  have f1 : Tendsto (fun T : ℝ => Real.sqrt T / Real.sqrt (T + c)) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp hTS
    rw [Real.sqrt_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with T hT hT'
    simp only [Function.comp]
    rw [Real.sqrt_div' _ (by linarith)]
  -- factor 2
  have f2 : Tendsto (fun T : ℝ => Real.exp (-((T * u ^ 2 + y ^ 2) / (4 * (T + c))))) atTop
      (𝓝 (Real.exp (-(u ^ 2 / 4)))) := by
    have h : Tendsto (fun T : ℝ => (u ^ 2 * (T / (T + c)) + y ^ 2 * (1 / (T + c))) / 4) atTop
        (𝓝 ((u ^ 2 * 1 + y ^ 2 * 0) / 4)) :=
      ((hTS.const_mul _).add (hSinv.const_mul _)).div_const 4
    simp only [mul_one, mul_zero, add_zero] at h
    have := (Real.continuous_exp.tendsto _).comp h.neg
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (-c)] with T hT
    simp only [Function.comp]
    congr 1
    have : T + c ≠ 0 := by linarith
    field_simp
  -- factor 3
  have f3 : Tendsto (fun T : ℝ => 1 / Real.sqrt T + u) atTop (𝓝 (0 + u)) :=
    hsqinv.add tendsto_const_nhds
  -- factor 4
  set b : ℝ → ℝ := fun T => Real.sqrt T * u * y / (2 * (T + c)) with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℝ => (1 / Real.sqrt T) * (T / (T + c)) * (u * y / 2)) atTop
        (𝓝 (0 * 1 * (u * y / 2))) := (hsqinv.mul hTS).mul_const _
    rw [zero_mul, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with T hT hT'
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
    simp only [hb]
    have : T + c ≠ 0 := by linarith
    have e : 1 / Real.sqrt T * (T / (T + c)) * (u * y / 2) =
        (Real.sqrt T ^ 2 / Real.sqrt T) * u * y / (2 * (T + c)) := by
      rw [hsq]; field_simp
    rw [e]
    field_simp
  have hbpos : ∀ᶠ T in atTop, 0 < b T := by
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with T hT hT'
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    simp only [hb]
    have : 0 < T + c := by linarith
    positivity
  have hbw : Tendsto b atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hb0, hbpos.mono fun T h => ne_of_gt h⟩
  have hsl := tendsto_slope_sinh.comp hbw
  have hsb : Tendsto (fun T => Real.sqrt T * b T / y) atTop (𝓝 (u / 2)) := by
    have h : Tendsto (fun T : ℝ => (T / (T + c)) * (u / 2)) atTop (𝓝 (1 * (u / 2))) :=
      hTS.mul_const _
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with T hT hT'
    simp only [hb]
    have : T + c ≠ 0 := by linarith
    rw [show Real.sqrt T * (Real.sqrt T * u * y / (2 * (T + c))) / y =
      (Real.sqrt T * Real.sqrt T) * u / (2 * (T + c)) by field_simp, Real.mul_self_sqrt hT.le]
    field_simp
  have f4 : Tendsto (fun T => Real.sqrt T * (Real.exp (b T) - Real.exp (-b T)) / y) atTop
      (𝓝 (u / 2 * 2)) := by
    refine (hsb.mul hsl).congr' ?_
    filter_upwards [hbpos] with T h
    simp only [Function.comp]
    field_simp
  have hall := (((f1.mul f2).mul f3).mul f4).div_const (Real.sqrt (4 * π))
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with T hT hT'
  rw [Ek_eq hy hT (by linarith)]

/-- The common limit. -/
lemma Ek_tendsto' {c y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    Tendsto (fun T => Ek c y u T) atTop (𝓝 (u ^ 2 * Real.exp (-(u ^ 2 / 4)) / Real.sqrt (4 * π))) := by
  have := Ek_tendsto (c := c) hy hu
  convert this using 2; ring

lemma sinh_le {b : ℝ} (hb : 0 ≤ b) : Real.exp b - Real.exp (-b) ≤ 2 * b * Real.exp b := by
  have h := Real.add_one_le_exp (-(2 * b))
  have e : Real.exp (-b) = Real.exp b * Real.exp (-(2 * b)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos b
  nlinarith

lemma sinh_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ Real.exp b - Real.exp (-b) := by
  have : Real.exp (-b) ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)
  linarith

/-- Domination of the rescaled kernel. -/
lemma Ek_bound {c y u T : ℝ} (hy : 0 < y) (hu : 0 < u) (hT1 : 1 ≤ T) (hTc : 2 * |c| ≤ T)
    (hTy : y ^ 2 ≤ T) :
    |Ek c y u T| ≤ 4 * u * (1 + u) * Real.exp (u - u ^ 2 / 6) := by
  have hT : 0 < T := by linarith
  have hc1 : -c ≤ |c| := neg_le_abs c
  have hc2 : c ≤ |c| := le_abs_self c
  have hS : 0 < T + c := by linarith
  have hSl : T / 2 ≤ T + c := by linarith
  have hSu : T + c ≤ 3 * T / 2 := by linarith
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsS : 0 < Real.sqrt (T + c) := Real.sqrt_pos.2 hS
  have hT2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hS2 : Real.sqrt (T + c) ^ 2 = T + c := Real.sq_sqrt hS.le
  have hπ : 2 ≤ Real.sqrt (4 * π) := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  set b := Real.sqrt T * u * y / (2 * (T + c)) with hb
  have hb0 : 0 ≤ b := by positivity
  have hyT : y ≤ Real.sqrt T := by
    rw [show y = Real.sqrt (y ^ 2) by rw [Real.sqrt_sq hy.le]]; exact Real.sqrt_le_sqrt hTy
  have hbu : b ≤ u * y / Real.sqrt T := by
    simp only [hb]
    rw [div_le_div_iff₀ (by positivity) hsT]
    have h1 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
    have h2 := mul_le_mul_of_nonneg_right (show T ≤ 2 * (T + c) by linarith)
      (show 0 ≤ u * y by positivity)
    calc Real.sqrt T * u * y * Real.sqrt T = (Real.sqrt T * Real.sqrt T) * (u * y) := by ring
      _ = T * (u * y) := by rw [h1]
      _ ≤ 2 * (T + c) * (u * y) := h2
      _ = u * y * (2 * (T + c)) := by ring
  have hbu' : b ≤ u := by
    refine hbu.trans ?_
    rw [div_le_iff₀ hsT]; nlinarith
  rw [Ek_eq hy hT hS]
  -- each factor
  have g1 : Real.sqrt T / Real.sqrt (T + c) ≤ 2 := by
    rw [div_le_iff₀ hsS]
    nlinarith
  have g2 : Real.exp (-((T * u ^ 2 + y ^ 2) / (4 * (T + c)))) ≤ Real.exp (-(u ^ 2 / 6)) := by
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith
  have g3 : 0 ≤ 1 / Real.sqrt T + u := by positivity
  have g3' : 1 / Real.sqrt T + u ≤ 1 + u := by
    have : 1 / Real.sqrt T ≤ 1 := by
      rw [div_le_one hsT]
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hT1
    linarith
  have g4 : Real.sqrt T * (Real.exp b - Real.exp (-b)) / y ≤ 2 * u * Real.exp u := by
    rw [div_le_iff₀ hy]
    have h1 := sinh_le hb0
    have h2 : Real.exp b ≤ Real.exp u := Real.exp_le_exp.2 hbu'
    have h3 : Real.sqrt T * b ≤ u * y := by
      have := mul_le_mul_of_nonneg_left hbu hsT.le
      rwa [mul_div_cancel₀ _ hsT.ne'] at this
    have h4 : Real.sqrt T * (Real.exp b - Real.exp (-b)) ≤ Real.sqrt T * (2 * b * Real.exp b) :=
      mul_le_mul_of_nonneg_left h1 hsT.le
    have h5 : Real.sqrt T * (2 * b * Real.exp b) ≤ 2 * (u * y) * Real.exp u := by
      have := Real.exp_pos b
      have : Real.sqrt T * (2 * b * Real.exp b) = 2 * (Real.sqrt T * b) * Real.exp b := by ring
      rw [this]
      exact mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by positivity)
    nlinarith
  have g4n : 0 ≤ Real.sqrt T * (Real.exp b - Real.exp (-b)) / y :=
    div_nonneg (mul_nonneg hsT.le (sinh_nonneg hb0)) hy.le
  have g1n : 0 ≤ Real.sqrt T / Real.sqrt (T + c) := by positivity
  have hprod : 0 ≤ (Real.sqrt T / Real.sqrt (T + c)) *
      Real.exp (-((T * u ^ 2 + y ^ 2) / (4 * (T + c)))) * (1 / Real.sqrt T + u) *
      (Real.sqrt T * (Real.exp b - Real.exp (-b)) / y) := by positivity
  rw [abs_of_nonneg (div_nonneg hprod (by positivity))]
  rw [div_le_iff₀ (by linarith)]
  have hexp : Real.exp (u - u ^ 2 / 6) = Real.exp (-(u ^ 2 / 6)) * Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc (Real.sqrt T / Real.sqrt (T + c)) * Real.exp (-((T * u ^ 2 + y ^ 2) / (4 * (T + c)))) *
        (1 / Real.sqrt T + u) * (Real.sqrt T * (Real.exp b - Real.exp (-b)) / y)
      ≤ 2 * Real.exp (-(u ^ 2 / 6)) * (1 + u) * (2 * u * Real.exp u) := by
        gcongr
    _ = 4 * u * (1 + u) * (Real.exp (-(u ^ 2 / 6)) * Real.exp u) * 1 := by ring
    _ ≤ 4 * u * (1 + u) * (Real.exp (-(u ^ 2 / 6)) * Real.exp u) * Real.sqrt (4 * π) := by
        have : 0 ≤ 4 * u * (1 + u) * (Real.exp (-(u ^ 2 / 6)) * Real.exp u) := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this

lemma integrableOn_dom : IntegrableOn (fun u : ℝ => 8 * u * (1 + u) * Real.exp (u - u ^ 2 / 6))
    (Ioi 0) := by
  have h1 : Integrable (fun x : ℝ => x * Real.exp (-(1 / 12) * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable (fun x : ℝ => x ^ (2:ℝ) * Real.exp (-(1 / 12) * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by norm_num)
  have hb : IntegrableOn (fun x : ℝ => 8 * Real.exp 3 *
      (x * Real.exp (-(1 / 12) * x ^ 2) + x ^ (2:ℝ) * Real.exp (-(1 / 12) * x ^ 2))) (Ioi 0) :=
    ((h1.add h2).const_mul _).integrableOn
  refine Integrable.mono' hb ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two]
    have he : Real.exp (x - x ^ 2 / 6) ≤ Real.exp 3 * Real.exp (-(1 / 12) * x ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith [sq_nonneg (x - 6)]
    have : 0 ≤ 8 * x * (1 + x) := by positivity
    calc 8 * x * (1 + x) * Real.exp (x - x ^ 2 / 6)
        ≤ 8 * x * (1 + x) * (Real.exp 3 * Real.exp (-(1 / 12) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left he this
      _ = _ := by ring

/-- ∫₀^∞ |K(T,y,x)/y - K(T+c,y',x)/y'| (1+x) dx → 0 as T → ∞. -/
theorem kernel_diff_tendsto {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') (c : ℝ) :
    Tendsto (fun T => ∫ x in Ioi 0, |K T y x / y - K (T + c) y' x / y'| * (1 + x)) atTop
      (𝓝 0) := by
  -- substitution
  have hsub : ∀ T > 0, ∫ x in Ioi 0, |K T y x / y - K (T + c) y' x / y'| * (1 + x) =
      ∫ u in Ioi 0, |Ek 0 y u T - Ek c y' u T| := by
    intro T hT
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    have h := integral_comp_mul_left_Ioi
      (fun x => |K T y x / y - K (T + c) y' x / y'| * (1 + x)) 0 hs
    rw [mul_zero] at h
    have h2 : ∫ x in Ioi 0, |K T y x / y - K (T + c) y' x / y'| * (1 + x) =
        Real.sqrt T * ∫ u in Ioi 0, |K T y (Real.sqrt T * u) / y -
          K (T + c) y' (Real.sqrt T * u) / y'| * (1 + Real.sqrt T * u) := by
      rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [h2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    have hp : 0 ≤ Real.sqrt T * (1 + Real.sqrt T * u) := by positivity
    simp only [Ek, add_zero]
    rw [show Real.sqrt T * (1 + Real.sqrt T * u) * K T y (Real.sqrt T * u) / y -
        Real.sqrt T * (1 + Real.sqrt T * u) * K (T + c) y' (Real.sqrt T * u) / y' =
        (Real.sqrt T * (1 + Real.sqrt T * u)) * (K T y (Real.sqrt T * u) / y -
          K (T + c) y' (Real.sqrt T * u) / y') by ring, abs_mul, abs_of_nonneg hp]
    ring
  suffices h : Tendsto (fun T => ∫ u in Ioi 0, |Ek 0 y u T - Ek c y' u T|) atTop
      (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) by
    rw [integral_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (hsub T hT).symm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => 8 * u * (1 + u) * Real.exp (u - u ^ 2 / 6)) ?_ ?_ integrableOn_dom ?_
  · -- measurability
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hc : ∀ (c' y'' : ℝ), 0 < T + c' → Continuous (fun u => Ek c' y'' u T) := by
      intro c' y'' hTc
      have hK : Continuous (fun x => K (T + c') y'' x) :=
        (continuousOn_K y'').comp_continuous (f := fun x : ℝ => (T + c', x)) (by fun_prop)
          (fun x => ⟨hTc, trivial⟩)
      unfold Ek
      exact ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).mul
        (hK.comp (continuous_const.mul continuous_id))).div_const _
    by_cases hTc : 0 < T + c
    · exact (((hc 0 y (by simpa using hT)).sub (hc c y' hTc)).abs).aestronglyMeasurable
    · -- for such T the kernel at T + c is still a measurable function
      have hK : Measurable (fun x => K (T + c) y' x) := by
        unfold K gk; fun_prop
      have hm : Measurable (fun u => Ek c y' u T) := by
        unfold Ek
        exact ((measurable_const.mul (measurable_const.add (measurable_const.mul measurable_id))).mul
          (hK.comp (measurable_const.mul measurable_id))).div_const _
      exact (((hc 0 y (by simpa using hT)).measurable.sub hm).abs).aestronglyMeasurable
  · -- domination
    filter_upwards [eventually_ge_atTop (max (max 1 (2 * |c|)) (max (y ^ 2) (y' ^ 2)))]
      with T hT
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu
    have hT1 : 1 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
    have hTc : 2 * |c| ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
    have hTy : y ^ 2 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    have hTy' : y' ^ 2 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
    have h0 : 2 * |(0:ℝ)| ≤ T := by simp; linarith
    have b1 := Ek_bound (c := 0) hy hu0 hT1 h0 hTy
    have b2 := Ek_bound (c := c) hy' hu0 hT1 hTc hTy'
    rw [Real.norm_eq_abs, abs_abs]
    calc |Ek 0 y u T - Ek c y' u T| ≤ |Ek 0 y u T| + |Ek c y' u T| := abs_sub _ _
      _ ≤ _ := by linarith
  · -- pointwise limit
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have h := ((Ek_tendsto' (c := 0) hy hu).sub (Ek_tendsto' (c := c) hy' hu)).abs
    simpa using h

end GrowingHost.SatLiou

/-
  GrowingHost/SatConvWave.lean

  Non-vacuity check for `KPPLiouville`: every translate U(s, z) = Φ₂(z - 2s - ξ) of the critical
  travelling wave is a classical entire solution (`EntireKPP`) and satisfies all hypotheses of
  `KPPLiouville` (0 ≤ U ≤ 1, uniform limits 1 behind / 0 ahead of z = 2s, the two-sided
  exponential tail).  So the hypotheses of the Liouville statement are consistent and its
  conclusion has the right form.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatConvLimit

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatConv

open GrowingHost.SatRadial

variable (W : CriticalKPPWave)

lemma Phi2'_continuous : Continuous W.Phi2' :=
  continuous_iff_continuousAt.2 fun z => (W.hasDeriv2 z).continuousAt

lemma Phi2''_continuous : Continuous W.Phi2'' := by
  have h : W.Phi2'' = fun z => -2 * W.Phi2' z - W.Phi2 z * (1 - W.Phi2 z) :=
    funext (Phi2''_eq W)
  rw [h]
  have := Phi2_continuous W
  have := Phi2'_continuous W
  fun_prop

/-- Each translate of the critical wave is a classical entire solution. -/
theorem wave_entireKPP (ξ : ℝ) : EntireKPP (fun s z => W.Phi2 (z - 2 * s - ξ)) := by
  have harg : Continuous (fun p : ℝ × ℝ => p.2 - 2 * p.1 - ξ) := by fun_prop
  refine ⟨fun s z => -2 * W.Phi2' (z - 2 * s - ξ), fun s z => W.Phi2' (z - 2 * s - ξ),
    fun s z => W.Phi2'' (z - 2 * s - ξ), (Phi2_continuous W).comp harg,
    continuous_const.mul ((Phi2'_continuous W).comp harg), (Phi2'_continuous W).comp harg,
    (Phi2''_continuous W).comp harg, ?_, ?_, ?_, ?_⟩
  · intro s z
    have h1 : HasDerivAt (fun τ : ℝ => z - 2 * τ - ξ) (-(2 * 1)) s :=
      (((hasDerivAt_id' s).const_mul 2).const_sub z).sub_const ξ
    refine ((W.hasDeriv1 _).comp s h1).congr_deriv ?_
    ring
  · intro s z
    have h1 : HasDerivAt (fun x : ℝ => x - 2 * s - ξ) 1 z :=
      ((hasDerivAt_id' z).sub_const _).sub_const ξ
    refine ((W.hasDeriv1 _).comp z h1).congr_deriv ?_
    ring
  · intro s z
    have h1 : HasDerivAt (fun x : ℝ => x - 2 * s - ξ) 1 z :=
      ((hasDerivAt_id' z).sub_const _).sub_const ξ
    refine ((W.hasDeriv2 _).comp z h1).congr_deriv ?_
    ring
  · intro s z
    simp only
    rw [Phi2''_eq]; ring

/-- Each translate of the critical wave satisfies all hypotheses of `KPPLiouville`. -/
theorem wave_liouville_hyps (ξ : ℝ) :
    let U := fun s z => W.Phi2 (z - 2 * s - ξ)
    EntireKPP U ∧
    (∀ s z, 0 ≤ U s z ∧ U s z ≤ 1) ∧
    (∀ ε > 0, ∃ K, ∀ s z, z - 2 * s ≤ -K → 1 - ε ≤ U s z) ∧
    (∀ ε > 0, ∃ K, ∀ s z, K ≤ z - 2 * s → U s z ≤ ε) ∧
    (∃ km > 0, ∃ kp y1 : ℝ, ∀ s, ∀ y ≥ y1,
      km * y * Real.exp (-y) ≤ U s (2 * s + y) ∧
        U s (2 * s + y) ≤ kp * (1 + y) * Real.exp (-y)) := by
  intro U
  refine ⟨wave_entireKPP W ξ, fun s z => ⟨(Phi2_pos W _).le, (Phi2_lt_one W _).le⟩, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨K2, hK2⟩ : ∃ K2, ∀ z ≤ K2, 1 - e ≤ W.Phi2 z :=
      eventually_atBot.1 (W.lim_neg.eventually (le_mem_nhds (by linarith)))
    refine ⟨|ξ| + |K2|, fun s z hz => hK2 _ ?_⟩
    linarith [neg_le_abs ξ, neg_abs_le K2]
  · intro e he
    obtain ⟨K1, hK1⟩ : ∃ K1, ∀ z ≥ K1, W.Phi2 z ≤ e :=
      eventually_atTop.1 (W.lim_pos.eventually (ge_mem_nhds he))
    refine ⟨|ξ| + |K1|, fun s z hz => hK1 _ ?_⟩
    linarith [le_abs_self ξ, le_abs_self K1]
  · obtain ⟨km, hkm, kp, hkp, hb⟩ := tail_bounds W
    refine ⟨km * Real.exp ξ / 2, by positivity, kp * Real.exp ξ * (1 + |ξ|), 2 * |ξ|,
      fun s y hy => ?_⟩
    have harg : 2 * s + y - 2 * s - ξ = y - ξ := by ring
    simp only [U, harg]
    have hy0 : 0 ≤ y - ξ := by linarith [le_abs_self ξ, abs_nonneg ξ]
    obtain ⟨h1, h2⟩ := hb (y - ξ) hy0
    have he : Real.exp (-(y - ξ)) = Real.exp ξ * Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    rw [he] at h1 h2
    have hE := Real.exp_pos ξ
    have hE2 := Real.exp_pos (-y)
    constructor
    · refine le_trans ?_ h1
      have : y / 2 ≤ 1 + (y - ξ) := by linarith [le_abs_self ξ, abs_nonneg ξ]
      have hc : 0 ≤ km * (Real.exp ξ * Real.exp (-y)) := by positivity
      calc km * Real.exp ξ / 2 * y * Real.exp (-y) = (y / 2) * (km * (Real.exp ξ * Real.exp (-y))) := by
            ring
        _ ≤ (1 + (y - ξ)) * (km * (Real.exp ξ * Real.exp (-y))) :=
            mul_le_mul_of_nonneg_right this hc
        _ = km * (1 + (y - ξ)) * (Real.exp ξ * Real.exp (-y)) := by ring
    · refine h2.trans ?_
      have hy' : 0 ≤ y := by linarith [abs_nonneg ξ]
      have : 1 + (y - ξ) ≤ (1 + |ξ|) * (1 + y) := by
        nlinarith [neg_abs_le ξ, abs_nonneg ξ]
      have hc : 0 ≤ kp * (Real.exp ξ * Real.exp (-y)) := by positivity
      calc kp * (1 + (y - ξ)) * (Real.exp ξ * Real.exp (-y))
          = (1 + (y - ξ)) * (kp * (Real.exp ξ * Real.exp (-y))) := by ring
        _ ≤ ((1 + |ξ|) * (1 + y)) * (kp * (Real.exp ξ * Real.exp (-y))) :=
            mul_le_mul_of_nonneg_right this hc
        _ = kp * Real.exp ξ * (1 + |ξ|) * (1 + y) * Real.exp (-y) := by ring

end GrowingHost.SatConv

/-
  GrowingHost/SatLiouAlpha.lean

  Liouville lemma, part B6: the uniform asymptotic slope of ω,
    ∃ α, ∀ s, ∀ y ≥ 1, |ω(s,y)/y - α| ≤ 3π C / √y,
  from the representation inequality and `kernel_diff_tendsto` (common base time s - T,
  T → ∞).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatLiouSlope

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

namespace GreenData

variable {ω : ℝ → ℝ → ℝ} (D : GreenData ω)
include D

lemma kernel_pair_le {T c y y' τ : ℝ} (hT : 0 < T) (hTc : 0 < T + c) (hy : 0 < y) (hy' : 0 < y') :
    |(∫ x in Ioi 0, K T y x * ω τ x) / y - (∫ x in Ioi 0, K (T + c) y' x * ω τ x) / y'| ≤
      D.C * ∫ x in Ioi 0, |K T y x / y - K (T + c) y' x / y'| * (1 + x) := by
  have i1 := D.integrableOn_Kω hT hy.le τ
  have i2 := D.integrableOn_Kω hTc hy'.le τ
  have hlin : ContinuousOn (fun x : ℝ => 1 + x) (Ici 0) := by fun_prop
  have hlinb : ∀ x ≥ (0:ℝ), |1 + x| ≤ 1 * (1 + x) := fun x hx => by
    rw [abs_of_nonneg (by linarith)]; ring_nf; rfl
  have j1 := integrableOn_K_mul hT hy.le hlin hlinb
  have j2 := integrableOn_K_mul hTc hy'.le hlin hlinb
  have hKc : ∀ t > 0, ∀ y'' : ℝ, Continuous (fun x => K t y'' x) := fun t ht y'' =>
    (continuousOn_K y'').comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop)
      (fun x => ⟨ht, trivial⟩)
  have hg : IntegrableOn (fun x => |K T y x / y - K (T + c) y' x / y'| * (1 + x)) (Ioi 0) := by
    refine Integrable.mono' ((j1.div_const y).add (j2.div_const y')) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by
        have := hKc T hT y; have := hKc (T + c) hTc y'; fun_prop))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 ≤ x := le_of_lt hx
      have k1 := K_nonneg hT hy.le hx0
      have k2 := K_nonneg hTc hy'.le hx0
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |K T y x / y - K (T + c) y' x / y'| ≤ K T y x / y + K (T + c) y' x / y' := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      calc |K T y x / y - K (T + c) y' x / y'| * (1 + x)
          ≤ (K T y x / y + K (T + c) y' x / y') * (1 + x) :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = K T y x * (1 + x) / y + K (T + c) y' x * (1 + x) / y' := by ring
  rw [← integral_div, ← integral_div, ← integral_sub (i1.div_const y) (i2.div_const y'),
    ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.const_mul D.C) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_eq_abs]
  have e : K T y x * ω τ x / y - K (T + c) y' x * ω τ x / y' =
      (K T y x / y - K (T + c) y' x / y') * ω τ x := by ring
  rw [e, abs_mul]
  have hw := D.grow τ x hx0
  calc |K T y x / y - K (T + c) y' x / y'| * |ω τ x|
      ≤ |K T y x / y - K (T + c) y' x / y'| * (D.C * (1 + x)) :=
        mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = D.C * (|K T y x / y - K (T + c) y' x / y'| * (1 + x)) := by ring

/-- Two-point slope comparison. -/
theorem slope_pair {s s' y y' : ℝ} (hy : 1 ≤ y) (hy' : 1 ≤ y') :
    |ω s y / y - ω s' y' / y'| ≤ 3 * π * D.C * (1 / Real.sqrt y + 1 / Real.sqrt y') := by
  have hy0 : 0 < y := by linarith
  have hy0' : 0 < y' := by linarith
  set c := s' - s with hc
  have hL := (kernel_diff_tendsto hy0 hy0' c).const_mul D.C
  rw [mul_zero] at hL
  have hlim := hL.const_add (3 * π * D.C * (1 / Real.sqrt y + 1 / Real.sqrt y'))
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with T hT
  have hT0 : 0 < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hTc : 0 < T + c := by linarith [le_max_right 0 (-c)]
  have r1 := D.rep (s := s) hy0 hT0
  have r2 := D.rep (s := s') hy0' hTc
  have e : s' - (T + c) = s - T := by simp only [hc]; ring
  rw [e] at r2
  have kp := D.kernel_pair_le (τ := s - T) hT0 hTc hy0 hy0'
  set I1 := ∫ x in Ioi 0, K T y x * ω (s - T) x
  set I2 := ∫ x in Ioi 0, K (T + c) y' x * ω (s - T) x
  have hsy : Real.sqrt y / y = 1 / Real.sqrt y := by
    have := Real.sqrt_pos.2 hy0
    rw [div_eq_div_iff hy0.ne' this.ne', one_mul, Real.mul_self_sqrt hy0.le]
  have hsy' : Real.sqrt y' / y' = 1 / Real.sqrt y' := by
    have := Real.sqrt_pos.2 hy0'
    rw [div_eq_div_iff hy0'.ne' this.ne', one_mul, Real.mul_self_sqrt hy0'.le]
  have a1 : |ω s y / y - I1 / y| ≤ 3 * π * D.C * (1 / Real.sqrt y) := by
    rw [← sub_div, abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
    calc |ω s y - I1| ≤ 3 * π * D.C * Real.sqrt y := r1
      _ = 3 * π * D.C * (Real.sqrt y / y) * y := by field_simp
      _ = _ := by rw [hsy]
  have a2 : |I2 / y' - ω s' y' / y'| ≤ 3 * π * D.C * (1 / Real.sqrt y') := by
    rw [← sub_div, abs_div, abs_of_pos hy0', div_le_iff₀ hy0', abs_sub_comm]
    calc |ω s' y' - I2| ≤ 3 * π * D.C * Real.sqrt y' := r2
      _ = 3 * π * D.C * (Real.sqrt y' / y') * y' := by field_simp
      _ = _ := by rw [hsy']
  calc |ω s y / y - ω s' y' / y'|
      ≤ |ω s y / y - I1 / y| + |I1 / y - I2 / y'| + |I2 / y' - ω s' y' / y'| := by
        have := abs_sub_le (ω s y / y) (I1 / y) (ω s' y' / y')
        have := abs_sub_le (I1 / y) (I2 / y') (ω s' y' / y')
        linarith
    _ ≤ 3 * π * D.C * (1 / Real.sqrt y) +
          D.C * (∫ x in Ioi 0, |K T y x / y - K (T + c) y' x / y'| * (1 + x)) +
          3 * π * D.C * (1 / Real.sqrt y') := by linarith
    _ = 3 * π * D.C * (1 / Real.sqrt y + 1 / Real.sqrt y') +
          D.C * (∫ x in Ioi 0, |K T y x / y - K (T + c) y' x / y'| * (1 + x)) := by ring

/-- **Uniform asymptotic slope.** -/
theorem slope : ∃ α : ℝ, ∀ s, ∀ y ≥ 1, |ω s y / y - α| ≤ 3 * π * D.C * (1 / Real.sqrt y) := by
  set a : ℕ → ℝ := fun n => ω 0 ((n : ℝ) + 1) / ((n : ℝ) + 1) with ha
  have hn1 : ∀ n : ℕ, (1:ℝ) ≤ (n : ℝ) + 1 := fun n => by have := n.cast_nonneg (α := ℝ); linarith
  set bnd : ℕ → ℝ := fun N => 6 * π * D.C * (1 / Real.sqrt ((N : ℝ) + 1)) with hbnd
  have hsqmono : ∀ {N n : ℕ}, N ≤ n → 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by
    intro N n h
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith [hn1 N]))
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right h 1)
  have hC := D.hC
  have hcau : CauchySeq a := by
    refine cauchySeq_of_le_tendsto_0 bnd (fun n m N hn hm => ?_) ?_
    · rw [Real.dist_eq]
      refine (D.slope_pair (s := 0) (s' := 0) (hn1 n) (hn1 m)).trans ?_
      have h1 := hsqmono hn
      have h2 := hsqmono hm
      have hk : 0 ≤ 3 * π * D.C := by positivity
      simp only [hbnd]
      nlinarith
    · have h : Tendsto (fun N : ℕ => 1 / Real.sqrt ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      simpa [hbnd] using h.const_mul (6 * π * D.C)
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨α, fun s y hy => ?_⟩
  have h1 : Tendsto (fun n : ℕ => |ω s y / y - a n|) atTop (𝓝 |ω s y / y - α|) :=
    (tendsto_const_nhds.sub hα).abs
  have h2 : Tendsto (fun n : ℕ => 3 * π * D.C * (1 / Real.sqrt y + 1 / Real.sqrt ((n : ℝ) + 1)))
      atTop (𝓝 (3 * π * D.C * (1 / Real.sqrt y + 0))) := by
    refine (tendsto_const_nhds.add ?_).const_mul _
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => D.slope_pair hy (hn1 n))

end GreenData

end GrowingHost.SatLiou

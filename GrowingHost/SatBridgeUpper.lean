/-
  GrowingHost/SatBridgeUpper.lean

  Gaussian upper bound for the growing-host radial Fisher–KPP solution with compactly supported
  data 0 ≤ û₀ ≤ M₀ 1_{[0, y₀]}:
      û(y, t) ≤ K exp(G_d(t) - (d/2) ln(s(t) + σ₀) - y² / (4 (s(t) + σ₀)))      (t > 0),
  by comparison (`compare_general`) with the exact solution `Ug` of the linear equation from
  SpreadUpper.lean (this is the comparison step inside `Spread.upper_level`, extracted as a
  lemma).  Consequence `sol_gauss_at`: at every time t₀ ≥ 0 and for every g_∞ > 0 there is
  C₀ > 0 with û(r/g_∞, t₀) ≤ C₀ e^{-r²/C₀} for r ≥ 0.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SpreadUpper

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBridge

open GrowingHost.Spread

variable (L : GrowthLaw)

/-- **Comparison with the Gaussian super-solution** (the comparison step of
`Spread.upper_level`, as a lemma). -/
theorem sol_le_Ug (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) {σ0 : ℝ} (hσ0 : 0 < σ0) :
    ∀ y ≥ 0, ∀ t > 0, sol.uHat y t ≤
      Ug L d (init.M0 * Real.exp ((d : ℝ) / 2 * Real.log σ0 + init.y0 ^ 2 / (4 * σ0))) σ0 y t := by
  set K := init.M0 * Real.exp ((d : ℝ) / 2 * Real.log σ0 + init.y0 ^ 2 / (4 * σ0)) with hK
  have hKpos : 0 < K := mul_pos init.hM0 (Real.exp_pos _)
  obtain ⟨M, -, hM⟩ := sol.bdd
  have hsub : Ici (0:ℝ) ×ˢ Ioi (0:ℝ) ⊆ Ici (0:ℝ) ×ˢ Ici (0:ℝ) :=
    fun p hp => ⟨hp.1, mem_Ici.mpr (le_of_lt (mem_Ioi.mp hp.2))⟩
  have hgc := gexp_contOn L d hσ0
  have hUc : ContinuousOn (fun p : ℝ × ℝ => Ug L d K σ0 p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_const.mul (continuous_exp.comp_continuousOn hgc)
  have hσc : ContinuousOn (fun p : ℝ × ℝ => L.s p.2 + σ0) (Ici 0 ×ˢ Ioi 0) :=
    (contOn_snd (S := Ioi 0) ((BernoulliComp.s_contOn L).mono Ioi_subset_Ici_self)).add
      continuousOn_const
  have hσne : ∀ p ∈ Ici (0:ℝ) ×ˢ Ioi 0, L.s p.2 + σ0 ≠ 0 :=
    fun p hp => (sig_pos L hσ0 (le_of_lt hp.2)).ne'
  have hgI := contOn_snd (S := Ioi 0) (BernoulliComp.diff_contOn L |>.mono Ioi_subset_Ici_self)
  have hγI := contOn_snd (S := Ioi 0) (BernoulliComp.gamma_contOn L |>.mono Ioi_subset_Ici_self)
  have hUI := hUc.mono hsub
  refine compare_general L d hd le_rfl sol.uHat sol.uHat_t sol.uHat_y sol.uHat_yy
    (Ug L d K σ0) (Ugt L d K σ0) (Ugy L d K σ0) (Ugyy L d K σ0)
    (trace_shift_sol sol le_rfl) (trace_shift_of_contOn hUc)
    sol.cont sol.cont_t sol.cont_y sol.cont_yy hUI ?_ ?_ ?_
    (fun y hy t ht => sol.hasDeriv_t y hy t ht) (fun y hy t ht => sol.hasDeriv_y y hy t ht)
    (fun y hy t ht => sol.hasDeriv_yy y hy t ht) (fun t ht => sol.neumann t ht)
    (fun y _ t ht => Ug_hasDerivAt_t L d K hσ0 y ht)
    (fun y _ t _ => (Ug_hasDerivAt_y L d K σ0 y t).hasDerivWithinAt)
    (fun y _ t _ => Ugy_hasDerivAt_y L d K σ0 y t) ?_ (B := M)
    (fun y hy t ht => hM y hy t ht.le) (fun y _ t _ => (Ug_pos L (d := d) hKpos σ0 y t).le) ?_ ?_ ?_
  · unfold Ugt
    exact hUI.mul (((continuousOn_const.sub (continuousOn_const.mul hγI)).sub
      (continuousOn_const.mul (hgI.div hσc hσne))).add
      (((continuousOn_fst.pow 2).div_const 4).mul (hgI.div (hσc.pow 2)
        (fun p hp => pow_ne_zero 2 (hσne p hp)))))
  · unfold Ugy
    exact hUI.mul ((continuousOn_fst.div (continuousOn_const.mul hσc)
      (fun p hp => mul_ne_zero two_ne_zero (hσne p hp))).neg)
  · unfold Ugyy
    exact hUI.mul (((continuousOn_fst.div (continuousOn_const.mul hσc)
      (fun p hp => mul_ne_zero two_ne_zero (hσne p hp))).pow 2).sub
      (continuousOn_const.div (continuousOn_const.mul hσc)
        (fun p hp => mul_ne_zero two_ne_zero (hσne p hp))))
  · intro t _; simp [Ugy]
  · intro y hy t ht hlt
    have hu := sol.pde y hy t ht
    have hU0 := Ug_pos L (d := d) hKpos σ0 y t
    have : Ug L d K σ0 y t * sol.uHat y t ≤ sol.uHat y t * sol.uHat y t :=
      mul_le_mul_of_nonneg_right hlt.le (by linarith)
    rw [hu]; nlinarith
  · intro y hy t ht _
    rw [Ug_pde L d K hσ0 hy ht.le]
    have := sq_nonneg (Ug L d K σ0 y t)
    linarith
  · intro y hy
    have hup := init.upper y hy
    have hU0 : Ug L d K σ0 y 0 = init.M0 * Real.exp ((init.y0 ^ 2 - y ^ 2) / (4 * σ0)) := by
      unfold Ug gexp
      rw [L.Gd_zero, L.s_zero, zero_add, hK, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hU0]
    split_ifs at hup with hy0
    · have : 1 ≤ Real.exp ((init.y0 ^ 2 - y ^ 2) / (4 * σ0)) := by
        apply Real.one_le_exp
        apply div_nonneg _ (by positivity)
        nlinarith [init.hyStar, init.hy_le]
      nlinarith [init.hM0]
    · exact hup.trans (mul_pos init.hM0 (Real.exp_pos _)).le

/-- **Gaussian bound at a fixed time, in the rescaled variable r = g_∞ y.**  For every t₀ > 0 and
g_∞ > 0 there is C₀ > 0 with û(r/g_∞, t₀) ≤ C₀ e^{-r²/C₀} for all r ≥ 0. -/
theorem sol_gauss_at (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) {gInf : ℝ} (hgI : 0 < gInf)
    {t0 : ℝ} (ht0 : 0 < t0) :
    ∃ C0 > 0, ∀ r ≥ 0, sol.uHat (r / gInf) t0 ≤ C0 * Real.exp (-(r ^ 2) / C0) := by
  set K := init.M0 * Real.exp ((d : ℝ) / 2 * Real.log 1 + init.y0 ^ 2 / (4 * 1)) with hK
  have hKpos : 0 < K := mul_pos init.hM0 (Real.exp_pos _)
  have hσ : 0 < L.s t0 + 1 := sig_pos L one_pos ht0.le
  set A1 := K * Real.exp (L.Gd d t0 - (d : ℝ) / 2 * Real.log (L.s t0 + 1)) with hA1
  set B1 := gInf ^ 2 * (4 * (L.s t0 + 1)) with hB1
  have hA1pos : 0 < A1 := mul_pos hKpos (Real.exp_pos _)
  have hB1pos : 0 < B1 := by positivity
  refine ⟨max A1 B1, lt_max_of_lt_left hA1pos, fun r hr => ?_⟩
  have hy : 0 ≤ r / gInf := div_nonneg hr hgI.le
  have h1 := sol_le_Ug L d hd sol init one_pos (r / gInf) hy t0 ht0
  have hUg : Ug L d K 1 (r / gInf) t0 = A1 * Real.exp (-(r ^ 2) / B1) := by
    have he : gexp L d 1 (r / gInf) t0 =
        (L.Gd d t0 - (d : ℝ) / 2 * Real.log (L.s t0 + 1)) + (-(r ^ 2) / B1) := by
      unfold gexp
      rw [hB1, div_pow]
      field_simp
      ring
    unfold Ug
    rw [he, Real.exp_add, hA1]
    ring
  have h2 : A1 * Real.exp (-(r ^ 2) / B1) ≤ max A1 B1 * Real.exp (-(r ^ 2) / max A1 B1) := by
    apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) hB1pos (le_max_right _ _)
  calc sol.uHat (r / gInf) t0 ≤ Ug L d K 1 (r / gInf) t0 := h1
    _ = A1 * Real.exp (-(r ^ 2) / B1) := hUg
    _ ≤ _ := h2

end GrowingHost.SatBridge

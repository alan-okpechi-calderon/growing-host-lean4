/-
  GrowingHost/SpreadCompare.lean

  A comparison principle for the growing-host Fisher–KPP operator, started at an arbitrary time
  t₀ ≥ 0, obtained from `radial_max_principle` (MaxPrinciple.lean) by a time shift.  Used by
  `GrowingHost/Spreading.lean` (rev3 Theorem (unbdd-spread)(c)).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.Bernoulli

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.Spread

/-! ### Continuity helpers -/

lemma contOn_snd {f : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun p : ℝ × ℝ => f p.2) (Ici 0 ×ˢ S) :=
  hf.comp continuous_snd.continuousOn (fun _ hp => hp.2)

lemma shift_mapsTo {t0 : ℝ} :
    MapsTo (fun p : ℝ × ℝ => (p.1, t0 + p.2)) (Ici (0:ℝ) ×ˢ Ioi 0) (Ici 0 ×ˢ Ioi t0) :=
  fun p hp => ⟨hp.1, by have h2 : 0 < p.2 := hp.2; show t0 < t0 + p.2; linarith⟩

lemma shift_mapsTo' {t0 : ℝ} :
    MapsTo (fun p : ℝ × ℝ => (p.1, t0 + p.2)) (Ici (0:ℝ) ×ˢ Ici 0) (Ici 0 ×ˢ Ici t0) :=
  fun p hp => ⟨hp.1, by have h2 : 0 ≤ p.2 := hp.2; show t0 ≤ t0 + p.2; linarith⟩

lemma contOn_shift {f : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ioi t0)) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1 (t0 + p.2)) (Ici 0 ×ˢ Ioi 0) :=
  hf.comp (continuousOn_fst.prodMk (continuousOn_const.add continuousOn_snd)) shift_mapsTo

/-- A function continuous on `[0,∞) × [t₀,∞)` has (after the shift by `t₀`) an initial trace. -/
lemma trace_shift_of_contOn {f : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ici t0)) :
    HasInitialTrace (fun y t => f y (t0 + t)) :=
  hasInitialTrace_of_continuousOn
    (hf.comp (continuousOn_fst.prodMk (continuousOn_const.add continuousOn_snd)) shift_mapsTo')

/-- The solution itself, shifted by `t₀ ≥ 0`, has an initial trace. -/
lemma trace_shift_sol {L : GrowthLaw} {d : ℕ} (sol : FKPPSol L d) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    HasInitialTrace (fun y t => sol.uHat y (t0 + t)) := by
  rcases ht0.lt_or_eq with h | h
  · refine hasInitialTrace_of_continuousOn ?_
    refine sol.cont.comp (continuousOn_fst.prodMk (continuousOn_const.add continuousOn_snd)) ?_
    intro p hp
    exact ⟨hp.1, by have h2 : 0 ≤ p.2 := hp.2; show 0 < t0 + p.2; linarith⟩
  · subst h
    simpa using sol.trace

/-! ### The comparison principle -/

/-- **Comparison for the growing-host Fisher–KPP operator from time `t₀`.**  `P` is a
sub-solution relative to `Q` and `Q ≥ 0` a super-solution, in the weak sense needed where
`Q < P`:
  `P_t ≤ g⁻² (P_yy + (d-1)/y P_y) + (1 - dγ) P - Q P`,
  `Q_t ≥ g⁻² (Q_yy + (d-1)/y Q_y) + (1 - dγ) Q - Q²`.
If `P ≤ Q` at `t₀`, then `P ≤ Q` for `t > t₀`. -/
theorem compare_general (L : GrowthLaw) (d : ℕ) (hd : 0 < d) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (P Pt Py Pyy Q Qt Qy Qyy : ℝ → ℝ → ℝ)
    (hPtr : HasInitialTrace (fun y t => P y (t0 + t)))
    (hQtr : HasInitialTrace (fun y t => Q y (t0 + t)))
    (hP : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hPt_c : ContinuousOn (fun p : ℝ × ℝ => Pt p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hPy_c : ContinuousOn (fun p : ℝ × ℝ => Py p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hPyy_c : ContinuousOn (fun p : ℝ × ℝ => Pyy p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hQt_c : ContinuousOn (fun p : ℝ × ℝ => Qt p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hQy_c : ContinuousOn (fun p : ℝ × ℝ => Qy p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hQyy_c : ContinuousOn (fun p : ℝ × ℝ => Qyy p.1 p.2) (Ici 0 ×ˢ Ioi t0))
    (hPt : ∀ y ≥ 0, ∀ t > t0, HasDerivAt (fun τ => P y τ) (Pt y t) t)
    (hPy : ∀ y ≥ 0, ∀ t > t0, HasDerivWithinAt (fun r => P r t) (Py y t) (Ici 0) y)
    (hPyy : ∀ y > 0, ∀ t > t0, HasDerivAt (fun r => Py r t) (Pyy y t) y)
    (hPneu : ∀ t > t0, Py 0 t = 0)
    (hQt : ∀ y ≥ 0, ∀ t > t0, HasDerivAt (fun τ => Q y τ) (Qt y t) t)
    (hQy : ∀ y ≥ 0, ∀ t > t0, HasDerivWithinAt (fun r => Q r t) (Qy y t) (Ici 0) y)
    (hQyy : ∀ y > 0, ∀ t > t0, HasDerivAt (fun r => Qy r t) (Qyy y t) y)
    (hQneu : ∀ t > t0, Qy 0 t = 0)
    {B : ℝ} (hPB : ∀ y ≥ 0, ∀ t > t0, P y t ≤ B)
    (hQ0 : ∀ y ≥ 0, ∀ t > t0, 0 ≤ Q y t)
    (hPsub : ∀ y > 0, ∀ t > t0, Q y t < P y t →
      Pt y t ≤ (L.g t)⁻¹ ^ 2 * (Pyy y t + ((d : ℝ) - 1) / y * Py y t) +
        (1 - (d : ℝ) * L.gamma t) * P y t - Q y t * P y t)
    (hQsup : ∀ y > 0, ∀ t > t0, Q y t < P y t →
      (L.g t)⁻¹ ^ 2 * (Qyy y t + ((d : ℝ) - 1) / y * Qy y t) +
        (1 - (d : ℝ) * L.gamma t) * Q y t - Q y t ^ 2 ≤ Qt y t)
    (hle : ∀ y ≥ 0, P y t0 ≤ Q y t0) :
    ∀ y ≥ 0, ∀ t > t0, P y t ≤ Q y t := by
  have key := radial_max_principle hd (fun t => (L.g (t0 + t))⁻¹ ^ 2) (A := 1) (K := 1) (B := B)
    ?_ (fun y t => P y (t0 + t) - Q y (t0 + t)) (fun y t => Pt y (t0 + t) - Qt y (t0 + t))
    (fun y t => Py y (t0 + t) - Qy y (t0 + t)) (fun y t => Pyy y (t0 + t) - Qyy y (t0 + t))
    ?_ ((contOn_shift hP).sub (contOn_shift hQ)) ((contOn_shift hPt_c).sub (contOn_shift hQt_c))
    ((contOn_shift hPy_c).sub (contOn_shift hQy_c))
    ((contOn_shift hPyy_c).sub (contOn_shift hQyy_c)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy t ht
    have := key y hy (t - t0) (by linarith)
    simp only [add_sub_cancel] at this
    linarith
  · intro t ht
    have hg := L.one_le_g (t := t0 + t) (by linarith)
    have hgp : 0 < L.g (t0 + t) := by linarith
    refine ⟨by positivity, ?_⟩
    have : (L.g (t0 + t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg
    have h0 : 0 ≤ (L.g (t0 + t))⁻¹ := by positivity
    nlinarith
  · intro y hy t ht
    have := hPB y hy (t0 + t) (by linarith)
    have := hQ0 y hy (t0 + t) (by linarith)
    linarith
  · intro y hy t ht
    exact ((hPt y hy (t0 + t) (by linarith)).comp_const_add t0 t).sub
      ((hQt y hy (t0 + t) (by linarith)).comp_const_add t0 t)
  · intro y hy t ht
    exact (hPy y hy (t0 + t) (by linarith)).sub (hQy y hy (t0 + t) (by linarith))
  · intro y hy t ht
    exact (hPyy y hy (t0 + t) (by linarith)).sub (hQyy y hy (t0 + t) (by linarith))
  · intro t ht
    simp only [hPneu (t0 + t) (by linarith), hQneu (t0 + t) (by linarith), sub_self]
  · intro y hy t ht hw
    have ht' : t0 < t0 + t := by linarith
    have hlt : Q y (t0 + t) < P y (t0 + t) := by linarith
    have h1 := hPsub y hy (t0 + t) ht' hlt
    have h2 := hQsup y hy (t0 + t) ht' hlt
    have hγ := L.gamma_nonneg (t := t0 + t) (by linarith)
    have hq := hQ0 y hy.le (t0 + t) ht'
    have hr : 1 - (d : ℝ) * L.gamma (t0 + t) ≤ 1 := by
      have : 0 ≤ (d : ℝ) * L.gamma (t0 + t) := mul_nonneg (Nat.cast_nonneg d) hγ
      linarith
    have hpos : 0 < P y (t0 + t) - Q y (t0 + t) := by linarith
    have e1 : (1 - (d : ℝ) * L.gamma (t0 + t)) * (P y (t0 + t) - Q y (t0 + t)) ≤
        1 * (P y (t0 + t) - Q y (t0 + t)) := mul_le_mul_of_nonneg_right hr hpos.le
    have e2 : 0 ≤ Q y (t0 + t) * (P y (t0 + t) - Q y (t0 + t)) := mul_nonneg hq hpos.le
    nlinarith
  · exact hinit_of_initialTrace hPtr hQtr (contOn_shift hP) (contOn_shift hQ)
      (fun y hy => by simpa using hle y hy)

end GrowingHost.Spread

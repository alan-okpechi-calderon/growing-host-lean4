/-
  AuditRegression.lean  (repository root; NOT part of the `GrowingHost` library target)

  Regression checks for audit finding GH-L1 (v1.1.0).  In v1.0.0 the solution structures
  did not tie the t = 0 value of a solution to its values for t > 0, and the function `jump`
  below (0 at t = 0, the steady state 1 for t ≠ 0, under the growth law g ≡ 1) was an admissible
  `FKPPSol`; instantiating the `sorry`'d lemma `ode_washout_ceiling` at it derived `False`
  (`audit/FalseFromV100.lean`, which compiles only against tag v1.0.0).  This file proves, without `sorry`, that
  `jump` and the other "decoupled" counterexamples of the audit are not solutions of the repaired
  structures, and that each repaired structure (`FKPPSol`, `RadialHeatSol`, `AlleeSol`, `ColsonSol`
  in Cases M1 and M2) is still inhabited.

  Check with:  lake env lean AuditRegression.lean
  (each `#print axioms` line at the end is pinned with `#guard_msgs` to an output without `sorryAx`;
  the check prints nothing and exits 0 when it passes).
-/
import GrowingHost

open Real Set Filter Topology MeasureTheory

noncomputable section
namespace GrowingHost.AuditRegression

/-- g ≡ 1 (no growth), the growth law of the v1.0.0 counterexample. -/
def constLaw : GrowthLaw where
  g := fun _ => 1
  g' := fun _ => 0
  g_zero := rfl
  g_pos := fun _ _ => one_pos
  hasDeriv := fun t _ => hasDerivAt_const t (1 : ℝ)
  g'_nonneg := fun _ _ => le_rfl
  g'_cont := continuousOn_const

/-- The v1.0.0 counterexample: 0 at t = 0 and the steady state 1 for t ≠ 0. -/
def jump (_y t : ℝ) : ℝ := if t = 0 then 0 else 1

/-- **The v1.0.0 counterexample is not a repaired `FKPPSol`**, for any growth law and dimension,
    even if `jump` is only required to agree with the solution on the closed quadrant y ≥ 0,
    t ≥ 0. -/
theorem jump_not_FKPPSol (L : GrowthLaw) (d : ℕ) :
    ¬ ∃ sol : FKPPSol L d, ∀ y t, 0 ≤ y → 0 ≤ t → sol.uHat y t = jump y t := by
  rintro ⟨sol, hsol⟩
  have hpos : ∀ y t, 0 ≤ y → 0 < t → sol.uHat y t = 1 := fun y t hy ht => by
    rw [hsol y t hy ht.le, jump, if_neg ht.ne']
  refine not_HasInitialTrace_of_tendsto_ne (c := fun _ => 1) (R := 1) (B := 1) one_pos
    (fun t ht => ?_) (fun t ht y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) sol.trace
  · refine (aestronglyMeasurable_const (b := (1 : ℝ))).congr ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    exact (hpos y t hy.1 ht).symm
  · rw [hpos y t hy.1 ht, abs_one]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos y t hy.1 ht).symm
  · rw [hsol y 0 hy.1 le_rfl, jump, if_pos rfl]
    exact one_ne_zero

/-- In particular the exact v1.0.0 instantiation (growth law g ≡ 1, d = 1, `uHat = jump`) used to
    derive `False` from `ode_washout_ceiling` is impossible. -/
theorem no_jumpSol : ¬ ∃ sol : FKPPSol constLaw 1, sol.uHat = jump := by
  rintro ⟨sol, hsol⟩
  exact jump_not_FKPPSol constLaw 1 ⟨sol, fun y t _ _ => by rw [hsol]⟩

/-- The audit's family "Z": a compactly supported step datum at t = 0 and the solution 0 for t > 0
    (used against lemmas 2, 3, 7, 8, 10, 13, 14 of v1.0.0).  Not a repaired `FKPPSol`. -/
theorem stepThenZero_not_FKPPSol (L : GrowthLaw) (d : ℕ) :
    ¬ ∃ sol : FKPPSol L d, ∀ y t, 0 ≤ y → 0 ≤ t →
      sol.uHat y t = if t = 0 then (if y ≤ 1 then 1 / 2 else 0) else 0 := by
  rintro ⟨sol, hsol⟩
  have hpos : ∀ y t, 0 ≤ y → 0 < t → sol.uHat y t = 0 := fun y t hy ht => by
    rw [hsol y t hy ht.le, if_neg ht.ne']
  refine not_HasInitialTrace_of_tendsto_ne (c := fun _ => 0) (R := 1) (B := 0) one_pos
    (fun t ht => ?_) (fun t ht y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) sol.trace
  · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    exact (hpos y t hy.1 ht).symm
  · rw [hpos y t hy.1 ht, abs_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos y t hy.1 ht).symm
  · rw [hsol y 0 hy.1 le_rfl, if_pos rfl, if_pos hy.2]
    norm_num

/-- The audit's heat-equation counterexample (v = 2 at s = 0 and 0 for s > 0, used against lemma 6
    of v1.0.0) is not a repaired `RadialHeatSol`. -/
theorem heat_decoupled_not_RadialHeatSol (d : ℕ) :
    ¬ ∃ heat : RadialHeatSol d, ∀ y s, 0 ≤ y → 0 ≤ s →
      heat.v y s = if s = 0 then 2 else 0 := by
  rintro ⟨heat, hv⟩
  have hpos : ∀ y s, 0 ≤ y → 0 < s → heat.v y s = 0 := fun y s hy hs => by
    rw [hv y s hy hs.le, if_neg hs.ne']
  refine not_HasInitialTrace_of_tendsto_ne (c := fun _ => 0) (R := 1) (B := 0) one_pos
    (fun s hs => ?_) (fun s hs y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) heat.trace
  · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    exact (hpos y s hy.1 hs).symm
  · rw [hpos y s hy.1 hs, abs_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hpos y s hy.1 hs).symm
  · rw [hv y 0 hy.1 le_rfl, if_pos rfl]
    norm_num

/-- The audit's Colson matrix counterexample (M̂ = 0 at t = 0 and 1/2 for t > 0, used against
    lemma 11 of v1.0.0) is not a repaired `ColsonSol`: `M_trace` fails at y = 0. -/
theorem matrix_decoupled_not_ColsonSol (L : GrowthLaw) (d : ℕ) (κ : ℝ) (model : MatrixModel) :
    ¬ ∃ sol : ColsonSol L d κ model, ∀ y t, 0 ≤ y → 0 ≤ t →
      sol.MHat y t = if t = 0 then 0 else 1 / 2 := by
  rintro ⟨sol, hM⟩
  have hlim : Tendsto (fun t => sol.MHat 0 t) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hM 0 t le_rfl (le_of_lt ht), if_neg (ne_of_gt ht)]
  have h0 := tendsto_nhds_unique hlim (sol.M_trace 0 le_rfl)
  rw [hM 0 0 le_rfl le_rfl, if_pos rfl] at h0
  norm_num at h0

/-- **Non-vacuity check**: the repaired `FKPPSol` is inhabited (the steady state û ≡ 1 under
    g ≡ 1 in any dimension), so the initial-trace and regularity fields are satisfiable. -/
def oneSol (d : ℕ) : FKPPSol constLaw d where
  uHat := fun _ _ => 1
  nonneg := fun _ _ _ _ => zero_le_one
  bdd := ⟨1, one_pos, fun _ _ _ _ => le_rfl⟩
  uHat_t := fun _ _ => 0
  uHat_y := fun _ _ => 0
  uHat_yy := fun _ _ => 0
  cont := continuousOn_const
  trace := fun R _ => ⟨integrableOn_const (by simp), by simp⟩
  cont_t := continuousOn_const
  cont_y := continuousOn_const
  cont_yy := continuousOn_const
  hasDeriv_t := fun _ _ t _ => hasDerivAt_const t (1 : ℝ)
  hasDeriv_y := fun y _ _ _ => hasDerivWithinAt_const y _ (1 : ℝ)
  hasDeriv_yy := fun y _ _ _ => hasDerivAt_const y (0 : ℝ)
  pde := by
    intro y _ t _
    simp [constLaw, GrowthLaw.gamma]
  neumann := fun _ _ => rfl


/-- The audit's Colson tumour-density counterexample (a step datum for N̂ at t = 0 and N̂ = 0 for
    t > 0, used against lemmas 5 and 8 of v1.0.0) is not a repaired `ColsonSol`: `N_trace` fails. -/
theorem NHat_stepThenZero_not_ColsonSol (L : GrowthLaw) (d : ℕ) (κ : ℝ) (model : MatrixModel) :
    ¬ ∃ sol : ColsonSol L d κ model, ∀ y t, 0 ≤ y → 0 ≤ t →
      sol.NHat y t = if t = 0 then (if y ≤ 1 then 1 / 2 else 0) else 0 := by
  rintro ⟨sol, hsol⟩
  have hpos : ∀ y t, 0 ≤ y → 0 < t → sol.NHat y t = 0 := fun y t hy ht => by
    rw [hsol y t hy ht.le, if_neg ht.ne']
  refine not_HasInitialTrace_of_tendsto_ne (c := fun _ => 0) (R := 1) (B := 0) one_pos
    (fun t ht => ?_) (fun t ht y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) sol.N_trace
  · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    exact (hpos y t hy.1 ht).symm
  · rw [hpos y t hy.1 ht, abs_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos y t hy.1 ht).symm
  · rw [hsol y 0 hy.1 le_rfl, if_pos rfl, if_pos hy.2]
    norm_num

/-- A constant function has an initial trace. -/
lemma trace_const (c : ℝ) : HasInitialTrace (fun _ _ => c) :=
  fun _ _ => ⟨integrableOn_const (by simp), by simp⟩

/-- **Non-vacuity check**: the repaired `RadialHeatSol` is inhabited (v ≡ 1). -/
def heatW (d : ℕ) : RadialHeatSol d where
  v := fun _ _ => 1
  nonneg := fun _ _ _ _ => zero_le_one
  bdd := ⟨1, one_pos, fun _ _ _ _ => le_rfl⟩
  v_s := fun _ _ => 0
  v_y := fun _ _ => 0
  v_yy := fun _ _ => 0
  cont := continuousOn_const
  trace := trace_const 1
  cont_s := continuousOn_const
  cont_y := continuousOn_const
  cont_yy := continuousOn_const
  hasDeriv_s := fun _ _ s _ => hasDerivAt_const s (1 : ℝ)
  hasDeriv_y := fun y _ _ _ => hasDerivWithinAt_const y _ (1 : ℝ)
  hasDeriv_yy := fun y _ _ _ => hasDerivAt_const y (0 : ℝ)
  pde := by intro y _ s _; simp
  neumann := fun _ _ => rfl

/-- **Non-vacuity check**: the repaired `AlleeSol` is inhabited (û ≡ 0), for every growth law. -/
def alleeW (L : GrowthLaw) (d : ℕ) (θ : ℝ) : AlleeSol L d θ where
  uHat := fun _ _ => 0
  nonneg := fun _ _ _ _ => le_rfl
  bdd := ⟨1, one_pos, fun _ _ _ _ => zero_le_one⟩
  uHat_t := fun _ _ => 0
  uHat_y := fun _ _ => 0
  uHat_yy := fun _ _ => 0
  cont := continuousOn_const
  trace := trace_const 0
  cont_t := continuousOn_const
  cont_y := continuousOn_const
  cont_yy := continuousOn_const
  hasDeriv_t := fun _ _ t _ => hasDerivAt_const t (0 : ℝ)
  hasDeriv_y := fun y _ _ _ => hasDerivWithinAt_const y _ (0 : ℝ)
  hasDeriv_yy := fun y _ _ _ => hasDerivAt_const y (0 : ℝ)
  pde := by intro y _ t _; simp
  neumann := fun _ _ => rfl

/-- **Non-vacuity check**: the repaired `ColsonSol` (Case M1) is inhabited (N̂ ≡ 0, M̂ ≡ m). -/
def colsonM1W (L : GrowthLaw) (d : ℕ) (κ m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ColsonSol L d κ .M1 where
  NHat := fun _ _ => 0
  MHat := fun _ _ => m
  N_cont := continuousOn_const
  M_cont := continuousOn_const
  N_trace := trace_const 0
  M_trace := fun _ _ => tendsto_const_nhds
  N_nonneg := fun _ _ _ _ => le_rfl
  M_nonneg := fun _ _ _ _ => hm0
  M_le_one := fun _ _ _ _ => hm1
  N_bdd := ⟨1, one_pos, fun _ _ _ _ => zero_le_one⟩
  NHat_t := fun _ _ => 0
  NHat_y := fun _ _ => 0
  NHat_yy := fun _ _ => 0
  MHat_t := fun _ _ => 0
  MHat_y := fun _ _ => 0
  cont_Nt := continuousOn_const
  cont_Ny := continuousOn_const
  cont_Nyy := continuousOn_const
  cont_Mt := continuousOn_const
  cont_My := continuousOn_const
  hasDeriv_Nt := fun _ _ t _ => hasDerivAt_const t (0 : ℝ)
  hasDeriv_Ny := fun y _ _ _ => hasDerivWithinAt_const y _ (0 : ℝ)
  hasDeriv_Nyy := fun y _ _ _ => hasDerivAt_const y (0 : ℝ)
  hasDeriv_Mt := fun _ _ t _ => hasDerivAt_const t m
  hasDeriv_My := fun y _ _ _ => hasDerivAt_const y m
  tumour_pde := by intro y _ t _; simp
  neumann := fun _ _ => rfl
  matrix_ode := by intro y _ t _; simp

/-- **Non-vacuity check**: the repaired `ColsonSol` (Case M2) is inhabited (N̂ ≡ 0, M̂ ≡ 0). -/
def colsonM2W (L : GrowthLaw) (d : ℕ) (κ : ℝ) : ColsonSol L d κ .M2 where
  NHat := fun _ _ => 0
  MHat := fun _ _ => 0
  N_cont := continuousOn_const
  M_cont := continuousOn_const
  N_trace := trace_const 0
  M_trace := fun _ _ => tendsto_const_nhds
  N_nonneg := fun _ _ _ _ => le_rfl
  M_nonneg := fun _ _ _ _ => le_rfl
  M_le_one := fun _ _ _ _ => zero_le_one
  N_bdd := ⟨1, one_pos, fun _ _ _ _ => zero_le_one⟩
  NHat_t := fun _ _ => 0
  NHat_y := fun _ _ => 0
  NHat_yy := fun _ _ => 0
  MHat_t := fun _ _ => 0
  MHat_y := fun _ _ => 0
  cont_Nt := continuousOn_const
  cont_Ny := continuousOn_const
  cont_Nyy := continuousOn_const
  cont_Mt := continuousOn_const
  cont_My := continuousOn_const
  hasDeriv_Nt := fun _ _ t _ => hasDerivAt_const t (0 : ℝ)
  hasDeriv_Ny := fun y _ _ _ => hasDerivWithinAt_const y _ (0 : ℝ)
  hasDeriv_Nyy := fun y _ _ _ => hasDerivAt_const y (0 : ℝ)
  hasDeriv_Mt := fun _ _ t _ => hasDerivAt_const t (0 : ℝ)
  hasDeriv_My := fun y _ _ _ => hasDerivAt_const y (0 : ℝ)
  tumour_pde := by intro y _ t _; simp
  neumann := fun _ _ => rfl
  matrix_ode := by intro y _ t _; simp

end GrowingHost.AuditRegression

end

/-- info: 'GrowingHost.AuditRegression.jump_not_FKPPSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.jump_not_FKPPSol
/-- info: 'GrowingHost.AuditRegression.no_jumpSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.no_jumpSol
/-- info: 'GrowingHost.AuditRegression.stepThenZero_not_FKPPSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.stepThenZero_not_FKPPSol
/-- info: 'GrowingHost.AuditRegression.heat_decoupled_not_RadialHeatSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.heat_decoupled_not_RadialHeatSol
/-- info: 'GrowingHost.AuditRegression.matrix_decoupled_not_ColsonSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.matrix_decoupled_not_ColsonSol
/-- info: 'GrowingHost.AuditRegression.NHat_stepThenZero_not_ColsonSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.NHat_stepThenZero_not_ColsonSol
/-- info: 'GrowingHost.AuditRegression.oneSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.oneSol
/-- info: 'GrowingHost.AuditRegression.trace_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.trace_const
/-- info: 'GrowingHost.AuditRegression.heatW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.heatW
/-- info: 'GrowingHost.AuditRegression.alleeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.alleeW
/-- info: 'GrowingHost.AuditRegression.colsonM1W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.colsonM1W
/-- info: 'GrowingHost.AuditRegression.colsonM2W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowingHost.AuditRegression.colsonM2W

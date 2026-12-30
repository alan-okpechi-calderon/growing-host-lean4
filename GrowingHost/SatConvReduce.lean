/-
  GrowingHost/SatConvReduce.lean

  Convergence step of `StaticCore`, part 1 (the soft part): window convergence + saturation
  behind + smallness ahead ⇒ `StaticCore`.

  For a static radial Fisher–KPP solution Z (`FKPPSol L1 d`) with 0 ≤ Z ≤ 1, write
  r₀(σ) = 2σ - ((d+2)/2) ln σ.  If
  * (ahead)  for every ε > 0 there is K with Z(r, σ) ≤ ε for r ≥ r₀(σ) + K, σ large
             (this follows from the O(1) front bounds, `ahead_of_front`);
  * (behind) for every ε > 0 there is K with Z(r, σ) ≥ 1 - ε for 0 ≤ r ≤ r₀(σ) - K, σ large;
  * (window) for every ε > 0 and L > 0, for σ large there is a shift ξ with
             |Z(r₀(σ) + z, σ) - Φ₂(z - ξ)| ≤ ε for all |z| ≤ L,
  then Z has the static core, with the shift m_Z(σ) = x_f(σ; 1/2), the 1/2-front
  (`staticCore_of_window`, `staticCore_of_front_window`).  This is the last paragraph of rev4
  Step 4 (tex:1197) made precise; the window statement is what parabolic compactness and the
  Liouville lemma [HNRR 2013, Lemma 4.1] provide (see `SatConvLimit`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatRadialStatic
import GrowingHost.SatConvPhi

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatConv

open GrowingHost.SatRadial

/-- O(1) front bounds for a static solution, at every level θ ∈ (0, 1). -/
def StaticFrontBounds (d : ℕ) (Z : FKPPSol L1 d) : Prop :=
  ∀ θ, 0 < θ → θ < 1 → ∃ C, ∀ᶠ σ in atTop,
    FrontWellDefined Z.uHat σ θ ∧ |yFront Z.uHat σ θ - r0 d σ| ≤ C

/-- Smallness ahead of the Bramson position. -/
def StaticAhead (d : ℕ) (Z : FKPPSol L1 d) : Prop :=
  ∀ ε > 0, ∃ K, ∀ᶠ σ in atTop, ∀ r ≥ r0 d σ + K, Z.uHat r σ ≤ ε

/-- Saturation behind the Bramson position. -/
def StaticBehind (d : ℕ) (Z : FKPPSol L1 d) : Prop :=
  ∀ ε > 0, ∃ K, ∀ᶠ σ in atTop, ∀ r, 0 ≤ r → r ≤ r0 d σ - K → 1 - ε ≤ Z.uHat r σ

/-- Convergence to a translate of Φ₂ on every bounded window around r₀(σ). -/
def StaticWindow (d : ℕ) (W : CriticalKPPWave) (Z : FKPPSol L1 d) : Prop :=
  ∀ ε > 0, ∀ L > 0, ∀ᶠ σ in atTop, ∃ ξ : ℝ, ∀ z ∈ Icc (-L) L,
    |Z.uHat (r0 d σ + z) σ - W.Phi2 (z - ξ)| ≤ ε

/-- The O(1) front bounds give smallness ahead. -/
lemma ahead_of_front {d : ℕ} {Z : FKPPSol L1 d} (h : StaticFrontBounds d Z) :
    StaticAhead d Z := by
  intro ε hε
  set θ := min ε (1 / 2) with hθ
  have hθ0 : 0 < θ := lt_min hε (by norm_num)
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C, hC⟩ := h θ hθ0 hθ1
  refine ⟨C + 1, ?_⟩
  filter_upwards [hC] with σ ⟨hfw, hb⟩ r hr
  by_contra hcon
  push Not at hcon
  have hr0 : 0 ≤ r := by
    by_contra hneg
    push Not at hneg
    -- then yFront ≥ 0 > r ≥ r₀ + C + 1 > yFront, impossible
    obtain ⟨y, hy⟩ := hfw.1
    have h1 : y ≤ yFront Z.uHat σ θ := le_csSup hfw.2 hy
    have := (abs_le.1 hb).2
    linarith [hy.1]
  have hmem : r ∈ {y : ℝ | 0 ≤ y ∧ θ ≤ Z.uHat y σ} :=
    ⟨hr0, le_trans (min_le_left _ _) hcon.le⟩
  have h1 : r ≤ yFront Z.uHat σ θ := le_csSup hfw.2 hmem
  have := (abs_le.1 hb).2
  linarith

/-- **Window convergence + behind + ahead ⇒ approximate core** (with g ≡ 1). -/
theorem approxCore_of_window {d : ℕ} (W : CriticalKPPWave) (Z : FKPPSol L1 d)
    (hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1)
    (hahead : StaticAhead d Z) (hbehind : StaticBehind d Z) (hwin : StaticWindow d W Z) :
    ApproxCore L1 d Z.uHat W := by
  intro ε hε
  set e := ε / 2 with he
  have he0 : 0 < e := by positivity
  -- constants
  obtain ⟨Ka, hKa⟩ := hahead e he0
  obtain ⟨Kb, hKb⟩ := hbehind e he0
  obtain ⟨Ka', hKa'⟩ := hahead (1 / 8) (by norm_num)
  obtain ⟨Kb', hKb'⟩ := hbehind (1 / 8) (by norm_num)
  obtain ⟨K1, hK1⟩ : ∃ K1, ∀ z ≥ K1, W.Phi2 z ≤ e :=
    eventually_atTop.1 (W.lim_pos.eventually (ge_mem_nhds he0))
  obtain ⟨K2, hK2⟩ : ∃ K2, ∀ z ≤ K2, 1 - e ≤ W.Phi2 z :=
    eventually_atBot.1 (W.lim_neg.eventually (le_mem_nhds (by linarith)))
  have a1 := abs_nonneg Ka
  have a2 := abs_nonneg Kb
  have a3 := abs_nonneg Ka'
  have a4 := abs_nonneg Kb'
  have a5 := abs_nonneg K1
  have a6 := abs_nonneg K2
  set L := |Ka| + |Kb| + |Ka'| + |Kb'| + |K1| + |K2| + 1 with hL
  have hL0 : 0 < L := by positivity
  set e' := min e (1 / 8) with he'
  have he'0 : 0 < e' := lt_min he0 (by norm_num)
  have he'e : e' ≤ e := min_le_left _ _
  have he'8 : e' ≤ 1 / 8 := min_le_right _ _
  -- the window property, with a chosen shift
  have hw := hwin e' he'0 L hL0
  set P : ℝ → ℝ → Prop := fun σ ξ => ∀ z ∈ Icc (-L) L,
    |Z.uHat (r0 d σ + z) σ - W.Phi2 (z - ξ)| ≤ e' with hP
  set ξ : ℝ → ℝ := fun σ => Classical.epsilon (P σ) with hξ
  have hξP : ∀ σ, (∃ ξ, P σ ξ) → P σ (ξ σ) := fun σ h => Classical.epsilon_spec h
  have hLa : |Ka| ≤ L := by rw [hL]; linarith
  have hLb : |Kb| ≤ L := by rw [hL]; linarith
  -- eventually: window + bound on ξ
  have hev : ∀ᶠ σ in atTop, 0 ≤ σ ∧ L ≤ r0 d σ ∧ P σ (ξ σ) ∧ -|Kb'| < ξ σ ∧ ξ σ < |Ka'| ∧
      (∀ r ≥ r0 d σ + Ka, Z.uHat r σ ≤ e) ∧
      (∀ r, 0 ≤ r → r ≤ r0 d σ - Kb → 1 - e ≤ Z.uHat r σ) := by
    filter_upwards [hw, hKa, hKb, hKa', hKb', r0_ge d, eventually_ge_atTop L,
      eventually_ge_atTop 0] with σ hwσ ha hb ha' hb' hr0 hσL hσ0
    have hP' := hξP σ hwσ
    have hLr : L ≤ r0 d σ := hσL.trans hr0
    refine ⟨hσ0, hLr, hP', ?_, ?_, ha, hb⟩
    · -- at z = -|Kb'|: Z ≥ 7/8, so Φ₂(-|Kb'| - ξ) ≥ 3/4 > Φ₂(0)
      have hz : -|Kb'| ∈ Icc (-L) L := ⟨by rw [hL]; linarith, by linarith⟩
      have h1 := hP' _ hz
      have h2 := hb' (r0 d σ + -|Kb'|) (by linarith [hz.1]) (by linarith [le_abs_self Kb'])
      have h3 : 1 / 2 < W.Phi2 (-|Kb'| - ξ σ) := by
        have := (abs_le.1 h1).2; linarith
      rw [← W.norm_zero] at h3
      have := (StrictAnti.lt_iff_gt W.strictAnti).1 h3
      linarith
    · have hz : |Ka'| ∈ Icc (-L) L := ⟨by linarith, by rw [hL]; linarith⟩
      have h1 := hP' _ hz
      have h2 := ha' (r0 d σ + |Ka'|) (by linarith [le_abs_self Ka'])
      have h3 : W.Phi2 (|Ka'| - ξ σ) < 1 / 2 := by
        have := (abs_le.1 h1).1; linarith
      rw [← W.norm_zero] at h3
      have := (StrictAnti.lt_iff_gt W.strictAnti).1 h3
      linarith
  refine ⟨fun σ => r0 d σ + ξ σ, |Ka'| + |Kb'|, ?_, ?_⟩
  · filter_upwards [hev] with σ ⟨_, _, _, h1, h2, _, _⟩
    rw [show r0 d σ + ξ σ - r0 d σ = ξ σ by ring, abs_le]
    constructor <;> linarith
  · filter_upwards [hev] with σ ⟨hσ0, hLr, hPσ, h1, h2, ha, hb⟩
    refine le_trans (supErr_le (b := e) W fun x hx => ?_) (by linarith)
    rw [physField_L1]
    set z := x - r0 d σ with hz
    have hxz : x = r0 d σ + z := by ring
    have hm : x - (r0 d σ + ξ σ) = z - ξ σ := by ring
    rw [hm]
    have hZ0 := Z.nonneg x hx σ hσ0
    have hZ1' := hZ1 x hx σ hσ0
    have hΦ0 := Phi2_pos W (z - ξ σ)
    have hΦ1 := Phi2_lt_one W (z - ξ σ)
    by_cases hzL : z ∈ Icc (-L) L
    · have := hPσ z hzL
      rw [← hxz] at this
      linarith
    · rw [Set.mem_Icc, not_and_or] at hzL
      rcases hzL with hzL | hzL
      · push Not at hzL
        -- behind
        have hZb := hb x hx (by linarith [neg_abs_le Kb, le_abs_self Kb])
        have hΦb := hK2 (z - ξ σ) (by rw [hL] at hzL; linarith [le_abs_self K2, neg_abs_le K2])
        rw [abs_le]; constructor <;> linarith
      · push Not at hzL
        -- ahead
        have hZa := ha x (by linarith [le_abs_self Ka])
        have hΦa := hK1 (z - ξ σ) (by rw [hL] at hzL; linarith [le_abs_self K1])
        rw [abs_le]; constructor <;> linarith

/-- **Window convergence + behind + ahead ⇒ static core**, with m_Z(σ) = x_f(σ; 1/2). -/
theorem staticCore_of_window {d : ℕ} (W : CriticalKPPWave) (Z : FKPPSol L1 d)
    (hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1)
    (hahead : StaticAhead d Z) (hbehind : StaticBehind d Z) (hwin : StaticWindow d W Z) :
    StaticCore d W Z := by
  obtain ⟨hconv, hfr, -⟩ := sat_radial_of_approxCore_gen L1 d Z.uHat Z.nonneg hZ1 W
    (approxCore_of_window W Z hZ1 hahead hbehind hwin)
  obtain ⟨-, C, -, hC⟩ := hfr (1 / 2) (by norm_num) (by norm_num)
  exact ⟨fun σ => xFront L1 Z.uHat σ (1 / 2), C, hC, hconv⟩

/-- The same with the front bounds in place of the smallness ahead. -/
theorem staticCore_of_front_window {d : ℕ} (W : CriticalKPPWave) (Z : FKPPSol L1 d)
    (hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1)
    (hfront : StaticFrontBounds d Z) (hbehind : StaticBehind d Z) (hwin : StaticWindow d W Z) :
    StaticCore d W Z :=
  staticCore_of_window W Z hZ1 (ahead_of_front hfront) hbehind hwin

end GrowingHost.SatConv

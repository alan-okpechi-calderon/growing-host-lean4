/-
  GrowingHost/SatRadialReduce.lean

  Sorry-free reduction of `fkpp_sat_radial_d` (Deep.lean [14/15], rev4 Theorem (sat-radial)(b))
  to its analytic core:

    (CORE)  there are a shift m(t) and a constant C with |m(t) - r₀(t)| ≤ C eventually,
            r₀(t) = 2t - ((d+2)/2) ln t, and sup_{x ≥ 0} |u(x, t) - Φ₂(x - m(t))| → 0.

  From (CORE) we derive all three conclusions of `fkpp_sat_radial_d` exactly as stated in
  Deep.lean (shift x_f(t; 1/2), front well-definedness and O(1) log-delay for every level,
  width limits), see `sat_radial_of_core`.  This is the last paragraph of the paper's proof
  (rev4 tex:1199, "from which the level-set width limit follows immediately by strict
  monotonicity of Φ₂") made precise; it also shows that every θ-level front x_f(t; θ) is
  within o(1) of m(t) + Φ₂⁻¹(θ).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.Framework

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatRadial

/-- The radial Bramson position r₀(t) = 2t - ((d+2)/2) ln t. -/
def r0 (d : ℕ) (t : ℝ) : ℝ := 2 * t - ((d : ℝ) + 2) / 2 * Real.log t

/-- The uniform profile error sup_{x ≥ 0} |u(x, t) - Φ₂(x - m)| (the quantity in
`CoherenceC2StarAt`). -/
def supErr (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (W : CriticalKPPWave) (m t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ≥ 0, r = |physField L uHat x t - W.Phi2 (x - m)|}

/-! ### Properties of the critical wave Φ₂ -/

lemma Phi2_continuous (W : CriticalKPPWave) : Continuous W.Phi2 :=
  continuous_iff_continuousAt.2 fun z => (W.hasDeriv1 z).continuousAt

lemma Phi2_pos (W : CriticalKPPWave) (z : ℝ) : 0 < W.Phi2 z := by
  have h1 : W.Phi2 (z + 1) < W.Phi2 z := W.strictAnti (by linarith)
  have h2 : 0 ≤ W.Phi2 (z + 1) := by
    refine le_of_tendsto W.lim_pos ?_
    filter_upwards [eventually_ge_atTop (z + 1)] with w hw
    exact W.strictAnti.antitone hw
  linarith

lemma Phi2_lt_one (W : CriticalKPPWave) (z : ℝ) : W.Phi2 z < 1 := by
  have h1 : W.Phi2 z < W.Phi2 (z - 1) := W.strictAnti (by linarith)
  have h2 : W.Phi2 (z - 1) ≤ 1 := by
    refine ge_of_tendsto W.lim_neg ?_
    filter_upwards [eventually_le_atBot (z - 1)] with w hw
    exact W.strictAnti.antitone hw
  linarith

lemma exists_Phi2_eq (W : CriticalKPPWave) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ z, W.Phi2 z = θ := by
  obtain ⟨a, ha⟩ := (W.lim_neg.eventually (lt_mem_nhds h1)).exists
  obtain ⟨b, hb⟩ := (W.lim_pos.eventually (gt_mem_nhds h0)).exists
  exact intermediate_value_univ b a (Phi2_continuous W) ⟨hb.le, ha.le⟩

/-- Φ₂ is uniformly continuous (continuous with limits at ±∞). -/
lemma Phi2_uniformContinuous (W : CriticalKPPWave) : UniformContinuous W.Phi2 := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨K1, hK1⟩ : ∃ K1, ∀ z ≥ K1, W.Phi2 z < ε / 2 :=
    eventually_atTop.1 (W.lim_pos.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨K2, hK2⟩ : ∃ K2, ∀ z ≤ K2, 1 - ε / 2 < W.Phi2 z :=
    eventually_atBot.1 (W.lim_neg.eventually (lt_mem_nhds (by linarith)))
  have huc := (isCompact_Icc (a := K2 - 1) (b := K1 + 1)).uniformContinuousOn_of_continuous
    (Phi2_continuous W).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ0, hδ0, hδ⟩ := huc ε hε
  refine ⟨min δ0 1, lt_min hδ0 one_pos, fun {a b} hab => ?_⟩
  have hab0 : dist a b < δ0 := lt_of_lt_of_le hab (min_le_left _ _)
  have hab1 : |a - b| < 1 := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hab (min_le_right _ _)
  rw [abs_lt] at hab1
  rw [Real.dist_eq]
  have pa := Phi2_pos W a
  have pb := Phi2_pos W b
  have qa := Phi2_lt_one W a
  have qb := Phi2_lt_one W b
  by_cases hhi : K1 ≤ a ∧ K1 ≤ b
  · have := hK1 a hhi.1
    have := hK1 b hhi.2
    rw [abs_lt]; constructor <;> linarith
  by_cases hlo : a ≤ K2 ∧ b ≤ K2
  · have := hK2 a hlo.1
    have := hK2 b hlo.2
    rw [abs_lt]; constructor <;> linarith
  have hup : a ≤ K1 + 1 ∧ b ≤ K1 + 1 := by
    by_cases ha : K1 ≤ a
    · have hb : b < K1 := by
        by_contra hb; exact hhi ⟨ha, not_lt.1 hb⟩
      constructor <;> linarith
    · constructor <;> linarith
  have hdn : K2 - 1 ≤ a ∧ K2 - 1 ≤ b := by
    by_cases ha : a ≤ K2
    · have hb : K2 < b := by
        by_contra hb; exact hlo ⟨ha, not_lt.1 hb⟩
      constructor <;> linarith
    · constructor <;> linarith
  have := hδ a ⟨hdn.1, hup.1⟩ b ⟨hdn.2, hup.2⟩ hab0
  rwa [Real.dist_eq] at this

/-! ### The profile error -/

section Err

variable {L : GrowthLaw} {uHat : ℝ → ℝ → ℝ} (W : CriticalKPPWave) {M : ℝ}

lemma physField_mul (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    physField L uHat (L.g t * y) t = uHat y t := by
  unfold physField
  have hg := (L.g_pos t ht).ne'
  congr 1
  field_simp

lemma err_bdd (hnn : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t) (hM : ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ) :
    BddAbove {r : ℝ | ∃ x ≥ 0, r = |physField L uHat x t - W.Phi2 (x - m)|} := by
  refine ⟨M + 1, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hy : 0 ≤ x / L.g t := div_nonneg hx (L.g_pos t ht).le
  have h1 := hnn _ hy t ht
  have h2 := hM _ hy t ht
  have h3 := Phi2_pos W (x - m)
  have h4 := Phi2_lt_one W (x - m)
  unfold physField
  rw [abs_le]; constructor <;> linarith

lemma err_le (hnn : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t) (hM : ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |physField L uHat x t - W.Phi2 (x - m)| ≤ supErr L uHat W m t :=
  le_csSup (err_bdd W hnn hM ht m) ⟨x, hx, rfl⟩

lemma supErr_nonneg (hnn : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M) {t : ℝ} (ht : 0 ≤ t) (m : ℝ) :
    0 ≤ supErr L uHat W m t :=
  (abs_nonneg _).trans (err_le (L := L) W hnn hM ht m le_rfl)

lemma supErr_le {t m b : ℝ}
    (h : ∀ x ≥ 0, |physField L uHat x t - W.Phi2 (x - m)| ≤ b) : supErr L uHat W m t ≤ b :=
  csSup_le ⟨_, 0, le_rfl, rfl⟩ (by rintro r ⟨x, hx, rfl⟩; exact h x hx)

/-- **Front location at a fixed time.**  For a level θ = Φ₂(z) and a tolerance η > 0 there is
δ > 0 such that at every time t ≥ 0 with profile error < δ along the shift m and m + z - η ≥ 0,
the θ-level set is non-empty and bounded and |x_f(t; θ) - m - z| ≤ η. -/
theorem front_at (hnn : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M) {θ z : ℝ} (hz : W.Phi2 z = θ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ≥ 0, ∀ m : ℝ, supErr L uHat W m t < δ → 0 ≤ m + (z - η) →
      FrontWellDefined uHat t θ ∧ |xFront L uHat t θ - m - z| ≤ η := by
  have hΦa : θ < W.Phi2 (z - η) := hz ▸ W.strictAnti (by linarith)
  have hΦb : W.Phi2 (z + η) < θ := hz ▸ W.strictAnti (by linarith)
  refine ⟨min (W.Phi2 (z - η) - θ) (θ - W.Phi2 (z + η)), lt_min (by linarith) (by linarith), ?_⟩
  intro t ht m hEt hma
  have hδ1 : min (W.Phi2 (z - η) - θ) (θ - W.Phi2 (z + η)) ≤ W.Phi2 (z - η) - θ :=
    min_le_left _ _
  have hδ2 : min (W.Phi2 (z - η) - θ) (θ - W.Phi2 (z + η)) ≤ θ - W.Phi2 (z + η) :=
    min_le_right _ _
  have hg := L.g_pos t ht
  set S := {y : ℝ | 0 ≤ y ∧ θ ≤ uHat y t} with hS
  have hmem : (m + (z - η)) / L.g t ∈ S := by
    refine ⟨div_nonneg hma hg.le, ?_⟩
    have h := err_le (L := L) W hnn hM ht m hma
    have he : m + (z - η) - m = z - η := by ring
    rw [he] at h
    unfold physField at h
    have := (abs_le.1 h).1
    linarith
  have hub : ∀ y ∈ S, y ≤ (m + (z + η)) / L.g t := by
    rintro y ⟨hy0, hyθ⟩
    have hx : 0 ≤ L.g t * y := mul_nonneg hg.le hy0
    have h := err_le (L := L) W hnn hM ht m hx
    rw [physField_mul L uHat ht] at h
    have hlt : W.Phi2 (z + η) < W.Phi2 (L.g t * y - m) := by
      have := (abs_le.1 h).2
      linarith
    have h2 := (StrictAnti.lt_iff_gt W.strictAnti).1 hlt
    rw [le_div_iff₀ hg]
    linarith
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hbdd : BddAbove S := ⟨_, hub⟩
  refine ⟨⟨hne, hbdd⟩, ?_⟩
  have h1 : (m + (z - η)) / L.g t ≤ yFront uHat t θ := le_csSup hbdd hmem
  have h2 : yFront uHat t θ ≤ (m + (z + η)) / L.g t := csSup_le hne hub
  rw [div_le_iff₀ hg] at h1
  rw [le_div_iff₀ hg] at h2
  unfold xFront
  rw [abs_le]; constructor <;> nlinarith

end Err

/-! ### r₀(t) → ∞ -/

lemma r0_ge (d : ℕ) : ∀ᶠ t in atTop, t ≤ r0 d t := by
  set k : ℝ := ((d : ℝ) + 2) / 2 with hk
  have hkpos : 0 < k := by positivity
  have hb := Real.isLittleO_log_id_atTop.bound (inv_pos.2 hkpos)
  filter_upwards [hb, eventually_ge_atTop 0] with t ht ht0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg ht0] at ht
  have h1 : k * Real.log t ≤ k * (k⁻¹ * t) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) hkpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul] at h1
  unfold r0
  rw [← hk]
  linarith

/-! ### The reduction -/

/-- The **approximate analytic core** of `fkpp_sat_radial_d`: for every ε > 0 there is a shift
m(t) within O(1) of r₀(t) = 2t - ((d+2)/2) ln t along which the uniform profile error is
eventually ≤ ε.  (The paper's proof, rev4 tex:1199, produces exactly this, with the shift
m_{τ₀}(τ) of the static comparison solution U_max started at τ₀ and ε = ε_{τ₀}.) -/
def ApproxCore (L : GrowthLaw) (d : ℕ) (uHat : ℝ → ℝ → ℝ) (W : CriticalKPPWave) : Prop :=
  ∀ ε > 0, ∃ m : ℝ → ℝ, ∃ C : ℝ, (∀ᶠ t in atTop, |m t - r0 d t| ≤ C) ∧
    ∀ᶠ t in atTop, supErr L uHat W (m t) t ≤ ε

/-- An exact core (one shift, error → 0) is an approximate core. -/
lemma approxCore_of_core {L : GrowthLaw} {d : ℕ} {uHat : ℝ → ℝ → ℝ} {W : CriticalKPPWave}
    (m : ℝ → ℝ) (C : ℝ) (hmC : ∀ᶠ t in atTop, |m t - r0 d t| ≤ C)
    (hE : Tendsto (fun t => supErr L uHat W (m t) t) atTop (𝓝 0)) : ApproxCore L d uHat W :=
  fun _ hε => ⟨m, C, hmC, (hE.eventually (ge_mem_nhds hε))⟩

/-- **Reduction of `fkpp_sat_radial_d` to its approximate analytic core.**  For any bounded
non-negative `uHat` (in particular `sol.uHat` of an `FKPPSol`), `ApproxCore` implies the three
conclusions of `fkpp_sat_radial_d` verbatim. -/
theorem sat_radial_of_approxCore_gen (L : GrowthLaw) (d : ℕ) (uHat : ℝ → ℝ → ℝ) {M : ℝ}
    (hnn : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t) (hM : ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M)
    (W : CriticalKPPWave) (hcore : ApproxCore L d uHat W) :
    CoherenceC2StarAt L uHat W (fun t => xFront L uHat t (1 / 2)) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (∀ᶠ t in atTop, FrontWellDefined uHat t θ) ∧
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C) ∧
    (∀ θ₁ θ₂ z₁ z₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → W.Phi2 z₁ = θ₁ → W.Phi2 z₂ = θ₂ →
      Tendsto (fun t => widthX L uHat t θ₁ θ₂) atTop (𝓝 (z₁ - z₂))) := by
  -- a shift within O(1) of r₀ tends to +∞
  have hm : ∀ (m : ℝ → ℝ) (C : ℝ), (∀ᶠ t in atTop, |m t - r0 d t| ≤ C) →
      ∀ a : ℝ, ∀ᶠ t in atTop, 0 ≤ m t + a := by
    intro m C hmC a
    filter_upwards [hmC, r0_ge d, eventually_ge_atTop (C - a)] with t h1 h2 h3
    have := (abs_le.1 h1).1
    linarith
  -- eventual front location along an approximate core
  have hloc : ∀ {θ z : ℝ}, W.Phi2 z = θ → ∀ η > 0, ∃ m : ℝ → ℝ, ∃ C : ℝ,
      (∀ᶠ t in atTop, |m t - r0 d t| ≤ C) ∧ (∀ᶠ t in atTop, supErr L uHat W (m t) t < η) ∧
      ∀ᶠ t in atTop, FrontWellDefined uHat t θ ∧ |xFront L uHat t θ - m t - z| ≤ η := by
    intro θ z hz η hη
    obtain ⟨δ, hδ, hfr⟩ := front_at (L := L) W hnn hM hz hη
    obtain ⟨m, C, hmC, hE⟩ := hcore (min δ η / 2) (by positivity)
    refine ⟨m, C, hmC, ?_, ?_⟩
    · filter_upwards [hE] with t ht
      have : min δ η ≤ η := min_le_right _ _
      linarith [lt_min hδ hη]
    filter_upwards [hE, hm m C hmC (z - η), eventually_ge_atTop 0] with t h1 h2 ht
    refine hfr t ht (m t) ?_ h2
    have : min δ η ≤ δ := min_le_left _ _
    linarith [lt_min hδ hη]
  -- the 1/2 level: x_f(t;1/2) is within η of a shift with error < η
  refine ⟨?_, ?_, ?_⟩
  · -- (i) uniform convergence along x_f(t; 1/2)
    show Tendsto (fun t => supErr L uHat W (xFront L uHat t (1 / 2)) t) atTop (𝓝 0)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hΦ⟩ := Metric.uniformContinuous_iff.1 (Phi2_uniformContinuous W) (ε / 2)
      (half_pos hε)
    obtain ⟨m, C, -, hE, hfr⟩ := hloc W.norm_zero (min δ (ε / 2) / 2) (by positivity)
    filter_upwards [hE, hfr, eventually_ge_atTop 0] with t h2 h1 ht
    have hmin1 : min δ (ε / 2) ≤ δ := min_le_left _ _
    have hmin2 : min δ (ε / 2) ≤ ε / 2 := min_le_right _ _
    have hmin0 : 0 < min δ (ε / 2) := lt_min hδ (half_pos hε)
    have h1' : |xFront L uHat t (1 / 2) - m t| < δ := by
      have := h1.2; rw [sub_zero] at this; linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supErr_nonneg (L := L) W hnn hM ht _)]
    have hb : supErr L uHat W (xFront L uHat t (1 / 2)) t ≤ supErr L uHat W (m t) t + ε / 2 := by
      refine supErr_le W fun x hx => ?_
      have e1 := err_le (L := L) W hnn hM ht (m t) hx
      have e2 : |W.Phi2 (x - m t) - W.Phi2 (x - xFront L uHat t (1 / 2))| < ε / 2 := by
        have := hΦ (a := x - m t) (b := x - xFront L uHat t (1 / 2)) (by
          rw [Real.dist_eq]
          have : x - m t - (x - xFront L uHat t (1 / 2)) = xFront L uHat t (1 / 2) - m t := by
            ring
          rw [this]; exact h1')
        rwa [Real.dist_eq] at this
      calc |physField L uHat x t - W.Phi2 (x - xFront L uHat t (1 / 2))|
          ≤ |physField L uHat x t - W.Phi2 (x - m t)| +
            |W.Phi2 (x - m t) - W.Phi2 (x - xFront L uHat t (1 / 2))| := abs_sub_le _ _ _
        _ ≤ supErr L uHat W (m t) t + ε / 2 := by linarith
    linarith
  · -- (ii) every level: well-defined front and O(1) log-delay
    intro θ hθ0 hθ1
    obtain ⟨z, hz⟩ := exists_Phi2_eq W hθ0 hθ1
    obtain ⟨m, C, hmC, -, hfr⟩ := hloc hz 1 one_pos
    refine ⟨hfr.mono fun t ht => ht.1, 1 + |z| + |C| + 1, by positivity, ?_⟩
    filter_upwards [hfr, hmC] with t h1 h2
    have h3 : r0 d t = 2 * t - ((d : ℝ) + 2) / 2 * Real.log t := rfl
    rw [← h3]
    have e : xFront L uHat t θ - r0 d t = (xFront L uHat t θ - m t - z) + z + (m t - r0 d t) := by
      ring
    rw [e]
    calc |xFront L uHat t θ - m t - z + z + (m t - r0 d t)|
        ≤ |xFront L uHat t θ - m t - z + z| + |m t - r0 d t| := abs_add_le _ _
      _ ≤ |xFront L uHat t θ - m t - z| + |z| + |m t - r0 d t| := by
          linarith [abs_add_le (xFront L uHat t θ - m t - z) z]
      _ ≤ 1 + |z| + |C| + 1 := by linarith [le_abs_self C, h1.2]
  · -- (iii) width limits
    intro θ₁ θ₂ z₁ z₂ _ _ _ hz₁ hz₂
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    -- one approximate core serves both levels
    obtain ⟨δ₁, hδ₁, hfr₁⟩ := front_at (L := L) W hnn hM hz₁ (half_pos (half_pos hε))
    obtain ⟨δ₂, hδ₂, hfr₂⟩ := front_at (L := L) W hnn hM hz₂ (half_pos (half_pos hε))
    obtain ⟨m, C, hmC, hE⟩ := hcore (min δ₁ δ₂ / 2) (by positivity)
    have hmin1 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    have hmin2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    have hmin0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    filter_upwards [hE, hm m C hmC (z₁ - ε / 2 / 2), hm m C hmC (z₂ - ε / 2 / 2),
      eventually_ge_atTop 0] with t hEt ha1 ha2 ht
    have f1 := (hfr₁ t ht (m t) (by linarith) ha1).2
    have f2 := (hfr₂ t ht (m t) (by linarith) ha2).2
    rw [Real.dist_eq]
    have e : widthX L uHat t θ₁ θ₂ - (z₁ - z₂) =
        (xFront L uHat t θ₁ - m t - z₁) - (xFront L uHat t θ₂ - m t - z₂) := by
      unfold widthX; ring
    rw [e]
    calc |(xFront L uHat t θ₁ - m t - z₁) - (xFront L uHat t θ₂ - m t - z₂)|
        ≤ |xFront L uHat t θ₁ - m t - z₁| + |xFront L uHat t θ₂ - m t - z₂| := abs_sub _ _
      _ < ε := by linarith

/-- `sat_radial_of_approxCore_gen` for a solution `sol : FKPPSol L d`. -/
theorem sat_radial_of_approxCore (L : GrowthLaw) (d : ℕ) (sol : FKPPSol L d)
    (W : CriticalKPPWave) (hcore : ApproxCore L d sol.uHat W) :
    CoherenceC2StarAt L sol.uHat W (fun t => xFront L sol.uHat t (1 / 2)) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L sol.uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C) ∧
    (∀ θ₁ θ₂ z₁ z₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → W.Phi2 z₁ = θ₁ → W.Phi2 z₂ = θ₂ →
      Tendsto (fun t => widthX L sol.uHat t θ₁ θ₂) atTop (𝓝 (z₁ - z₂))) := by
  obtain ⟨M, -, hM⟩ := sol.bdd
  exact sat_radial_of_approxCore_gen L d sol.uHat sol.nonneg hM W hcore

/-- **Conditional closure of `fkpp_sat_radial_d`.**  The Deep.lean statement verbatim, with the
single extra hypothesis that `sol` has the approximate analytic core.  (All other hypotheses
of the Deep statement are unused here: they are what the core itself needs.) -/
theorem fkpp_sat_radial_d_of_approxCore (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : MeasureTheory.IntegrableOn (fun t => gInf - L.g t) (Ici 0))
    (hcore : ApproxCore L d sol.uHat W) :
    CoherenceC2StarAt L sol.uHat W (fun t => xFront L sol.uHat t (1 / 2)) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L sol.uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C) ∧
    (∀ θ₁ θ₂ z₁ z₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → W.Phi2 z₁ = θ₁ → W.Phi2 z₂ = θ₂ →
      Tendsto (fun t => widthX L sol.uHat t θ₁ θ₂) atTop (𝓝 (z₁ - z₂))) :=
  sat_radial_of_approxCore L d sol W hcore

end GrowingHost.SatRadial

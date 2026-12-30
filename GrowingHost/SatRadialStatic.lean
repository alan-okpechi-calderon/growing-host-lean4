/-
  GrowingHost/SatRadialStatic.lean

  Reduction of `fkpp_sat_radial_d` (Deep.lean [14/15]) to a statement about the STATIC radial
  Fisher–KPP equation Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z² alone.

  `StaticCore d W Z`: the static solution Z (an `FKPPSol L1 d`, g ≡ 1) converges uniformly on
  r ≥ 0 to Φ₂(r - m_Z(σ)) along a shift with m_Z(σ) = 2σ - ((d+2)/2) ln σ + O(1).

  `approxCore_of_static`: if for arbitrarily large t₀ the static solution Z started from
  Z(r, 0) = û(r/g_∞, t₀) exists (continuous up to σ = 0) and has `StaticCore`, then û has the
  approximate core `ApproxCore` of `SatRadialReduce`, hence (by `sat_radial_of_approxCore`) all
  three conclusions of `fkpp_sat_radial_d`.  Ingredients: the sandwich
      E(t) Z(g_∞ y, σ(t)) ≤ û(y, t) ≤ A(t₀) E(t) Z(g_∞ y, σ(t))     (t > t₀)
  with e^{-eLow(t₀)} ≤ E ≤ 1, A(t₀) → 1, eLow(t₀) → 0 (`SatRadialSandwich`, `SatRadialClock`),
  |σ(t) - t| ≤ t₀ + 2 g_∞ tail(t₀), and (g_∞ - g(t)) t → 0 for the change of space variable
  g_∞ y vs. x = g(t) y.  This is rev4 Step 4, last paragraph (tex:1199) made precise.

  Also: `u_le_one` (û ≤ 1 for data ≤ 1, any growth law, in particular for the static Z).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatRadialClock
import GrowingHost.SatRadialReduce

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatRadial

open GrowingHost.Spread

/-! ### û ≤ 1 -/

/-- Data ≤ 1 gives û ≤ 1 for all times (comparison with the super-solution 1; γ ≥ 0). -/
theorem u_le_one {L : GrowthLaw} {d : ℕ} (hd : 0 < d) (sol : FKPPSol L d)
    (h0 : ∀ y ≥ 0, sol.uHat y 0 ≤ 1) : ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ 1 := by
  obtain ⟨M, -, hM⟩ := sol.bdd
  intro y hy t ht
  rcases ht.lt_or_eq with ht | ht
  · have hc : ContinuousOn (fun p : ℝ × ℝ => (fun _ _ => (1 : ℝ)) p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
      continuousOn_const
    refine compare_general L d hd le_rfl sol.uHat sol.uHat_t sol.uHat_y sol.uHat_yy
      (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (trace_shift_sol sol le_rfl) (trace_shift_of_contOn (f := fun _ _ => (1:ℝ)) (t0 := 0) hc)
      sol.cont sol.cont_t sol.cont_y sol.cont_yy continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const
      (fun y hy t ht => sol.hasDeriv_t y hy t ht) (fun y hy t ht => sol.hasDeriv_y y hy t ht)
      (fun y hy t ht => sol.hasDeriv_yy y hy t ht) (fun t ht => sol.neumann t ht)
      (fun y _ t _ => hasDerivAt_const _ _) (fun y _ t _ => hasDerivWithinAt_const _ _ _)
      (fun y _ t _ => hasDerivAt_const _ _) (fun _ _ => rfl)
      (B := M) (fun y hy t ht => hM y hy t ht.le) (fun _ _ _ _ => zero_le_one) ?_ ?_ h0 y hy t ht
    · intro y hy t ht hlt
      rw [sol.pde y hy t ht]
      have : sol.uHat y t ≤ sol.uHat y t ^ 2 := by nlinarith
      linarith
    · intro y hy t ht _
      have hγ := L.gamma_nonneg ht.le
      have : 0 ≤ (d : ℝ) * L.gamma t := mul_nonneg (Nat.cast_nonneg d) hγ
      simp only [mul_zero, add_zero, mul_one, one_pow]
      linarith
  · subst ht; exact h0 y hy

/-! ### The static core -/

/-- **Static core** of a static radial Fisher–KPP solution Z: uniform convergence on r ≥ 0 to
Φ₂(r - m_Z(σ)) along a shift within O(1) of 2σ - ((d+2)/2) ln σ.  (For L1 the physical field is
Z itself, so `supErr L1 Z.uHat W m σ = sup_{r ≥ 0} |Z(r, σ) - Φ₂(r - m)|`.) -/
def StaticCore (d : ℕ) (W : CriticalKPPWave) (Z : FKPPSol L1 d) : Prop :=
  ∃ mZ : ℝ → ℝ, ∃ C : ℝ, (∀ᶠ σ in atTop, |mZ σ - r0 d σ| ≤ C) ∧
    Tendsto (fun σ => supErr L1 Z.uHat W (mZ σ) σ) atTop (𝓝 0)

lemma physField_L1 (u : ℝ → ℝ → ℝ) (x σ : ℝ) : physField L1 u x σ = u x σ := by
  simp [physField, L1_g]

/-! ### σ(t) vs t -/

lemma sig_ge {L : GrowthLaw} {gI : ℝ} (hg : Tendsto L.g atTop (𝓝 gI)) {t0 t : ℝ}
    (ht0 : 0 ≤ t0) (ht : t0 ≤ t) : t - t0 ≤ sig L gI t0 t := by
  have hgI := gI_ge_one hg
  have h := SatSpeed.s_sub_ge L hg ht0 ht
  have h2 : (t - t0) * gI⁻¹ ^ 2 * gI ^ 2 = t - t0 := by field_simp
  unfold sig
  nlinarith [sq_nonneg gI]

lemma sig_le {L : GrowthLaw} {gI : ℝ} (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) {t0 t : ℝ}
    (ht0 : 0 ≤ t0) (ht : t0 ≤ t) : sig L gI t0 t ≤ t - t0 + 2 * gI * tail L gI t0 := by
  have := clock_upper hg hint ht0 ht
  unfold sig; linarith

lemma sig_tendsto {L : GrowthLaw} {gI : ℝ} (hg : Tendsto L.g atTop (𝓝 gI)) {t0 : ℝ}
    (ht0 : 0 ≤ t0) : Tendsto (sig L gI t0) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-t0) tendsto_id)
  filter_upwards [eventually_ge_atTop t0] with t ht
  have := sig_ge hg ht0 ht
  simp only [id]; linarith

/-- |r₀(σ) - r₀(t)| ≤ 2B + ((d+2)/2) ln 2 when |σ - t| ≤ B and t ≥ 2B + 1. -/
lemma r0_sub_le (d : ℕ) {σ t B : ℝ} (hB : 0 ≤ B) (hσ1 : t - B ≤ σ) (hσ2 : σ ≤ t + B)
    (ht : 2 * B + 1 ≤ t) :
    |r0 d σ - r0 d t| ≤ 2 * B + ((d : ℝ) + 2) / 2 * Real.log 2 := by
  have htp : 0 < t := by linarith
  have hσp : 0 < σ := by linarith
  have hk : 0 ≤ ((d : ℝ) + 2) / 2 := by positivity
  have hl1 : Real.log σ ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul (by norm_num) htp.ne']
    exact Real.log_le_log hσp (by linarith)
  have hl2 : Real.log t ≤ Real.log 2 + Real.log σ := by
    rw [← Real.log_mul (by norm_num) hσp.ne']
    exact Real.log_le_log htp (by linarith)
  have hlog : |Real.log σ - Real.log t| ≤ Real.log 2 := by
    rw [abs_le]; constructor <;> linarith
  have hst : |σ - t| ≤ B := by rw [abs_le]; constructor <;> linarith
  have e : r0 d σ - r0 d t = 2 * (σ - t) - ((d : ℝ) + 2) / 2 * (Real.log σ - Real.log t) := by
    unfold r0; ring
  rw [e]
  calc |2 * (σ - t) - ((d : ℝ) + 2) / 2 * (Real.log σ - Real.log t)|
      ≤ |2 * (σ - t)| + |((d : ℝ) + 2) / 2 * (Real.log σ - Real.log t)| := abs_sub _ _
    _ = 2 * |σ - t| + ((d : ℝ) + 2) / 2 * |Real.log σ - Real.log t| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hk]
    _ ≤ 2 * B + ((d : ℝ) + 2) / 2 * Real.log 2 := by
        gcongr

/-! ### The conversion -/

/-- **Static core ⇒ approximate core.**  If for every T there is t₀ ≥ T and a static radial
Fisher–KPP solution Z (continuous up to σ = 0) with Z(r, 0) = û(r/g_∞, t₀) having the static
core, then û has the approximate core. -/
theorem approxCore_of_static (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave) {gI : ℝ} (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0))
    (hstat : ∀ T : ℝ, ∃ t0 ≥ T, ∃ Z : FKPPSol L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gI) t0) ∧ StaticCore d W Z) :
    ApproxCore L d sol.uHat W := by
  intro ε hε
  have hgI := gI_ge_one hg
  have hgI0 : 0 < gI := by linarith
  set e := ε / 4 with he
  have he0 : 0 < e := by positivity
  -- û ≤ 1
  have hu1 : ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ 1 := by
    refine u_le_one hd sol fun y hy => ?_
    have := init.upper y hy
    split_ifs at this <;> linarith [init.hM0]
  -- choose t₀
  have hA := (Aup_tendsto hg d).eventually (Metric.ball_mem_nhds (1 : ℝ) he0)
  have hneg : Tendsto (fun x => -eLow L d gI x) atTop (𝓝 0) := by
    simpa using (eLow_tendsto hg d).neg
  have hL := ((Real.continuous_exp.tendsto 0).comp hneg).eventually
    (Metric.ball_mem_nhds (Real.exp 0) he0)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hA.and hL)
  obtain ⟨t0, ht0T, Z, hZc, hZ0, mZ, C, hmC, hEZ⟩ := hstat (max T 1)
  have ht0 : 0 < t0 := by linarith [le_max_right T 1]
  obtain ⟨hAt0, hLt0⟩ := hT t0 (le_trans (le_max_left _ _) ht0T)
  simp only [Function.comp, Real.dist_eq, Real.exp_zero] at hAt0 hLt0
  have hA1 := one_le_Aup (d := d) hg ht0.le
  set A := Aup L d gI t0 with hAdef
  have hAe : A - 1 ≤ e := by rw [abs_lt] at hAt0; linarith
  have hLe : 1 - Real.exp (-eLow L d gI t0) ≤ e := by rw [abs_lt] at hLt0; linarith
  -- Z ≤ 1 and Z ≥ 0
  have hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1 := by
    refine u_le_one hd Z fun r hr => ?_
    rw [hZ0 r hr]; exact hu1 _ (div_nonneg hr hgI0.le) _ ht0.le
  -- the sandwich
  have hlow := sandwich_lower L d hd sol Z hZc hg ht0 zero_le_one le_rfl (fun y hy => by
    rw [one_mul, hZ0 _ (mul_nonneg hgI0.le hy), mul_div_cancel_left₀ _ hgI0.ne'])
  have hup := sandwich_upper L d hd sol Z hZc hg ht0 (Aup_nonneg d t0)
    (Aup_spec hg hint d ht0.le) (fun y hy => by
      rw [hZ0 _ (mul_nonneg hgI0.le hy), mul_div_cancel_left₀ _ hgI0.ne']
      have := sol.nonneg y hy t0 ht0.le
      nlinarith)
  -- constants
  set B := t0 + 2 * gI * tail L gI t0 with hB
  have hB0 : 0 ≤ B := by have := tail_nonneg hg ht0.le; positivity
  have hσlo : ∀ t ≥ t0, t - B ≤ sig L gI t0 t := fun t ht => by
    have := sig_ge hg ht0.le ht; have := tail_nonneg hg ht0.le; nlinarith
  have hσhi : ∀ t ≥ t0, sig L gI t0 t ≤ t + B := fun t ht => by
    have := sig_le hg hint ht0.le ht; linarith
  obtain ⟨K, hK⟩ : ∃ K, ∀ z ≥ K, W.Phi2 z < e :=
    eventually_atTop.1 (W.lim_pos.eventually (gt_mem_nhds he0))
  obtain ⟨δ, hδ, hΦ⟩ := Metric.uniformContinuous_iff.1 (Phi2_uniformContinuous W) e he0
  set D := 2 * B + |C| + |K| with hD
  have hgap : Tendsto (fun t => (gI - L.g t) * (2 * t + D)) atTop (𝓝 0) := by
    have h1 := (gap_mul_t_tendsto hg hint).const_mul 2
    have h2 := ((tendsto_const_nhds (x := gI)).sub hg).mul_const D
    have h3 := h1.add h2
    simp only [mul_zero, sub_self, zero_mul, add_zero] at h3
    refine h3.congr fun t => ?_
    ring
  have hσt := sig_tendsto (gI := gI) hg ht0.le
  refine ⟨fun t => mZ (sig L gI t0 t), C + (2 * B + ((d : ℝ) + 2) / 2 * Real.log 2), ?_, ?_⟩
  · -- the shift is within O(1) of r₀(t)
    filter_upwards [hσt.eventually hmC, eventually_ge_atTop (max t0 (2 * B + 1))] with t h1 h2
    have ht0' : t0 ≤ t := le_trans (le_max_left _ _) h2
    have h3 := r0_sub_le d hB0 (hσlo t ht0') (hσhi t ht0') (le_trans (le_max_right _ _) h2)
    calc |mZ (sig L gI t0 t) - r0 d t|
        ≤ |mZ (sig L gI t0 t) - r0 d (sig L gI t0 t)| + |r0 d (sig L gI t0 t) - r0 d t| :=
          abs_sub_le _ _ _
      _ ≤ C + (2 * B + ((d : ℝ) + 2) / 2 * Real.log 2) := by linarith
  · -- the profile error is eventually ≤ ε
    filter_upwards [hσt.eventually hmC, hσt.eventually (hEZ.eventually (ge_mem_nhds he0)),
      hσt.eventually (eventually_ge_atTop 1), hgap.eventually (gt_mem_nhds hδ),
      eventually_gt_atTop t0] with t hmCt hEt hσ1 hgapt htt0
    have ht : 0 ≤ t := ht0.le.trans htt0.le
    set σ := sig L gI t0 t with hσdef
    set m := mZ σ with hm
    have hgt := L.g_pos t ht
    have hg1 := L.one_le_g ht
    have hgle := SatSpeed.g_le_lim L hg ht
    have hσ0 : 0 ≤ σ := by linarith
    -- m + K ≤ 2t + D
    have hmK : m + K ≤ 2 * t + D := by
      have h1 := (abs_le.1 hmCt).2
      have hlog : 0 ≤ Real.log σ := Real.log_nonneg hσ1
      have hr0 : r0 d σ ≤ 2 * σ := by
        unfold r0; have : 0 ≤ ((d : ℝ) + 2) / 2 * Real.log σ := by positivity
        linarith
      have := hσhi t htt0.le
      rw [hD]; linarith [le_abs_self C, le_abs_self K]
    have hE1 := Ef_le_one (d := d) hg ht0.le htt0.le
    have hEl := Ef_ge hg hint d ht0.le htt0.le
    refine supErr_le W fun x hx => ?_
    set y := x / L.g t with hy
    have hy0 : 0 ≤ y := div_nonneg hx hgt.le
    set xt := gI * y with hxt
    have hxt0 : 0 ≤ xt := mul_nonneg hgI0.le hy0
    set zv := Z.uHat xt σ with hzv
    have hz0 : 0 ≤ zv := Z.nonneg _ hxt0 _ hσ0
    have hz1 : zv ≤ 1 := hZ1 _ hxt0 _ hσ0
    set E := Ef L d gI t0 t with hEdef
    have hl := hlow y hy0 t htt0
    have hu := hup y hy0 t htt0
    rw [one_mul] at hl
    -- (1) |û - zv| ≤ e
    have hpf : physField L sol.uHat x t = sol.uHat y t := rfl
    have h1 : |sol.uHat y t - zv| ≤ e := by
      have hA0' : (0 : ℝ) ≤ A := by linarith
      have ha : (1 - E) * zv ≤ (1 - E) * 1 := mul_le_mul_of_nonneg_left hz1 (by linarith)
      have hb : zv - E * zv = (1 - E) * zv := by ring
      have hc : (A * E) * zv ≤ (A * 1) * zv :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 hA0') hz0
      have hd : (A - 1) * zv ≤ (A - 1) * 1 := mul_le_mul_of_nonneg_left hz1 (by linarith)
      have hf : A * 1 * zv - zv = (A - 1) * zv := by ring
      rw [abs_le]; constructor
      · linarith
      · linarith
    -- (2) |zv - Φ(xt - m)| ≤ e
    have h2 : |zv - W.Phi2 (xt - m)| ≤ e := by
      have := err_le (L := L1) (uHat := Z.uHat) (M := 1) W Z.nonneg hZ1 hσ0 m hxt0
      rw [physField_L1] at this
      linarith
    -- (3) |Φ(xt - m) - Φ(x - m)| ≤ e
    have hxx : x ≤ xt := by
      rw [hxt, hy, mul_div_assoc', le_div_iff₀ hgt]
      rw [mul_comm gI x]; exact mul_le_mul_of_nonneg_left hgle hx
    have h3 : |W.Phi2 (xt - m) - W.Phi2 (x - m)| ≤ e := by
      by_cases hc : K ≤ x - m
      · have ha := hK (xt - m) (by linarith)
        have hb := hK (x - m) hc
        have := Phi2_pos W (xt - m)
        have := Phi2_pos W (x - m)
        rw [abs_le]; constructor <;> linarith
      · push Not at hc
        have hdiff : xt - x = (gI - L.g t) * y := by
          rw [hxt, hy]; field_simp
        have hyx : y ≤ x := div_le_self hx hg1
        have hgap0 : 0 ≤ gI - L.g t := by linarith
        have hd1 : xt - x ≤ (gI - L.g t) * (2 * t + D) := by
          rw [hdiff]
          calc (gI - L.g t) * y ≤ (gI - L.g t) * x := mul_le_mul_of_nonneg_left hyx hgap0
            _ ≤ (gI - L.g t) * (2 * t + D) := mul_le_mul_of_nonneg_left (by linarith) hgap0
        have hdist : dist (xt - m) (x - m) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        exact (hΦ hdist).le.trans_eq' (by rw [Real.dist_eq])
    rw [hpf]
    calc |sol.uHat y t - W.Phi2 (x - m)|
        ≤ |sol.uHat y t - zv| + |zv - W.Phi2 (xt - m)| + |W.Phi2 (xt - m) - W.Phi2 (x - m)| := by
          have := abs_sub_le (sol.uHat y t) zv (W.Phi2 (x - m))
          have := abs_sub_le zv (W.Phi2 (xt - m)) (W.Phi2 (x - m))
          linarith
      _ ≤ ε := by linarith

/-- **Conditional closure of `fkpp_sat_radial_d` from the static core.**  The Deep.lean
statement verbatim, with one extra hypothesis `hstat` about the STATIC radial Fisher–KPP
equation (existence of the static solution from û(·/g_∞, t₀) for arbitrarily large t₀, and its
convergence to the critical wave with log-delay (d+2)/2). -/
theorem fkpp_sat_radial_d_of_static (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0))
    (hstat : ∀ T : ℝ, ∃ t0 ≥ T, ∃ Z : FKPPSol L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gInf) t0) ∧ StaticCore d W Z) :
    CoherenceC2StarAt L sol.uHat W (fun t => xFront L sol.uHat t (1 / 2)) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L sol.uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C) ∧
    (∀ θ₁ θ₂ z₁ z₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → W.Phi2 z₁ = θ₁ → W.Phi2 z₂ = θ₂ →
      Tendsto (fun t => widthX L sol.uHat t θ₁ θ₂) atTop (𝓝 (z₁ - z₂))) :=
  sat_radial_of_approxCore L d sol W
    (approxCore_of_static L d hd sol init hM0 W hg hint hstat)

end GrowingHost.SatRadial

/-
  GrowingHost/SatSpeed.lean

  Proof of `fkpp_saturating_speed_1d` (`Deep.lean`, rev3 Theorem (sat-speed), Lagrangian part)
  as `GrowingHost.fkpp_saturating_speed_1d_proof`, statement copied verbatim.

  Plan (rev3 tex:1148-1154).
  * Upper bound: the heat-kernel bound `fkpp_heat_upper_1d_proof` gives û(y,t) < θ for
    y > y_up(t) = y₀ + √(4 s(t)(G(t) + ln(M₀/(2θ)))); with s(t)/t → g∞⁻², G(t)/t → 1 this is
    y_up(t)/t → 2/g∞, and it bounds the θ-level set.
  * Stage A: û(y,t) ≥ e^{-Mt} e^{G(t)} K₀(y, P(t)) > 0 with K₀ the explicit Neumann heat solution from
    η₀ 1_{[0,y_*]} (comparison by `radial_max_principle`), hence û(·,T₀) ≥ m₀ > 0 on [0, 2R].
  * Stage B: the moving Dirichlet sub-solution δ e^{-λz} cos(πz/(2R)), z = y - Y(t),
    Y(t) = R + 2λ(s(t) - s(T₀)), compared on the moving interval by `fkpp_moving_lower`.
  * Stage C: the stationary sub-solution B(t - t₁) cos(π(y - y_c)/R) on [y_c - R/2, y_c + R/2],
    B the logistic solution of B' = rB - B², lifts û above θ a fixed time T₁ after the bump passes.
  * Hence θ ≤ û(Y(t - T₁), t) with Y(t - T₁) ≥ (2ν/g∞) t - C for every ν < 1 (λ = ν g∞).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MovingMP
import GrowingHost.HeatUpper

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace GrowingHost.SatSpeed
open HeatUpper MovingMP

/-! ### Clock lemmas -/

lemma s_sub (L : GrowthLaw) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    L.s b - L.s a = ∫ τ in a..b, (L.g τ)⁻¹ ^ 2 := by
  have hi : ∀ c ≥ 0, IntervalIntegrable (fun τ => (L.g τ)⁻¹ ^ 2) volume 0 c := fun c hc =>
    ((gInvSq_cont L).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hc
  unfold GrowthLaw.s
  exact intervalIntegral.integral_interval_sub_left (hi b (ha.trans hab)) (hi a ha)

lemma g_le_lim (L : GrowthLaw) {gInf : ℝ} (hg : Tendsto L.g atTop (𝓝 gInf)) {t : ℝ}
    (ht : 0 ≤ t) : L.g t ≤ gInf := by
  refine ge_of_tendsto hg ?_
  filter_upwards [eventually_ge_atTop t] with τ hτ
  exact L.g_monotoneOn ht (ht.trans hτ) hτ

lemma s_sub_ge (L : GrowthLaw) {gInf : ℝ} (hg : Tendsto L.g atTop (𝓝 gInf)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : (b - a) * (gInf⁻¹ ^ 2) ≤ L.s b - L.s a := by
  rw [s_sub L ha hab]
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume) (c := gInf⁻¹ ^ 2))
    (((gInvSq_cont L).mono (Icc_subset_Ici_iff hab |>.mpr ha)).intervalIntegrable_of_Icc hab)
    (fun τ hτ => by
      have h0 : 0 ≤ τ := ha.trans hτ.1
      have hp := L.g_pos τ h0
      have hle := g_le_lim L hg h0
      exact pow_le_pow_left₀ (inv_nonneg.2 (hp.le.trans hle)) (inv_anti₀ hp hle) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

lemma s_sub_le (L : GrowthLaw) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    L.s b - L.s a ≤ (b - a) * ((L.g a)⁻¹ ^ 2) := by
  rw [s_sub L ha hab]
  have h := intervalIntegral.integral_mono_on hab
    (((gInvSq_cont L).mono (Icc_subset_Ici_iff hab |>.mpr ha)).intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const (μ := volume) (c := (L.g a)⁻¹ ^ 2))
    (fun τ hτ => by
      have h0 : 0 ≤ τ := ha.trans hτ.1
      have hp := L.g_pos a ha
      have hle := L.g_monotoneOn ha h0 hτ.1
      exact pow_le_pow_left₀ (by have := L.g_pos τ h0; positivity) (inv_anti₀ hp hle) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

lemma s_mono (L : GrowthLaw) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : L.s a ≤ L.s b := by
  rw [← sub_nonneg, s_sub L ha hab]
  exact intervalIntegral.integral_nonneg hab (fun τ _ => by positivity)

/-! ### Stage A: a positive lower bound at a positive time -/

lemma K0_pos {M0 y0 y p : ℝ} (hM0 : 0 < M0) (hy0 : 0 < y0) (hp : 0 < p) :
    0 < K0 M0 y0 y p := by
  have hsm : StrictMono Phi := strictMono_of_hasDerivAt_pos hasDerivAt_Phi (fun x => exp_pos _)
  unfold K0
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  refine mul_pos (by positivity) (sub_pos.2 (hsm ?_))
  nlinarith

theorem stageA (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0)) :
    ∃ M > 0, ∀ y ≥ 0, ∀ t > 0,
      Real.exp (-M * t) * (Real.exp (L.G t) * K0 init.η0 init.yStar y (P L t)) ≤ sol.uHat y t := by
  obtain ⟨Mb, hMb, hbdd⟩ := sol.bdd
  set M := max Mb 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMb' : Mb ≤ M := le_max_left _ _
  have hη := init.hη0
  have hys := init.hyStar
  set η0 := init.η0
  set ys := init.yStar
  have he : ∀ t, HasDerivAt (fun τ => Real.exp (-M * τ)) (Real.exp (-M * t) * (-M)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (-M)).exp
    simpa using this
  have hec : ContinuousOn (fun q : ℝ × ℝ => Real.exp (-M * q.2)) (Ici 0 ×ˢ Ioi 0) :=
    contOn_time fun t _ => (he t).continuousAt
  have hUeq : ∀ y, ∀ t > 0, U L η0 ys y t = Real.exp (L.G t) * K0 η0 ys y (P L t) := by
    intro y t ht; simp [U, not_le.2 ht]
  have hmp := radial_max_principle (d := 1) one_pos (fun t => (L.g t)⁻¹ ^ 2)
    (A := 1) (K := 1) (B := η0)
    (fun t ht => L.diffCoef_mem ht.le)
    (fun y t => Real.exp (-M * t) * U L η0 ys y t - sol.uHat y t)
    (fun y t => Real.exp (-M * t) * (-M) * U L η0 ys y t + Real.exp (-M * t) * Ut L η0 ys y t
      - sol.uHat_t y t)
    (fun y t => Real.exp (-M * t) * Uy L η0 ys y t - sol.uHat_y y t)
    (fun y t => Real.exp (-M * t) * Uyy L η0 ys y t - sol.uHat_yy y t)
    (fun y hy t ht => by
      have h1 := sol.nonneg y hy t ht.le
      rw [hUeq y t ht]
      have hK := K0_le (y0 := ys) hη.le y (P L t)
      have hK0 := K0_nonneg hη.le hys.le (y := y) (P_pos L ht).le
      have hG := G_le_self L ht.le
      have hE : Real.exp (-M * t) * Real.exp (L.G t) ≤ 1 := by
        rw [← Real.exp_add]; apply Real.exp_le_one_iff.2; nlinarith
      have : Real.exp (-M * t) * (Real.exp (L.G t) * K0 η0 ys y (P L t)) ≤ η0 := by
        rw [← mul_assoc]
        calc _ ≤ 1 * K0 η0 ys y (P L t) := mul_le_mul_of_nonneg_right hE hK0
          _ ≤ η0 := by linarith
      linarith)
    ((hec.mul (contOn_U L _ _)).sub sol.cont)
    ((((hec.mul continuousOn_const).mul (contOn_U L _ _)).add (hec.mul (contOn_Ut L _ _))).sub
      sol.cont_t)
    ((hec.mul (contOn_Uy L _ _)).sub sol.cont_y)
    ((hec.mul (contOn_Uyy L _ _)).sub sol.cont_yy)
    (fun y hy t ht => ((he t).mul (hasDerivAt_U_t L _ _ y ht)).sub (sol.hasDeriv_t y hy t ht))
    (fun y hy t ht => (((hasDerivAt_U_y L _ _ ht).const_mul _).hasDerivWithinAt).sub
      (sol.hasDeriv_y y hy t ht))
    (fun y hy t ht => ((hasDerivAt_Uy_y L _ _ y t).const_mul _).sub (sol.hasDeriv_yy y hy t ht))
    (fun t ht => by simp only [sol.neumann t ht, Uy_zero, mul_zero, sub_self])
    (fun y hy t ht hw => by
      have hpde := sol.pde y hy t ht
      simp only [Nat.cast_one, sub_self, zero_div, zero_mul, add_zero, one_mul] at hpde ⊢
      have hγ := L.gamma_nonneg ht.le
      have hu0 := sol.nonneg y hy.le t ht.le
      have huM : sol.uHat y t ≤ M := (hbdd y hy.le t ht.le).trans hMb'
      rw [hpde]
      simp only [Ut]
      rw [← hUeq y t ht]
      have k1 := mul_nonneg hγ hw.le
      have k2 := mul_nonneg (by linarith : (0:ℝ) ≤ M) hw.le
      have k3 := mul_nonneg hu0 (by linarith : 0 ≤ M - sol.uHat y t)
      linear_combination k1 + k2 + k3)
    (by
      intro R hR
      have hbase := hinit_of_initialTrace (trace_U L hη.le hys) sol.trace (contOn_U L _ _)
        sol.cont (fun y hy => by
          rw [U_zero]
          split_ifs with h
          · exact init.lower y hy h
          · exact sol.nonneg y hy 0 le_rfl) R hR
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
      · exact Eventually.of_forall fun t =>
          setIntegral_nonneg measurableSet_Icc (fun y _ => le_max_right _ _)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hcU : ContinuousOn (fun y => U L η0 ys y t) (Icc 0 R) :=
          (MaxPrinciple.slice (contOn_U L η0 ys) ht).mono Icc_subset_Ici_self
        have hcu : ContinuousOn (fun y => sol.uHat y t) (Icc 0 R) :=
          (MaxPrinciple.slice sol.cont ht).mono Icc_subset_Ici_self
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc (fun y hy => ?_)
        · have h1 : ContinuousOn (fun y => Real.exp (-M * t) * U L η0 ys y t - sol.uHat y t)
              (Icc 0 R) := (continuousOn_const.mul hcU).sub hcu
          exact (ContinuousOn.sup h1 continuousOn_const).integrableOn_compact isCompact_Icc
        · have h1 : ContinuousOn (fun y => U L η0 ys y t - sol.uHat y t) (Icc 0 R) := hcU.sub hcu
          exact (ContinuousOn.sup h1 continuousOn_const).integrableOn_compact isCompact_Icc
        · have hU0 := U_nonneg L hη.le hys.le (y := y) ht
          have hE : Real.exp (-M * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          have : Real.exp (-M * t) * U L η0 ys y t ≤ U L η0 ys y t := by
            calc _ ≤ 1 * U L η0 ys y t := mul_le_mul_of_nonneg_right hE hU0
              _ = _ := one_mul _
          exact max_le_max (by linarith) le_rfl)
  refine ⟨M, by linarith, fun y hy t ht => ?_⟩
  have h := hmp y hy t ht
  rw [hUeq y t ht] at h
  linarith

theorem stageA_interval (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0)) {T0 Y : ℝ} (hT0 : 0 < T0) (hY : 0 ≤ Y) :
    ∃ m0 > 0, ∀ y ∈ Icc 0 Y, m0 ≤ sol.uHat y T0 := by
  obtain ⟨M, _, hA⟩ := stageA L sol init
  set f : ℝ → ℝ := fun y =>
    Real.exp (-M * T0) * (Real.exp (L.G T0) * K0 init.η0 init.yStar y (P L T0))
  have hfc : ContinuousOn f (Icc 0 Y) :=
    (continuous_const.mul (continuous_const.mul ((continuous_K0 init.η0 init.yStar).comp
      (continuous_id.prodMk continuous_const)))).continuousOn
  obtain ⟨ym, hym, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hY⟩ hfc
  refine ⟨f ym, ?_, fun y hy => (hmin hy).trans (hA y hy.1 T0 hT0)⟩
  have := K0_pos (y := ym) init.hη0 init.hyStar (P_pos L hT0)
  simp only [f]; positivity


/-! ### Stage B: the moving Dirichlet sub-solution -/

/-- φ(z) = δ e^{-λz} cos(kz). -/
def phiB (δ lam k z : ℝ) : ℝ := δ * Real.exp (-lam * z) * Real.cos (k * z)
/-- φ'(z). -/
def phiB' (δ lam k z : ℝ) : ℝ :=
  δ * Real.exp (-lam * z) * (-lam * Real.cos (k * z) - k * Real.sin (k * z))
/-- φ''(z). -/
def phiB'' (δ lam k z : ℝ) : ℝ :=
  δ * Real.exp (-lam * z) * ((lam ^ 2 - k ^ 2) * Real.cos (k * z) + 2 * lam * k * Real.sin (k * z))

lemma hasDerivAt_expneg (lam z : ℝ) :
    HasDerivAt (fun z => Real.exp (-lam * z)) (Real.exp (-lam * z) * (-lam)) z := by
  have := ((hasDerivAt_id z).const_mul (-lam)).exp; simpa using this

lemma hasDerivAt_cosk (k z : ℝ) :
    HasDerivAt (fun z => Real.cos (k * z)) (-Real.sin (k * z) * k) z := by
  have := ((hasDerivAt_id z).const_mul k).cos; simpa using this

lemma hasDerivAt_sink (k z : ℝ) :
    HasDerivAt (fun z => Real.sin (k * z)) (Real.cos (k * z) * k) z := by
  have := ((hasDerivAt_id z).const_mul k).sin; simpa using this

lemma hasDerivAt_phiB (δ lam k z : ℝ) : HasDerivAt (phiB δ lam k) (phiB' δ lam k z) z := by
  have := ((hasDerivAt_expneg lam z).const_mul δ).mul (hasDerivAt_cosk k z)
  refine HasDerivAt.congr_deriv (f := fun z => δ * Real.exp (-lam * z) * Real.cos (k * z))
    this ?_
  unfold phiB'; ring

lemma hasDerivAt_phiB' (δ lam k z : ℝ) : HasDerivAt (phiB' δ lam k) (phiB'' δ lam k z) z := by
  have h4 : HasDerivAt (fun z => -lam * Real.cos (k * z) - k * Real.sin (k * z))
      (-lam * (-Real.sin (k * z) * k) - k * (Real.cos (k * z) * k)) z :=
    ((hasDerivAt_cosk k z).const_mul (-lam)).sub ((hasDerivAt_sink k z).const_mul k)
  have := ((hasDerivAt_expneg lam z).const_mul δ).mul h4
  refine HasDerivAt.congr_deriv (f := fun z => δ * Real.exp (-lam * z) *
    (-lam * Real.cos (k * z) - k * Real.sin (k * z))) this ?_
  unfold phiB''; ring

lemma continuous_phiB (δ lam k : ℝ) : Continuous (phiB δ lam k) := by
  unfold phiB; fun_prop

lemma cos_half_pi_div {R : ℝ} (hR : 0 < R) : Real.cos (π / (2 * R) * R) = 0 := by
  rw [show π / (2 * R) * R = π / 2 by field_simp]; exact Real.cos_pi_div_two

lemma cos_neg_half_pi_div {R : ℝ} (hR : 0 < R) : Real.cos (π / (2 * R) * -R) = 0 := by
  rw [mul_neg, Real.cos_neg]; exact cos_half_pi_div hR

lemma phiB_le {δ lam k R z : ℝ} (hδ : 0 ≤ δ) (hlam : 0 ≤ lam) (hz : -R ≤ z) :
    phiB δ lam k z ≤ δ * Real.exp (lam * R) := by
  unfold phiB
  have h1 : Real.exp (-lam * z) ≤ Real.exp (lam * R) := Real.exp_le_exp.2 (by nlinarith)
  have h2 := Real.cos_le_one (k * z)
  have h3 : 0 ≤ δ * Real.exp (-lam * z) := by positivity
  calc δ * Real.exp (-lam * z) * Real.cos (k * z) ≤ δ * Real.exp (-lam * z) * 1 :=
        mul_le_mul_of_nonneg_left h2 h3
    _ ≤ δ * Real.exp (lam * R) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hδ

lemma phiB_ge {δ lam R z : ℝ} (hδ : 0 ≤ δ) (hlam : 0 ≤ lam) (hR : 0 < R) (hz : |z| ≤ R / 2) :
    δ * Real.exp (-lam * (R / 2)) / 2 ≤ phiB δ lam (π / (2 * R)) z := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have h1 : Real.exp (-lam * (R / 2)) ≤ Real.exp (-lam * z) := Real.exp_le_exp.2 (by nlinarith)
  have hk : 0 ≤ π / (2 * R) := by positivity
  have hkz : (π / (2 * R) * z) ^ 2 ≤ 1 := by
    have h3 : |π / (2 * R) * z| ≤ π / 4 := by
      rw [abs_mul, abs_of_nonneg hk]
      calc π / (2 * R) * |z| ≤ π / (2 * R) * (R / 2) := mul_le_mul_of_nonneg_left hz hk
        _ = π / 4 := by field_simp; ring
    have h4 : π / 4 ≤ 1 := by linarith [Real.pi_le_four]
    have h5 := abs_nonneg (π / (2 * R) * z)
    rw [← sq_abs]; nlinarith
  have h2 : 1 / 2 ≤ Real.cos (π / (2 * R) * z) := by
    have := Real.one_sub_sq_div_two_le_cos (x := π / (2 * R) * z); linarith
  unfold phiB
  have h0 : 0 ≤ δ * Real.exp (-lam * (R / 2)) := by positivity
  calc δ * Real.exp (-lam * (R / 2)) / 2 = δ * Real.exp (-lam * (R / 2)) * (1 / 2) := by ring
    _ ≤ δ * Real.exp (-lam * z) * Real.cos (π / (2 * R) * z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hδ) h2 (by norm_num) (by positivity)

lemma contOn_s_pos (L : GrowthLaw) {T0 T : ℝ} (hT0 : 0 < T0) : ContinuousOn L.s (Icc T0 T) :=
  fun _ ht => (L.hasDerivAt_s (hT0.trans_le ht.1)).continuousAt.continuousWithinAt

/-- The position of the moving sub-solution: Y(t) = R + 2λ (s(t) - s(T₀)). -/
def ysB (L : GrowthLaw) (R lam T0 t : ℝ) : ℝ := R + 2 * lam * (L.s t - L.s T0)

lemma hasDerivAt_ysB (L : GrowthLaw) (R lam T0 : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ysB L R lam T0) (2 * lam * (L.g t)⁻¹ ^ 2) t := by
  have := (((L.hasDerivAt_s ht).sub_const (L.s T0)).const_mul (2 * lam)).const_add R
  exact this

lemma ysB_ge (L : GrowthLaw) {R lam T0 t : ℝ} (hT0 : 0 ≤ T0) (hlam : 0 ≤ lam) (ht : T0 ≤ t) :
    R ≤ ysB L R lam T0 t := by
  have := s_mono L hT0 ht
  unfold ysB; nlinarith

theorem stageB (L : GrowthLaw) (sol : FKPPSol L 1) {T0 lam R δ : ℝ} (hT0 : 0 < T0)
    (hlam : 0 < lam) (hR : 0 < R) (hδ : 0 < δ)
    (hbr : ∀ t ≥ T0,
      (lam ^ 2 + (π / (2 * R)) ^ 2) * (L.g t)⁻¹ ^ 2 - (1 - L.gamma t) + δ * Real.exp (lam * R) ≤ 0)
    (hstart : ∀ y ∈ Icc 0 (2 * R), δ * Real.exp (lam * R) ≤ sol.uHat y T0) :
    ∀ t ≥ T0, ∀ y ∈ Icc (ysB L R lam T0 t - R) (ysB L R lam T0 t + R),
      phiB δ lam (π / (2 * R)) (y - ysB L R lam T0 t) ≤ sol.uHat y t := by
  intro T hT
  set k := π / (2 * R) with hk
  set Y := ysB L R lam T0 with hYdef
  have hYc : ContinuousOn Y (Icc T0 T) :=
    continuousOn_const.add (continuousOn_const.mul ((contOn_s_pos L hT0).sub continuousOn_const))
  have hYge : ∀ t ≥ T0, R ≤ Y t := fun t ht => ysB_ge L hT0.le hlam.le ht
  have hYT0 : Y T0 = R := by simp [hYdef, ysB]
  have hmp := fkpp_moving_lower L sol hT0 hT (α := fun t => Y t - R) (β := fun t => Y t + R)
    (fun t _ => by linarith) (hYc.sub continuousOn_const) (hYc.add continuousOn_const)
    (fun t ht => by have := hYge t ht.1; linarith)
    (V := fun y t => phiB δ lam k (y - Y t))
    (Vt := fun y t => phiB' δ lam k (y - Y t) * -(2 * lam * (L.g t)⁻¹ ^ 2))
    (Vy := fun y t => phiB' δ lam k (y - Y t))
    (Vyy := fun y t => phiB'' δ lam k (y - Y t))
    ((continuous_phiB δ lam k).comp_continuousOn
      (continuous_fst.continuousOn.sub (hYc.comp continuous_snd.continuousOn
        (fun p hp => hp.1))))
    (fun t ht y _ => by
      have h1 : HasDerivAt (fun τ => y - Y τ) (-(2 * lam * (L.g t)⁻¹ ^ 2)) t :=
        (hasDerivAt_ysB L R lam T0 (hT0.trans ht.1)).const_sub y
      exact (hasDerivAt_phiB δ lam k (y - Y t)).comp t h1)
    (fun t _ y _ => by
      have h1 : HasDerivAt (fun r => r - Y t) 1 y := (hasDerivAt_id' y).sub_const (Y t)
      have := (hasDerivAt_phiB δ lam k (y - Y t)).comp y h1
      rw [mul_one] at this; exact this)
    (fun t _ y _ => by
      have h1 : HasDerivAt (fun r => r - Y t) 1 y := (hasDerivAt_id' y).sub_const (Y t)
      have := (hasDerivAt_phiB' δ lam k (y - Y t)).comp y h1
      rw [mul_one] at this; exact this)
    (fun t ht y hy hV => by
      set z := y - Y t with hz
      have hφ := phiB_le (k := k) hδ.le hlam.le (show -R ≤ z by linarith [hy.1])
      have hb := hbr t ht.1.le
      have k1 : phiB δ lam k z *
          ((lam ^ 2 + k ^ 2) * (L.g t)⁻¹ ^ 2 - (1 - L.gamma t) + phiB δ lam k z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hV.le (by linarith)
      have e : phiB' δ lam k z * -(2 * lam * (L.g t)⁻¹ ^ 2) -
          ((L.g t)⁻¹ ^ 2 * phiB'' δ lam k z + (1 - L.gamma t) * phiB δ lam k z -
            phiB δ lam k z ^ 2) =
          phiB δ lam k z *
            ((lam ^ 2 + k ^ 2) * (L.g t)⁻¹ ^ 2 - (1 - L.gamma t) + phiB δ lam k z) := by
        unfold phiB phiB' phiB''; ring
      linarith)
    (fun t _ => by
      show phiB δ lam k (Y t - R - Y t) ≤ 0
      rw [show Y t - R - Y t = -R by ring]
      simp only [phiB, hk, cos_neg_half_pi_div hR, mul_zero, le_refl])
    (fun t _ => by
      show phiB δ lam k (Y t + R - Y t) ≤ 0
      rw [show Y t + R - Y t = R by ring]
      simp only [phiB, hk, cos_half_pi_div hR, mul_zero, le_refl])
    (fun y hy => by
      rw [hYT0] at hy
      have h1 := phiB_le (k := k) hδ.le hlam.le (show -R ≤ y - Y T0 by rw [hYT0]; linarith [hy.1])
      have h2 := hstart y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      show phiB δ lam k (y - Y T0) ≤ sol.uHat y T0
      linarith)
  intro y hy
  exact hmp T ⟨hT, le_rfl⟩ y hy

/-! ### Stage C: the stationary Dirichlet sub-solution with logistic amplitude -/

/-- The logistic solution B(τ) = r / (1 + D e^{-rτ}) of B' = rB - B², B(0) = r / (1 + D). -/
def Blog (r D τ : ℝ) : ℝ := r / (1 + D * Real.exp (-r * τ))

lemma Blog_den_pos {r D : ℝ} (hD : 0 ≤ D) (τ : ℝ) : 0 < 1 + D * Real.exp (-r * τ) := by
  positivity

lemma hasDerivAt_Blog {r D : ℝ} (hD : 0 ≤ D) (τ : ℝ) :
    HasDerivAt (Blog r D) (r * Blog r D τ - Blog r D τ ^ 2) τ := by
  have h : HasDerivAt (fun τ => 1 + D * Real.exp (-r * τ)) (D * (Real.exp (-r * τ) * (-r))) τ :=
    ((hasDerivAt_expneg r τ).const_mul D).const_add 1
  have hne := (Blog_den_pos (r := r) hD τ).ne'
  refine HasDerivAt.congr_deriv (f := fun τ => r / (1 + D * Real.exp (-r * τ)))
    ((hasDerivAt_const τ r).div h hne) ?_
  unfold Blog
  field_simp
  ring

lemma continuous_Blog {r D : ℝ} (hD : 0 ≤ D) : Continuous (Blog r D) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_Blog hD τ).continuousAt

lemma Blog_pos {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (τ : ℝ) : 0 < Blog r D τ :=
  div_pos hr (Blog_den_pos hD τ)

theorem stageC (L : GrowthLaw) (sol : FKPPSol L 1) {t1 T1 yc ρ r D : ℝ} (ht1 : 0 < t1)
    (hT1 : 0 ≤ T1) (hρ : 0 < ρ) (hyc : ρ ≤ yc) (hr : 0 < r) (hD : 0 ≤ D)
    (hrate : ∀ t ≥ t1, r ≤ 1 - L.gamma t - (π / (2 * ρ)) ^ 2)
    (hinit : ∀ y ∈ Icc (yc - ρ) (yc + ρ), Blog r D 0 ≤ sol.uHat y t1) :
    Blog r D T1 ≤ sol.uHat yc (t1 + T1) := by
  set κ := π / (2 * ρ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hmp := fkpp_moving_lower L sol ht1 (by linarith : t1 ≤ t1 + T1)
    (α := fun _ => yc - ρ) (β := fun _ => yc + ρ)
    (fun t _ => by linarith) continuousOn_const continuousOn_const
    (fun t _ => by linarith)
    (V := fun y t => Blog r D (t - t1) * Real.cos (κ * (y - yc)))
    (Vt := fun y t => (r * Blog r D (t - t1) - Blog r D (t - t1) ^ 2) * Real.cos (κ * (y - yc)))
    (Vy := fun y t => Blog r D (t - t1) * (-Real.sin (κ * (y - yc)) * κ))
    (Vyy := fun y t => Blog r D (t - t1) * (-(Real.cos (κ * (y - yc)) * κ) * κ))
    (((continuous_Blog hD).comp (continuous_snd.sub continuous_const)).mul
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_fst.sub continuous_const)))).continuousOn
    (fun t _ y _ => by
      have h1 : HasDerivAt (fun τ => τ - t1) 1 t := (hasDerivAt_id' t).sub_const t1
      have h2 := (hasDerivAt_Blog (r := r) hD (t - t1)).comp t h1
      rw [mul_one] at h2
      exact h2.mul_const _)
    (fun t _ y _ => by
      have h1 : HasDerivAt (fun r => κ * (r - yc)) κ y := by
        simpa using ((hasDerivAt_id' y).sub_const yc).const_mul κ
      exact (h1.cos).const_mul _)
    (fun t _ y _ => by
      have h1 : HasDerivAt (fun r => κ * (r - yc)) κ y := by
        simpa using ((hasDerivAt_id' y).sub_const yc).const_mul κ
      exact (((h1.sin).neg).mul_const κ).const_mul _)
    (fun t ht y _ hV => by
      have ht0 : 0 ≤ t := (ht1.trans ht.1).le
      set b := Blog r D (t - t1) with hb
      set φ := Real.cos (κ * (y - yc)) with hφ
      have hb0 : 0 < b := Blog_pos hr hD _
      have hφ0 : 0 < φ := by
        by_contra h; push Not at h
        have := mul_nonpos_of_nonneg_of_nonpos hb0.le h
        linarith
      have hφ1 : φ ≤ 1 := Real.cos_le_one _
      obtain ⟨ha0, ha1⟩ := L.diffCoef_mem ht0
      have hak : (L.g t)⁻¹ ^ 2 * κ ^ 2 ≤ κ ^ 2 := by
        have := sq_nonneg κ
        nlinarith
      have hrt := hrate t ht.1.le
      have k1 : 0 ≤ b * φ * (1 - L.gamma t - (L.g t)⁻¹ ^ 2 * κ ^ 2 - r) :=
        mul_nonneg (mul_nonneg hb0.le hφ0.le) (by linarith)
      have k2 : 0 ≤ b ^ 2 * φ * (1 - φ) :=
        mul_nonneg (mul_nonneg (sq_nonneg b) hφ0.le) (by linarith)
      have e : (L.g t)⁻¹ ^ 2 * (b * (-(φ * κ) * κ)) + (1 - L.gamma t) * (b * φ) - (b * φ) ^ 2 -
          (r * b - b ^ 2) * φ =
          b * φ * (1 - L.gamma t - (L.g t)⁻¹ ^ 2 * κ ^ 2 - r) + b ^ 2 * φ * (1 - φ) := by ring
      linarith)
    (fun t _ => by
      show Blog r D (t - t1) * Real.cos (κ * (yc - ρ - yc)) ≤ 0
      rw [show yc - ρ - yc = -ρ by ring, hκ, cos_neg_half_pi_div hρ, mul_zero])
    (fun t _ => by
      show Blog r D (t - t1) * Real.cos (κ * (yc + ρ - yc)) ≤ 0
      rw [show yc + ρ - yc = ρ by ring, hκ, cos_half_pi_div hρ, mul_zero])
    (fun y hy => by
      show Blog r D (t1 - t1) * Real.cos (κ * (y - yc)) ≤ sol.uHat y t1
      rw [sub_self]
      have h1 := hinit y hy
      have h2 := Real.cos_le_one (κ * (y - yc))
      have h3 := (Blog_pos hr hD 0).le
      nlinarith)
  have := hmp (t1 + T1) ⟨by linarith, le_rfl⟩ yc ⟨by linarith, by linarith⟩
  simpa using this

/-! ### Clock asymptotics: s(t)/t → g∞⁻², G(t)/t → 1 -/

lemma s_div_tendsto (L : GrowthLaw) {gInf : ℝ} (hgInf : 1 ≤ gInf)
    (hg : Tendsto L.g atTop (𝓝 gInf)) :
    Tendsto (fun t => L.s t / t) atTop (𝓝 (gInf⁻¹ ^ 2)) := by
  have hgpos : 0 < gInf := by linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h := s_sub_ge L hg le_rfl ht.le
    rw [L.s_zero, sub_zero, sub_zero] at h
    rw [lt_div_iff₀ ht]
    nlinarith
  · intro b hb
    have hgi : Tendsto (fun t => (L.g t)⁻¹ ^ 2) atTop (𝓝 (gInf⁻¹ ^ 2)) :=
      (hg.inv₀ hgpos.ne').pow 2
    obtain ⟨T, hT0, hTg⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hgi.eventually (gt_mem_nhds (show gInf⁻¹ ^ 2 < (gInf⁻¹ ^ 2 + b) / 2 by linarith)))).exists
    have hTdiv : Tendsto (fun t => T / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0,
      hTdiv.eventually (gt_mem_nhds (show 0 < (b - gInf⁻¹ ^ 2) / 2 by linarith))]
      with t htT ht hsmall
    have h1 := s_sub_le L hT0 htT
    have h2 := s_le_self L hT0
    have h3 : T < (b - gInf⁻¹ ^ 2) / 2 * t := (div_lt_iff₀ ht).1 hsmall
    have h4 : 0 ≤ T * (L.g T)⁻¹ ^ 2 := by have := L.g_pos T hT0; positivity
    rw [div_lt_iff₀ ht]
    nlinarith

lemma G_div_tendsto (L : GrowthLaw) {gInf : ℝ} (hg : Tendsto L.g atTop (𝓝 gInf)) :
    Tendsto (fun t => L.G t / t) atTop (𝓝 1) := by
  have hlog : Tendsto (fun t => Real.log (L.g t) / t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := Real.log gInf)).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_nonneg (Real.log_nonneg (L.one_le_g ht.le)) ht.le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (L.g_pos t ht.le) (g_le_lim L hg ht.le)) ht.le
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hlog
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [L.G_eq]; field_simp

lemma Yup_tendsto (L : GrowthLaw) {gInf : ℝ} (hgInf : 1 ≤ gInf)
    (hg : Tendsto L.g atTop (𝓝 gInf)) (y0 c : ℝ) :
    Tendsto (fun t => (y0 + Real.sqrt (4 * L.s t * (L.G t + c))) / t) atTop (𝓝 (2 / gInf)) := by
  have hgpos : 0 < gInf := by linarith
  have h1 : Tendsto (fun t => 4 * (L.s t / t) * (L.G t / t + c / t)) atTop
      (𝓝 (4 * gInf⁻¹ ^ 2 * (1 + 0))) :=
    ((s_div_tendsto L hgInf hg).const_mul 4).mul
      ((G_div_tendsto L hg).add (tendsto_const_nhds.div_atTop tendsto_id))
  have h2 := h1.sqrt
  have hval : Real.sqrt (4 * gInf⁻¹ ^ 2 * (1 + 0)) = 2 / gInf := by
    rw [show 4 * gInf⁻¹ ^ 2 * (1 + 0) = (2 / gInf) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have h3 : Tendsto (fun t => y0 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h4 := h3.add h2
  rw [zero_add, hval] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [add_div, show 4 * (L.s t / t) * (L.G t / t + c / t) = 4 * L.s t * (L.G t + c) / t ^ 2 by
    field_simp, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le]

/-! ### The lower spreading bound -/

/-- For every ν ∈ (0, 1) the θ-level set eventually reaches (2ν/g∞) t - C. -/
theorem lower_spread (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hγ : Tendsto L.gamma atTop (𝓝 0))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∃ C T : ℝ, ∀ t ≥ T, ∃ y, 0 ≤ y ∧ θ ≤ sol.uHat y t ∧ 2 * ν / gInf * t - C ≤ y := by
  have hgpos : 0 < gInf := by linarith
  set lam := ν * gInf with hlamdef
  have hlam : 0 < lam := by positivity
  set η := (1 - ν ^ 2) / 4 with hηdef
  have hη : 0 < η := by rw [hηdef]; nlinarith
  set r := (1 + θ) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  set ζ := (1 - r) / 2 with hζdef
  have hζ : 0 < ζ := by rw [hζdef, hrdef]; linarith
  set m := min η ζ with hmdef
  have hm : 0 < m := lt_min hη hζ
  have hmη : m ≤ η := min_le_left _ _
  have hmζ : m ≤ ζ := min_le_right _ _
  set R := π / Real.sqrt m with hRdef
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hR : 0 < R := div_pos Real.pi_pos hsm
  have hπR : (π / R) ^ 2 = m := by
    rw [hRdef, show π / (π / Real.sqrt m) = Real.sqrt m by field_simp, Real.sq_sqrt hm.le]
  have hk2 : (π / (2 * R)) ^ 2 ≤ η := by
    have : (π / (2 * R)) ^ 2 = (π / R) ^ 2 / 4 := by field_simp; ring
    rw [this, hπR]; linarith
  have hκ2 : (π / (2 * (R / 2))) ^ 2 ≤ ζ := by
    rw [show 2 * (R / 2) = R by ring, hπR]; exact hmζ
  -- choice of T₀
  have hgl : Tendsto (fun t => lam ^ 2 * (L.g t)⁻¹ ^ 2) atTop (𝓝 (lam ^ 2 * gInf⁻¹ ^ 2)) :=
    ((hg.inv₀ hgpos.ne').pow 2).const_mul _
  have hlg : lam ^ 2 * gInf⁻¹ ^ 2 = ν ^ 2 := by rw [hlamdef]; field_simp
  rw [hlg] at hgl
  obtain ⟨T0', hT0'⟩ := Filter.eventually_atTop.1
    ((hγ.eventually (gt_mem_nhds hm)).and (hgl.eventually (gt_mem_nhds
      (show ν ^ 2 < ν ^ 2 + η by linarith))))
  set T0 := max T0' 1 with hT0def
  have hT0 : 0 < T0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT0prop : ∀ t ≥ T0, L.gamma t < m ∧ lam ^ 2 * (L.g t)⁻¹ ^ 2 < ν ^ 2 + η :=
    fun t ht => hT0' t ((le_max_left _ _).trans ht)
  -- Stage A
  obtain ⟨m0, hm0, hA⟩ := stageA_interval L sol init hT0 (Y := 2 * R) (by positivity)
  -- Stage B
  set δ := min η m0 / Real.exp (lam * R) with hδdef
  have hδe : δ * Real.exp (lam * R) = min η m0 := by
    rw [hδdef]; field_simp
  have hδ : 0 < δ := div_pos (lt_min hη hm0) (Real.exp_pos _)
  have hB := stageB L sol hT0 hlam hR hδ (fun t ht => by
      obtain ⟨hγt, hlt⟩ := hT0prop t ht
      obtain ⟨ha0, ha1⟩ := L.diffCoef_mem (hT0.le.trans ht)
      have hk0 : 0 ≤ (π / (2 * R)) ^ 2 := sq_nonneg _
      have hka : (π / (2 * R)) ^ 2 * (L.g t)⁻¹ ^ 2 ≤ (π / (2 * R)) ^ 2 := by nlinarith
      have hmin : min η m0 ≤ η := min_le_left _ _
      rw [hδe]
      nlinarith)
    (fun y hy => by rw [hδe]; exact (min_le_right _ _).trans (hA y hy))
  -- Stage C parameters
  set c0 := δ * Real.exp (-lam * (R / 2)) / 2 with hc0def
  have hc0 : 0 < c0 := by positivity
  set c1 := min c0 (r / 2) with hc1def
  have hc1 : 0 < c1 := lt_min hc0 (by linarith)
  have hc1r : c1 ≤ r / 2 := min_le_right _ _
  set D := r / c1 - 1 with hDdef
  have hD : 0 ≤ D := by
    rw [hDdef, sub_nonneg, le_div_iff₀ hc1]; linarith
  have hB0 : Blog r D 0 = c1 := by
    rw [Blog, hDdef]; simp only [mul_zero, Real.exp_zero, mul_one]
    rw [add_sub_cancel, div_div_eq_mul_div]; field_simp
  have hrθ : 0 < r / θ - 1 := by
    rw [sub_pos, lt_div_iff₀ hθ0]; rw [hrdef]; linarith
  have hexp : Tendsto (fun τ => D * Real.exp (-r * τ)) atTop (𝓝 (D * 0)) :=
    (tendsto_exp_neg_mul_atTop hr).const_mul D
  rw [mul_zero] at hexp
  obtain ⟨T1, hT1, hT1e⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hexp.eventually (gt_mem_nhds hrθ))).exists
  have hBT1 : θ ≤ Blog r D T1 := by
    rw [Blog, le_div_iff₀ (Blog_den_pos hD T1)]
    have := (lt_div_iff₀ hθ0).1 (show 1 + D * Real.exp (-r * T1) < r / θ by linarith)
    linarith
  -- conclusion
  refine ⟨2 * ν / gInf * (T1 + T0), T0 + T1, fun t ht => ?_⟩
  set t1 := t - T1 with ht1def
  have ht1 : T0 ≤ t1 := by rw [ht1def]; linarith
  set yc := ysB L R lam T0 t1 with hycdef
  have hycR : R ≤ yc := ysB_ge L hT0.le hlam.le ht1
  have hC := stageC L sol (t1 := t1) (T1 := T1) (yc := yc) (ρ := R / 2) (r := r) (D := D)
    (hT0.trans_le ht1) hT1 (by positivity) (by linarith) hr hD
    (fun τ hτ => by
      have := (hT0prop τ (ht1.trans hτ)).1
      rw [hζdef] at hκ2 hmζ
      linarith)
    (fun y hy => by
      rw [hB0]
      have hy' : y ∈ Icc (ysB L R lam T0 t1 - R) (ysB L R lam T0 t1 + R) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1 := hB t1 ht1 y hy'
      have h2 := phiB_ge (z := y - yc) hδ.le hlam.le hR
        (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have h3 : c1 ≤ c0 := min_le_left _ _
      linarith)
  rw [show t1 + T1 = t by rw [ht1def]; ring] at hC
  refine ⟨yc, by linarith, hBT1.trans hC, ?_⟩
  have hs := s_sub_ge L hg hT0.le ht1
  have e : 2 * lam * ((t1 - T0) * gInf⁻¹ ^ 2) = 2 * ν / gInf * (t - T1 - T0) := by
    rw [hlamdef, ht1def]; field_simp
  have hyc : yc = R + 2 * lam * (L.s t1 - L.s T0) := rfl
  have h2 : 2 * lam * ((t1 - T0) * gInf⁻¹ ^ 2) ≤ 2 * lam * (L.s t1 - L.s T0) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have e2 : 2 * ν / gInf * t - 2 * ν / gInf * (T1 + T0) = 2 * ν / gInf * (t - T1 - T0) := by ring
  linarith

end GrowingHost.SatSpeed

namespace GrowingHost

open SatSpeed

/-- **rev3 Theorem (sat-speed), Lagrangian part**: proof of `fkpp_saturating_speed_1d`
(statement copied verbatim from `Deep.lean`). -/
theorem fkpp_saturating_speed_1d_proof (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hγ : Tendsto L.gamma atTop (𝓝 0))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => yFront sol.uHat t θ / t) atTop (𝓝 (2 / gInf)) := by
  have hgpos : 0 < gInf := by linarith
  have hup := (fkpp_heat_upper_1d_proof L sol init hθ0).2
  set Yup : ℝ → ℝ := fun t =>
    init.y0 + Real.sqrt (4 * L.s t * (L.G t + Real.log (init.M0 / (2 * θ)))) with hYupdef
  have hbound : ∀ t > 0, ∀ y ∈ {y : ℝ | 0 ≤ y ∧ θ ≤ sol.uHat y t}, y ≤ Yup t := by
    intro t ht y hy
    by_contra h
    push Not at h
    have := hup t ht y h
    linarith [hy.2]
  have hbdd : ∀ t > 0, BddAbove {y : ℝ | 0 ≤ y ∧ θ ≤ sol.uHat y t} := fun t ht =>
    ⟨Yup t, hbound t ht⟩
  have hlow : ∀ a < 2 / gInf, ∀ᶠ t in atTop, ∃ y, 0 ≤ y ∧ θ ≤ sol.uHat y t ∧ a * t < y := by
    intro a ha
    set M := max (a * gInf / 2) 0 with hMdef
    have haM : a * gInf < 2 := by rwa [lt_div_iff₀ hgpos] at ha
    have hM1 : M < 1 := max_lt (by linarith) (by norm_num)
    have hM0 : 0 ≤ M := le_max_right _ _
    set ν := (1 + M) / 2 with hνdef
    have hν0 : 0 < ν := by rw [hνdef]; linarith
    have hν1 : ν < 1 := by rw [hνdef]; linarith
    have hνa : a < 2 * ν / gInf := by
      rw [lt_div_iff₀ hgpos]
      have := le_max_left (a * gInf / 2) 0
      rw [hνdef]; linarith
    obtain ⟨C, T, hCT⟩ := lower_spread L sol init hgInf hg hγ hθ0 hθ1 hν0 hν1
    have hd : 0 < 2 * ν / gInf - a := by linarith
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (C / (2 * ν / gInf - a))]
      with t hT ht
    obtain ⟨y, hy0, hyθ, hyC⟩ := hCT t hT
    refine ⟨y, hy0, hyθ, ?_⟩
    have h2 : C < (2 * ν / gInf - a) * t := by rwa [div_lt_iff₀ hd, mul_comm] at ht
    have e : (2 * ν / gInf - a) * t = 2 * ν / gInf * t - a * t := by ring
    linarith
  have hlow0 := hlow 0 (by positivity)
  refine ⟨?_, ?_⟩
  · filter_upwards [hlow0, eventually_gt_atTop 0] with t ⟨y, hy0, hyθ, _⟩ ht
    exact ⟨⟨y, hy0, hyθ⟩, hbdd t ht⟩
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hlow a ha, eventually_gt_atTop 0] with t ⟨y, hy0, hyθ, hya⟩ ht
      have hle : y ≤ yFront sol.uHat t θ := le_csSup (hbdd t ht) ⟨hy0, hyθ⟩
      rw [lt_div_iff₀ ht]
      linarith
    · intro b hb
      have hY := Yup_tendsto L hgInf hg init.y0 (Real.log (init.M0 / (2 * θ)))
      filter_upwards [hY.eventually (gt_mem_nhds hb), hlow0, eventually_gt_atTop 0]
        with t h1 ⟨y, hy0, hyθ, _⟩ ht
      have hle : yFront sol.uHat t θ ≤ Yup t := csSup_le ⟨y, hy0, hyθ⟩ (hbound t ht)
      calc yFront sol.uHat t θ / t ≤ Yup t / t := div_le_div_of_nonneg_right hle ht.le
        _ < b := h1

end GrowingHost

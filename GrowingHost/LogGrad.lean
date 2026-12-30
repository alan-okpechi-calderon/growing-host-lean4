/-
  GrowingHost/LogGrad.lean

  Proof of `fkpp_log_gradient_bound` (Deep.lean [7/15]): rev4 Corollary (width)(b),
  eq:asymp-width (tex:462-487), via Theorem (loggrad) (tex:454-459).

  Ingredients.
  * `LogGrad.loggrad_finite` (LogGradMP.lean): û(y₁,t) e^{(y₁² - y₂²)/(4 s(t))} ≤ û(y₂,t) for
    0 ≤ y₁ ≤ y₂, t > 0 (integrated log-gradient bound, two-point maximum principle).
  * Front well-definedness: `fkpp_spreading_d_proof` (d = 1, s_∞ < ∞ regime) or
    `fkpp_saturating_speed_1d_proof` (saturating regime), applied to θ₁ and θ₂.
  * Upper front bound: `fkpp_heat_upper_1d_proof`: y_f(t; θ₁) ≤ y₀ + √(4 s (G + ln(M₀/(2θ₁)))).
  Integrating between the fronts (corollary (a)): ln(θ₂/θ₁) ≤ (y_f(θ₁)² - y_f(θ₂)²)/(4 s), and
  λ_eff W_x = √(G/s) (y_f(θ₁) - y_f(θ₂)); since y_f(θ₁) + y_f(θ₂) ≤ 2 y_f(θ₁) ≤ (2 + o(1)) √(4 s G),
  the liminf bound follows.  `hmono0` is not used: monotonicity of the datum is needed only for
  the LOWER half 0 ≤ -∂_y ln û of Theorem (loggrad), which the width bound does not use.
  `hγSup`, `hγ`, `hregime` enter only through the cited spreading theorems.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.LogGradMP
import GrowingHost.Spreading
import GrowingHost.SatSpeed
import GrowingHost.HeatUpper

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.LogGrad

/-- The upper-front ratio tends to 1:
(y₀ + √(4 s (G + c))) / (2 s √(G / s)) → 1 when G → ∞. -/
lemma ratio_tendsto (L : GrowthLaw) (y0 c : ℝ) (hG : Tendsto L.G atTop atTop) :
    Tendsto (fun t => (y0 + Real.sqrt (4 * L.s t * (L.G t + c))) /
      (2 * L.s t * Real.sqrt (L.G t / L.s t))) atTop (𝓝 1) := by
  have hs1 : 0 < L.s 1 := BernoulliComp.s_pos L one_pos
  set r : ℝ → ℝ := fun t => y0 / (2 * (Real.sqrt (L.s t) * Real.sqrt (L.G t))) +
    Real.sqrt (1 + c / L.G t) with hr
  have heq : ∀ᶠ t in atTop, r t = (y0 + Real.sqrt (4 * L.s t * (L.G t + c))) /
      (2 * L.s t * Real.sqrt (L.G t / L.s t)) := by
    filter_upwards [eventually_ge_atTop 1, hG.eventually_gt_atTop 0,
      hG.eventually_gt_atTop (-c)] with t ht1 hGp hGc
    have hs : 0 < L.s t := BernoulliComp.s_pos L (by linarith)
    simp only [hr]
    generalize L.s t = S at hs ⊢
    generalize L.G t = Gt at hGp hGc ⊢
    obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ S = a ^ 2 :=
      ⟨Real.sqrt S, Real.sqrt_pos.2 hs, (Real.sq_sqrt hs.le).symm⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ Gt = b ^ 2 :=
      ⟨Real.sqrt Gt, Real.sqrt_pos.2 hGp, (Real.sq_sqrt hGp.le).symm⟩
    have hd : 0 < b ^ 2 + c := by linarith
    have e1 : Real.sqrt (a ^ 2) = a := Real.sqrt_sq ha.le
    have e2 : Real.sqrt (b ^ 2) = b := Real.sqrt_sq hb.le
    have e3 : Real.sqrt (b ^ 2 / a ^ 2) = b / a := by
      rw [Real.sqrt_div (sq_nonneg b), e1, e2]
    have e4 : Real.sqrt (4 * a ^ 2 * (b ^ 2 + c)) = 2 * a * Real.sqrt (b ^ 2 + c) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), e1,
        show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have e5 : Real.sqrt (1 + c / b ^ 2) = Real.sqrt (b ^ 2 + c) / b := by
      have : 1 + c / b ^ 2 = (b ^ 2 + c) / b ^ 2 := by field_simp
      rw [this, Real.sqrt_div hd.le, e2]
    rw [e1, e2, e3, e4, e5]
    field_simp
  refine Tendsto.congr' heq ?_
  have h1 : Tendsto (fun t => y0 / (2 * (Real.sqrt (L.s t) * Real.sqrt (L.G t)))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hsq : Tendsto (fun t => 2 * (Real.sqrt (L.s 1) * Real.sqrt (L.G t))) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp hG).const_mul_atTop (Real.sqrt_pos.2 hs1)).const_mul_atTop
        two_pos
    refine tendsto_atTop_mono' atTop ?_ hsq
    filter_upwards [eventually_ge_atTop 1] with t ht
    have : Real.sqrt (L.s 1) ≤ Real.sqrt (L.s t) :=
      Real.sqrt_le_sqrt (SatSpeed.s_mono L zero_le_one ht)
    have := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg (L.G t))
    linarith
  have h2 : Tendsto (fun t => Real.sqrt (1 + c / L.G t)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun t => 1 + c / L.G t) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hG)
    rw [add_zero] at h3
    have := (Real.continuous_sqrt.tendsto 1).comp h3
    rwa [Real.sqrt_one] at this
  have := h1.add h2
  rwa [zero_add] at this

end GrowingHost.LogGrad

namespace GrowingHost

open LogGrad

/-- **rev4 Corollary (width)(b), eq:asymp-width (tex:470-487), via Theorem (loggrad)**: proof of
`fkpp_log_gradient_bound` (statement copied verbatim from `Deep.lean`). -/
theorem fkpp_log_gradient_bound_proof (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    (hmono0 : AntitoneOn (fun y => sol.uHat y 0) (Ici 0))
    (hregime : (∃ sInf : ℝ, Tendsto L.s atTop (𝓝 sInf)) ∨
      (∃ gInf : ℝ, Tendsto L.g atTop (𝓝 gInf) ∧ Tendsto L.gamma atTop (𝓝 0)))
    (hG : Tendsto L.G atTop atTop)
    {γSup : ℝ} (hγSup : γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ12 : θ₁ < θ₂) (hθ₂ : θ₂ < 1 - γSup) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ₁ ∧ FrontWellDefined sol.uHat t θ₂) ∧
    ∀ ε > 0, ∀ᶠ t in atTop,
      Real.log (θ₂ / θ₁) - ε ≤ lamEff L t * widthX L sol.uHat t θ₁ θ₂ := by
  -- (1) both fronts are eventually well defined (cited spreading theorems)
  have hFWD : ∀ θ, 0 < θ → θ < 1 - γSup → ∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ := by
    intro θ h0 h1
    rcases hregime with ⟨sInf, hs⟩ | ⟨gInf, hg, hγ0⟩
    · exact (fkpp_spreading_d_proof L 1 one_pos sol init hs (by simpa using hγSup) hγ h0
        (by simpa using h1)).1
    · have hγS : 0 ≤ γSup := by
        obtain ⟨t, h1, h2⟩ := (hγ.and (eventually_ge_atTop 0)).exists
        exact (L.gamma_nonneg h2).trans h1
      have hgInf : 1 ≤ gInf :=
        ge_of_tendsto hg (eventually_atTop.2 ⟨0, fun t ht => L.one_le_g ht⟩)
      exact (fkpp_saturating_speed_1d_proof L sol init hgInf hg hγ0 h0 (by linarith)).1
  have hF1 := hFWD θ₁ hθ₁ (by linarith)
  have hF2 := hFWD θ₂ (hθ₁.trans hθ12) hθ₂
  refine ⟨hF1.and hF2, ?_⟩
  intro ε hε
  -- (2) the upper front bound
  set c := Real.log (init.M0 / (2 * θ₁)) with hc
  set Yup : ℝ → ℝ := fun t => init.y0 + Real.sqrt (4 * L.s t * (L.G t + c)) with hYup
  have hy0 : 0 < init.y0 := init.hyStar.trans_le init.hy_le
  have hup := (fkpp_heat_upper_1d_proof L sol init hθ₁).2
  set ℓ := Real.log (θ₂ / θ₁) with hℓ
  have hℓpos : 0 < ℓ := Real.log_pos ((one_lt_div hθ₁).2 hθ12)
  -- (3) eventually Yup < κ D with κ = ℓ/(ℓ-ε) (only needed when ε < ℓ)
  have hratio : ∀ᶠ t in atTop, ε < ℓ →
      Yup t / (2 * L.s t * Real.sqrt (L.G t / L.s t)) < ℓ / (ℓ - ε) := by
    by_cases hεℓ : ε < ℓ
    · have hκ : 1 < ℓ / (ℓ - ε) := (one_lt_div (by linarith)).2 (by linarith)
      filter_upwards [(ratio_tendsto L init.y0 c hG).eventually (gt_mem_nhds hκ)] with t ht _
      exact ht
    · exact Eventually.of_forall fun t h => absurd h hεℓ
  filter_upwards [hF1, hF2, hratio, eventually_ge_atTop 1, hG.eventually_gt_atTop 0]
    with t hw1 hw2 hrt ht1 hGp
  have htp : 0 < t := by linarith
  have hs : 0 < L.s t := BernoulliComp.s_pos L htp
  have hg : 0 < L.g t := L.g_pos t htp.le
  set S1 := {y : ℝ | 0 ≤ y ∧ θ₁ ≤ sol.uHat y t} with hS1
  set S2 := {y : ℝ | 0 ≤ y ∧ θ₂ ≤ sol.uHat y t} with hS2
  set y1 := yFront sol.uHat t θ₁ with hy1def
  set y2 := yFront sol.uHat t θ₂ with hy2def
  have hcont : ContinuousOn (fun y => sol.uHat y t) (Ici 0) :=
    sol.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy, htp⟩)
  -- y2 ∈ S2 (closed set)
  have hS2c : IsClosed S2 := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Ici
      (isClosed_Ici (a := θ₂))
    exact this
  have hy2mem : y2 ∈ S2 := hS2c.csSup_mem hw2.1 hw2.2
  have hS21 : S2 ⊆ S1 := fun y hy => ⟨hy.1, hθ12.le.trans hy.2⟩
  have hy21 : y2 ≤ y1 := le_csSup hw1.2 (hS21 hy2mem)
  have hy1mem : y1 ∈ S1 := hS21 hy2mem |> fun h => by
    exact (show y1 ∈ S1 from by
      have hS1c : IsClosed S1 := by
        have := hcont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Ici (a := θ₁))
        exact this
      exact hS1c.csSup_mem hw1.1 hw1.2)
  have hy1nn : 0 ≤ y1 := hy1mem.1
  -- û(y1, t) ≤ θ₁
  have hu1 : sol.uHat y1 t ≤ θ₁ := by
    have hcw : ContinuousWithinAt (fun y => sol.uHat y t) (Ioi y1) y1 :=
      (hcont.continuousWithinAt hy1nn).mono (fun y hy => (hy1nn.trans (le_of_lt hy)))
    refine le_of_tendsto hcw.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y1 < y)
    by_contra hcon
    push Not at hcon
    have : y ≤ y1 := le_csSup hw1.2 ⟨hy1nn.trans hy.le, hcon.le⟩
    linarith
  -- integrated log-gradient bound between the fronts
  have hlg := loggrad_finite L sol htp hy2mem.1 hy21
  have hE := Real.exp_pos ((y2 ^ 2 - y1 ^ 2) / (4 * L.s t))
  have hineq : θ₂ * Real.exp ((y2 ^ 2 - y1 ^ 2) / (4 * L.s t)) ≤ θ₁ := by
    have := mul_le_mul_of_nonneg_right hy2mem.2 hE.le
    linarith
  have hlog : ℓ ≤ (y1 ^ 2 - y2 ^ 2) / (4 * L.s t) := by
    have h1 := Real.log_le_log (mul_pos (hθ₁.trans hθ12) hE) hineq
    rw [Real.log_mul (hθ₁.trans hθ12).ne' hE.ne', Real.log_exp] at h1
    rw [hℓ, Real.log_div (hθ₁.trans hθ12).ne' hθ₁.ne']
    have : (y1 ^ 2 - y2 ^ 2) / (4 * L.s t) = -((y2 ^ 2 - y1 ^ 2) / (4 * L.s t)) := by ring
    linarith
  -- the front bound y1 ≤ Yup t
  have hy1up : y1 ≤ Yup t := by
    refine csSup_le hw1.1 fun y hy => ?_
    by_contra hcon
    push Not at hcon
    have := hup t htp y hcon
    linarith [hy.2]
  -- λ_eff W_x = √(G/s) (y1 - y2)
  have hlw : lamEff L t * widthX L sol.uHat t θ₁ θ₂ = Real.sqrt (L.G t / L.s t) * (y1 - y2) := by
    rw [lamEff, widthX_eq_g_mul_widthY, widthY]
    field_simp
    rfl
  rw [hlw]
  have hW : 0 ≤ y1 - y2 := by linarith
  have hsq : 0 ≤ Real.sqrt (L.G t / L.s t) := Real.sqrt_nonneg _
  by_cases hεℓ : ε < ℓ
  · have hr := hrt hεℓ
    have hsqpos : 0 < Real.sqrt (L.G t / L.s t) := Real.sqrt_pos.2 (div_pos hGp hs)
    have hD : 0 < 2 * L.s t * Real.sqrt (L.G t / L.s t) := by positivity
    have hYle : Yup t < ℓ / (ℓ - ε) * (2 * L.s t * Real.sqrt (L.G t / L.s t)) :=
      (div_lt_iff₀ hD).1 hr
    -- 4 s ℓ ≤ (y1 - y2)(y1 + y2) ≤ 2 (y1 - y2) Yup
    have h1 : 4 * L.s t * ℓ ≤ (y1 - y2) * (y1 + y2) := by
      rw [le_div_iff₀ (by positivity)] at hlog
      nlinarith
    have h2 : (y1 - y2) * (y1 + y2) ≤ (y1 - y2) * (2 * Yup t) :=
      mul_le_mul_of_nonneg_left (by linarith [hy2mem.1]) hW
    have h3 : (y1 - y2) * (2 * Yup t) ≤
        (y1 - y2) * (2 * (ℓ / (ℓ - ε) * (2 * L.s t * Real.sqrt (L.G t / L.s t)))) :=
      mul_le_mul_of_nonneg_left (by linarith) hW
    -- so ℓ (ℓ - ε) ≤ ℓ √(G/s) (y1 - y2)
    have hlε : 0 < ℓ - ε := by linarith
    have h4 : 4 * L.s t * ℓ ≤ 4 * L.s t * (ℓ / (ℓ - ε) * (Real.sqrt (L.G t / L.s t) * (y1 - y2))) := by
      have : (y1 - y2) * (2 * (ℓ / (ℓ - ε) * (2 * L.s t * Real.sqrt (L.G t / L.s t)))) =
          4 * L.s t * (ℓ / (ℓ - ε) * (Real.sqrt (L.G t / L.s t) * (y1 - y2))) := by ring
      linarith
    have h5 : ℓ ≤ ℓ / (ℓ - ε) * (Real.sqrt (L.G t / L.s t) * (y1 - y2)) :=
      le_of_mul_le_mul_left h4 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlε] at h5
    nlinarith
  · push Not at hεℓ
    have := mul_nonneg hsq hW
    linarith

end GrowingHost

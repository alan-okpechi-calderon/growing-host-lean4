/-
  GrowingHost/HeatUpper.lean

  Proof of `fkpp_heat_upper_1d` (`Deep.lean`, rev3 Theorem (unbdd-spread)(a), eq:upper-1d) as
  `GrowingHost.fkpp_heat_upper_1d_proof`, statement copied verbatim.

  Proof.  Φ(x) = ∫₀ˣ e^{-r²} dr (= (√π/2) erf x; Mathlib has no erf).  With p = P(t) = 1/√(4 s(t)),
  K₀(y, p) = (M₀/√π)(Φ((y+y₀)p) - Φ((y-y₀)p)) is the Neumann heat solution on y ≥ 0 from
  M₀ 1_{[0,y₀]} at diffusive time s(t) (even in y, so ∂_y K₀ = 0 at y = 0), and
  U(y, t) = e^{G(t)} K₀(y, P(t)) satisfies U_t = (1 - γ) U + g⁻² U_yy exactly (direct
  differentiation, `hasDerivAt_U_t`).  Then w = û - U satisfies, where w > 0,
  w_t = g⁻² w_yy + w - γ w - û² ≤ g⁻² w_yy + w, and U has L¹_loc initial trace M₀ 1_{[0,y₀]}
  (dominated convergence; `trace_U`), which dominates û(·, 0) (`CompactInitData.upper`), so
  `radial_max_principle` (d = 1) gives û ≤ U for t > 0.  For y ≥ y₀: Φ ≤ √π/2 and the erfc bound
  √π/2 - Φ(x) ≤ (√π/2) e^{-x²} (x ≥ 0; `erfc_le`) give U ≤ (M₀/2) e^{G - (y-y₀)²/(4s)}.  The level-θ
  statement follows algebraically, including the case G + log(M₀/(2θ)) < 0, where Lean's
  `Real.sqrt` of a negative number is 0 and the threshold is y₀ itself.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MaxPrinciple

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace GrowingHost.HeatUpper

/-- Φ(x) = ∫₀ˣ e^{-r²} dr = (√π / 2) erf x. -/
def Phi (x : ℝ) : ℝ := ∫ r in (0:ℝ)..x, Real.exp (-r ^ 2)

lemma continuous_gauss : Continuous fun r : ℝ => Real.exp (-r ^ 2) := by fun_prop

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (Real.exp (-x ^ 2)) x :=
  (continuous_gauss.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

lemma monotone_Phi : Monotone Phi := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_Phi x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_Phi x).deriv]; exact (exp_pos _).le

lemma Phi_neg (x : ℝ) : Phi (-x) = -Phi x := by
  unfold Phi
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun r => Real.exp (-r ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

lemma integrableOn_gauss : IntegrableOn (fun r : ℝ => Real.exp (-r ^ 2)) (Ioi 0) := by
  have h := (integrable_exp_neg_mul_sq (b := 1) one_pos)
  simp only [neg_mul, one_mul] at h
  exact h.integrableOn

lemma integral_gauss_Ioi : ∫ r in Ioi (0:ℝ), Real.exp (-r ^ 2) = Real.sqrt π / 2 := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  exact h

lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 (Real.sqrt π / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id) 0
    integrableOn_gauss tendsto_id
  rw [integral_gauss_Ioi] at h
  exact h

lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 (-(Real.sqrt π / 2))) := by
  have h := (tendsto_Phi_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp only [Function.comp, Phi_neg, neg_neg]

lemma Phi_le (x : ℝ) : Phi x ≤ Real.sqrt π / 2 := monotone_Phi.ge_of_tendsto tendsto_Phi_atTop x

lemma le_Phi (x : ℝ) : -(Real.sqrt π / 2) ≤ Phi x := monotone_Phi.le_of_tendsto tendsto_Phi_atBot x

/-- erfc bound: (√π/2) - Φ(x) ≤ (√π/2) e^{-x²} for x ≥ 0. -/
lemma erfc_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt π / 2 - Phi x ≤ Real.sqrt π / 2 * Real.exp (-x ^ 2) := by
  set c := Real.sqrt π / 2 with hc
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  let f : ℝ → ℝ := fun x => c * Real.exp (-x ^ 2) - c + Phi x
  have hf : ∀ x, HasDerivAt f (Real.exp (-x ^ 2) * (1 - Real.sqrt π * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
      have := ((hasDerivAt_pow 2 x).neg).exp
      refine this.congr_deriv ?_
      simp
    have := ((h1.const_mul c).sub_const c).add (hasDerivAt_Phi x)
    refine this.congr_deriv ?_
    rw [hc]; ring
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hf0 : f 0 = 0 := by simp [f, Phi]
  set x1 := 1 / Real.sqrt π with hx1
  have hx1pos : 0 < x1 := by positivity
  suffices 0 ≤ f x by simp only [f] at this; linarith
  rcases le_total x x1 with hxl | hxl
  · have hmono : MonotoneOn f (Icc 0 x1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x1) hfc.continuousOn
        (fun z _ => (hf z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hf z).deriv]
      refine mul_nonneg (exp_pos _).le ?_
      have : Real.sqrt π * z ≤ Real.sqrt π * x1 := by nlinarith [hz.2]
      have h2 : Real.sqrt π * x1 = 1 := by rw [hx1]; field_simp
      linarith
    have := hmono ⟨le_rfl, hx1pos.le⟩ ⟨hx, hxl⟩ hx
    linarith
  · have hanti : AntitoneOn f (Ici x1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x1) hfc.continuousOn
        (fun z _ => (hf z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Ici] at hz
      rw [(hf z).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
      have : Real.sqrt π * x1 ≤ Real.sqrt π * z := by nlinarith [show x1 < z from hz]
      have h2 : Real.sqrt π * x1 = 1 := by rw [hx1]; field_simp
      linarith
    have hlim : Tendsto f atTop (𝓝 0) := by
      have he : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
      have := ((he.const_mul c).sub_const c).add tendsto_Phi_atTop
      simpa [hc] using this
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop x] with z hz
    exact hanti hxl (hxl.trans hz) hz


/-! ### The Neumann heat kernel solution from M₀ 1_{[0,y₀]}, in the variable p = 1/√(4σ) -/

section Kernel
variable (M0 y0 : ℝ)

/-- K₀(y, p) = (M₀/√π)(Φ((y+y₀)p) - Φ((y-y₀)p)); with p = 1/√(4σ) this is
(M₀/2)[erf((y+y₀)/√(4σ)) - erf((y-y₀)/√(4σ))]. -/
def K0 (y p : ℝ) : ℝ := M0 / Real.sqrt π * (Phi ((y + y0) * p) - Phi ((y - y0) * p))
/-- ∂_y K₀. -/
def K1 (y p : ℝ) : ℝ :=
  M0 / Real.sqrt π * p * (Real.exp (-((y + y0) * p) ^ 2) - Real.exp (-((y - y0) * p) ^ 2))
/-- ∂_yy K₀. -/
def K2 (y p : ℝ) : ℝ :=
  M0 / Real.sqrt π * p * (Real.exp (-((y + y0) * p) ^ 2) * (-(2 * ((y + y0) * p)) * p) -
    Real.exp (-((y - y0) * p) ^ 2) * (-(2 * ((y - y0) * p)) * p))
/-- ∂_p K₀. -/
def K0p (y p : ℝ) : ℝ :=
  M0 / Real.sqrt π * (Real.exp (-((y + y0) * p) ^ 2) * (y + y0) -
    Real.exp (-((y - y0) * p) ^ 2) * (y - y0))

lemma hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
  have := ((hasDerivAt_pow 2 x).neg).exp
  refine this.congr_deriv ?_
  simp

lemma hasDerivAt_K0_y (y p : ℝ) : HasDerivAt (fun r => K0 M0 y0 r p) (K1 M0 y0 y p) y := by
  have ha : HasDerivAt (fun r : ℝ => (r + y0) * p) p y := by
    simpa using ((hasDerivAt_id y).add_const y0).mul_const p
  have hb : HasDerivAt (fun r : ℝ => (r - y0) * p) p y := by
    simpa using ((hasDerivAt_id y).sub_const y0).mul_const p
  have h := (((hasDerivAt_Phi _).comp y ha).sub ((hasDerivAt_Phi _).comp y hb)).const_mul
    (M0 / Real.sqrt π)
  refine h.congr_deriv ?_
  simp only [K1]; ring

lemma hasDerivAt_K1_y (y p : ℝ) : HasDerivAt (fun r => K1 M0 y0 r p) (K2 M0 y0 y p) y := by
  have ha : HasDerivAt (fun r : ℝ => (r + y0) * p) p y := by
    simpa using ((hasDerivAt_id y).add_const y0).mul_const p
  have hb : HasDerivAt (fun r : ℝ => (r - y0) * p) p y := by
    simpa using ((hasDerivAt_id y).sub_const y0).mul_const p
  have h := (((hasDerivAt_gauss _).comp y ha).sub ((hasDerivAt_gauss _).comp y hb)).const_mul
    (M0 / Real.sqrt π * p)
  refine h.congr_deriv ?_
  simp only [K2]; ring

lemma hasDerivAt_K0_p (y p : ℝ) : HasDerivAt (fun q => K0 M0 y0 y q) (K0p M0 y0 y p) p := by
  have ha : HasDerivAt (fun q : ℝ => (y + y0) * q) (y + y0) p := by
    simpa using (hasDerivAt_id p).const_mul (y + y0)
  have hb : HasDerivAt (fun q : ℝ => (y - y0) * q) (y - y0) p := by
    simpa using (hasDerivAt_id p).const_mul (y - y0)
  have h := (((hasDerivAt_Phi _).comp p ha).sub ((hasDerivAt_Phi _).comp p hb)).const_mul
    (M0 / Real.sqrt π)
  refine h.congr_deriv ?_
  simp only [K0p]

lemma K2_eq (y p : ℝ) : K2 M0 y0 y p = -2 * p ^ 3 * K0p M0 y0 y p := by
  simp only [K2, K0p]; ring

lemma K1_zero (p : ℝ) : K1 M0 y0 0 p = 0 := by
  simp only [K1]
  have : ((0 - y0) * p) ^ 2 = ((0 + y0) * p) ^ 2 := by ring
  rw [this, sub_self, mul_zero]

lemma continuous_K0 : Continuous fun q : ℝ × ℝ => K0 M0 y0 q.1 q.2 := by
  unfold K0; have := continuous_Phi; fun_prop
lemma continuous_K0p : Continuous fun q : ℝ × ℝ => K0p M0 y0 q.1 q.2 := by
  unfold K0p; fun_prop
lemma continuous_K1 : Continuous fun q : ℝ × ℝ => K1 M0 y0 q.1 q.2 := by
  unfold K1; fun_prop
lemma continuous_K2 : Continuous fun q : ℝ × ℝ => K2 M0 y0 q.1 q.2 := by
  unfold K2; fun_prop

variable {M0 y0}

lemma K0_nonneg (hM0 : 0 ≤ M0) (hy0 : 0 ≤ y0) {y p : ℝ} (hp : 0 ≤ p) : 0 ≤ K0 M0 y0 y p := by
  unfold K0
  refine mul_nonneg (by positivity) (sub_nonneg.2 (monotone_Phi ?_))
  nlinarith

lemma K0_le (hM0 : 0 ≤ M0) (y p : ℝ) : K0 M0 y0 y p ≤ M0 := by
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  unfold K0
  have h1 := Phi_le ((y + y0) * p)
  have h2 := le_Phi ((y - y0) * p)
  have : M0 / Real.sqrt π * (Phi ((y + y0) * p) - Phi ((y - y0) * p)) ≤
      M0 / Real.sqrt π * Real.sqrt π :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rwa [div_mul_cancel₀ _ hpi.ne'] at this

/-- The erfc bound on K₀ for y ≥ y₀, p ≥ 0. -/
lemma K0_le_gauss (hM0 : 0 ≤ M0) {y p : ℝ} (hy : y0 ≤ y) (hp : 0 ≤ p) :
    K0 M0 y0 y p ≤ M0 / 2 * Real.exp (-((y - y0) * p) ^ 2) := by
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  unfold K0
  have h1 := Phi_le ((y + y0) * p)
  have h2 := erfc_le (x := (y - y0) * p) (mul_nonneg (by linarith) hp)
  have : M0 / Real.sqrt π * (Phi ((y + y0) * p) - Phi ((y - y0) * p)) ≤
      M0 / Real.sqrt π * (Real.sqrt π / 2 * Real.exp (-((y - y0) * p) ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- As p → ∞, K₀(y, p) → M₀ 1_{[0,y₀]}(y) for 0 ≤ y, y ≠ y₀ (y₀ > 0). -/
lemma tendsto_K0 (hy0 : 0 < y0) {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ y0) :
    Tendsto (fun p => K0 M0 y0 y p) atTop (𝓝 (if y ≤ y0 then M0 else 0)) := by
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have ha : Tendsto (fun p : ℝ => Phi ((y + y0) * p)) atTop (𝓝 (Real.sqrt π / 2)) :=
    tendsto_Phi_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : Tendsto (fun p : ℝ => Phi ((y - y0) * p)) atTop (𝓝 (-(Real.sqrt π / 2))) :=
      tendsto_Phi_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have := (ha.sub hb).const_mul (M0 / Real.sqrt π)
    rw [if_pos hlt.le]
    have hv : M0 / Real.sqrt π * (Real.sqrt π / 2 - -(Real.sqrt π / 2)) = M0 := by
      field_simp; ring
    rw [hv] at this
    exact this
  · have hb : Tendsto (fun p : ℝ => Phi ((y - y0) * p)) atTop (𝓝 (Real.sqrt π / 2)) :=
      tendsto_Phi_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
    have := (ha.sub hb).const_mul (M0 / Real.sqrt π)
    rw [if_neg (not_le.2 hgt)]
    simp only [sub_self, mul_zero] at this
    exact this

end Kernel


/-! ### The clocks -/

section Clocks
variable (L : GrowthLaw)

lemma gInvSq_cont : ContinuousOn (fun τ => (L.g τ)⁻¹ ^ 2) (Ici 0) :=
  (L.g_continuousOn.inv₀ (fun τ hτ => (L.g_pos τ hτ).ne')).pow 2

lemma s_pos' {t : ℝ} (ht : 0 < t) : 0 < L.s t := by
  unfold GrowthLaw.s
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((gInvSq_cont L).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    (fun τ hτ => pow_pos (inv_pos.2 (L.g_pos τ hτ.1.le)) 2) ht

lemma s_le_self {t : ℝ} (ht : 0 ≤ t) : L.s t ≤ t := by
  unfold GrowthLaw.s
  have h := intervalIntegral.integral_mono_on ht
    (((gInvSq_cont L).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    (intervalIntegrable_const (μ := volume) (c := (1:ℝ)))
    (fun τ hτ => pow_le_one₀ (inv_nonneg.2 (L.g_pos τ hτ.1).le)
      (inv_le_one_of_one_le₀ (L.one_le_g hτ.1)))
  simpa using h

lemma G_le_self {t : ℝ} (ht : 0 ≤ t) : L.G t ≤ t := by
  rw [L.G_eq]
  have := Real.log_nonneg (L.one_le_g ht)
  linarith

lemma hasDerivAt_G {t : ℝ} (ht : 0 ≤ t) : HasDerivAt L.G (1 - L.gamma t) t := by
  have h := L.hasDerivAt_Gd 1 ht
  simp only [Nat.cast_one, one_mul] at h
  exact h

/-- P(t) = 1/√(4 s(t)). -/
def P (t : ℝ) : ℝ := (Real.sqrt (4 * L.s t))⁻¹

lemma P_pos {t : ℝ} (ht : 0 < t) : 0 < P L t := by
  unfold P; have := s_pos' L ht; positivity

lemma P_sq {t : ℝ} (ht : 0 < t) : P L t ^ 2 = 1 / (4 * L.s t) := by
  unfold P
  have := s_pos' L ht
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

lemma hasDerivAt_P {t : ℝ} (ht : 0 < t) :
    HasDerivAt (P L) (-2 * (L.g t)⁻¹ ^ 2 * P L t ^ 3) t := by
  have hs := s_pos' L ht
  have h4 : 0 < 4 * L.s t := by positivity
  have hS : 0 < Real.sqrt (4 * L.s t) := Real.sqrt_pos.2 h4
  have h1 : HasDerivAt (fun τ => 4 * L.s τ) (4 * (L.g t)⁻¹ ^ 2) t :=
    (L.hasDerivAt_s ht).const_mul 4
  have h2 := h1.sqrt h4.ne'
  have h3 := h2.inv hS.ne'
  refine h3.congr_deriv ?_
  unfold P
  have hsq : Real.sqrt (4 * L.s t) ^ 2 = 4 * L.s t := Real.sq_sqrt h4.le
  field_simp
  ring

lemma continuousAt_P {t : ℝ} (ht : 0 < t) : ContinuousAt (P L) t :=
  (hasDerivAt_P L ht).continuousAt

lemma continuousAt_expG {t : ℝ} (ht : 0 < t) : ContinuousAt (fun τ => Real.exp (L.G τ)) t :=
  (hasDerivAt_G L ht.le).continuousAt.rexp

lemma continuousAt_gInvSq {t : ℝ} (ht : 0 < t) : ContinuousAt (fun τ => (L.g τ)⁻¹ ^ 2) t :=
  (gInvSq_cont L).continuousAt (Ici_mem_nhds ht)

lemma continuousAt_gamma {t : ℝ} (ht : 0 < t) : ContinuousAt L.gamma t := by
  show ContinuousAt (fun τ => L.g' τ / L.g τ) t
  exact ((L.g'_cont.continuousAt (Ici_mem_nhds ht))).div
    (L.g_continuousOn.continuousAt (Ici_mem_nhds ht)) (L.g_pos t ht.le).ne'

lemma tendsto_P : Tendsto (P L) (𝓝[>] 0) atTop := by
  have hs : Tendsto (fun t => Real.sqrt (4 * L.s t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto L.s (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using (s_pos' L ht).le
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using s_le_self L ht.le
      have := ((h0.const_mul 4).sqrt)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.sqrt_pos.2 (by have := s_pos' L ht; positivity)
  exact tendsto_inv_nhdsGT_zero.comp hs

lemma tendsto_expG : Tendsto (fun t => Real.exp (L.G t)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousWithinAt L.G (Ici 0) 0 :=
    (hasDerivAt_G L le_rfl).continuousAt.continuousWithinAt
  have h := (hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).rexp
  have h0 : L.G 0 = 0 := L.Gd_zero 1
  rwa [h0, Real.exp_zero] at h

end Clocks


/-! ### The comparison function U(y,t) = e^{G(t)} Ψ(y, s(t)) -/

section Super
variable (L : GrowthLaw) (M0 y0 : ℝ)

/-- U(y, t) = e^{G(t)} K₀(y, P(t)) for t > 0, and M₀ 1_{[0,y₀]}(y) at t ≤ 0. -/
def U (y t : ℝ) : ℝ :=
  if t ≤ 0 then (if y ≤ y0 then M0 else 0) else Real.exp (L.G t) * K0 M0 y0 y (P L t)
def Uy (y t : ℝ) : ℝ := Real.exp (L.G t) * K1 M0 y0 y (P L t)
def Uyy (y t : ℝ) : ℝ := Real.exp (L.G t) * K2 M0 y0 y (P L t)
def Ut (y t : ℝ) : ℝ :=
  (1 - L.gamma t) * (Real.exp (L.G t) * K0 M0 y0 y (P L t)) + (L.g t)⁻¹ ^ 2 * Uyy L M0 y0 y t

lemma U_pos_t {t : ℝ} (ht : 0 < t) :
    (fun y => U L M0 y0 y t) = fun y => Real.exp (L.G t) * K0 M0 y0 y (P L t) := by
  funext y; simp [U, not_le.2 ht]

lemma U_zero (y : ℝ) : U L M0 y0 y 0 = if y ≤ y0 then M0 else 0 := by simp [U]

lemma contOn_of {F : ℝ → ℝ → ℝ} (hF : Continuous fun q : ℝ × ℝ => F q.1 q.2) {h : ℝ → ℝ}
    (hh : ∀ t > 0, ContinuousAt h t) :
    ContinuousOn (fun q : ℝ × ℝ => F q.1 (h q.2)) (Ici 0 ×ˢ Ioi 0) := by
  intro q hq
  have ht : 0 < q.2 := hq.2
  exact (hF.continuousAt.comp (continuousAt_fst.prodMk ((hh q.2 ht).comp continuousAt_snd))).continuousWithinAt

lemma contOn_time {h : ℝ → ℝ} (hh : ∀ t > 0, ContinuousAt h t) :
    ContinuousOn (fun q : ℝ × ℝ => h q.2) (Ici 0 ×ˢ Ioi 0) := by
  intro q hq
  exact ((hh q.2 hq.2).comp continuousAt_snd).continuousWithinAt

lemma contOn_U0 : ContinuousOn (fun q : ℝ × ℝ => Real.exp (L.G q.2) * K0 M0 y0 q.1 (P L q.2))
    (Ici 0 ×ˢ Ioi 0) :=
  (contOn_time fun _ ht => continuousAt_expG L ht).mul
    (contOn_of (continuous_K0 M0 y0) fun _ ht => continuousAt_P L ht)

lemma contOn_U : ContinuousOn (fun q : ℝ × ℝ => U L M0 y0 q.1 q.2) (Ici 0 ×ˢ Ioi 0) := by
  refine (contOn_U0 L M0 y0).congr fun q hq => ?_
  have ht : 0 < q.2 := hq.2
  simp [U, not_le.2 ht]

lemma contOn_Uy : ContinuousOn (fun q : ℝ × ℝ => Uy L M0 y0 q.1 q.2) (Ici 0 ×ˢ Ioi 0) :=
  (contOn_time fun _ ht => continuousAt_expG L ht).mul
    (contOn_of (continuous_K1 M0 y0) fun _ ht => continuousAt_P L ht)

lemma contOn_Uyy : ContinuousOn (fun q : ℝ × ℝ => Uyy L M0 y0 q.1 q.2) (Ici 0 ×ˢ Ioi 0) :=
  (contOn_time fun _ ht => continuousAt_expG L ht).mul
    (contOn_of (continuous_K2 M0 y0) fun _ ht => continuousAt_P L ht)

lemma contOn_Ut : ContinuousOn (fun q : ℝ × ℝ => Ut L M0 y0 q.1 q.2) (Ici 0 ×ˢ Ioi 0) :=
  (((contOn_time fun _ _ => continuousAt_const).sub
    (contOn_time fun _ ht => continuousAt_gamma L ht)).mul (contOn_U0 L M0 y0)).add
    ((contOn_time fun _ ht => continuousAt_gInvSq L ht).mul (contOn_Uyy L M0 y0))

lemma hasDerivAt_U_t (y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => U L M0 y0 y τ) (Ut L M0 y0 y t) t := by
  have hev : (fun τ => U L M0 y0 y τ) =ᶠ[𝓝 t]
      fun τ => Real.exp (L.G τ) * K0 M0 y0 y (P L τ) := by
    filter_upwards [Ioi_mem_nhds ht] with τ (hτ : 0 < τ)
    simp [U, not_le.2 hτ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hE := (hasDerivAt_G L ht.le).exp
  have hK := (hasDerivAt_K0_p M0 y0 y (P L t)).comp t (hasDerivAt_P L ht)
  refine (hE.mul hK).congr_deriv ?_
  simp only [Ut, Uyy, K2_eq, Function.comp]
  ring

lemma hasDerivAt_U_y {y t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => U L M0 y0 r t) (Uy L M0 y0 y t) y := by
  rw [U_pos_t L M0 y0 ht]
  exact (hasDerivAt_K0_y M0 y0 y (P L t)).const_mul _

lemma hasDerivAt_Uy_y (y t : ℝ) :
    HasDerivAt (fun r => Uy L M0 y0 r t) (Uyy L M0 y0 y t) y :=
  (hasDerivAt_K1_y M0 y0 y (P L t)).const_mul _

lemma Uy_zero (t : ℝ) : Uy L M0 y0 0 t = 0 := by
  simp [Uy, K1_zero]

variable {M0 y0}

lemma U_nonneg (hM0 : 0 ≤ M0) (hy0 : 0 ≤ y0) {y t : ℝ} (ht : 0 < t) : 0 ≤ U L M0 y0 y t := by
  simp only [U, not_le.2 ht, if_false]
  exact mul_nonneg (exp_pos _).le (K0_nonneg hM0 hy0 (P_pos L ht).le)

/-- U has initial trace M₀ 1_{[0,y₀]}. -/
lemma trace_U (hM0 : 0 ≤ M0) (hy0 : 0 < y0) : HasInitialTrace (U L M0 y0) := by
  intro R hR
  have hstep_meas : Measurable fun y : ℝ => if y ≤ y0 then M0 else 0 :=
    Measurable.ite (measurableSet_Iic) measurable_const measurable_const
  have hstep_bd : ∀ y, |(if y ≤ y0 then M0 else 0 : ℝ)| ≤ M0 := fun y => by
    split_ifs <;> simp [abs_of_nonneg hM0, hM0]
  have h0int : IntegrableOn (fun y => U L M0 y0 y 0) (Icc 0 R) := by
    simp only [U_zero]
    refine Integrable.mono' (integrable_const M0) hstep_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hstep_bd y
  refine ⟨h0int, ?_⟩
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Icc (0:ℝ) R)) (l := 𝓝[>] (0:ℝ))
    (F := fun t y => |U L M0 y0 y t - U L M0 y0 y 0|) (f := fun _ => 0)
    (fun _ => Real.exp 1 * M0 + M0) ?_ ?_ ?_ ?_
  · simpa using key
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hc : Continuous fun y => U L M0 y0 y t := by
      rw [U_pos_t L M0 y0 ht]
      exact continuous_const.mul ((continuous_K0 M0 y0).comp
        (continuous_id.prodMk continuous_const))
    exact (hc.aestronglyMeasurable.sub h0int.aestronglyMeasurable).norm
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_abs, U_zero]
    have hU0 := U_nonneg L hM0 hy0.le (y := y) ht.1
    have hU1 : U L M0 y0 y t ≤ Real.exp 1 * M0 := by
      simp only [U, not_le.2 ht.1, if_false]
      have hE : Real.exp (L.G t) ≤ Real.exp 1 :=
        Real.exp_le_exp.2 ((G_le_self L ht.1.le).trans ht.2.le)
      exact mul_le_mul hE (K0_le hM0 _ _) (K0_nonneg hM0 hy0.le (P_pos L ht.1).le)
        (exp_pos _).le
    calc |U L M0 y0 y t - (if y ≤ y0 then M0 else 0)|
        ≤ |U L M0 y0 y t| + |(if y ≤ y0 then M0 else 0 : ℝ)| := abs_sub _ _
      _ ≤ Real.exp 1 * M0 + M0 := by
        rw [abs_of_nonneg hU0]; linarith [hstep_bd y]
  · exact integrable_const _
  · have hne : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) R)), y ≠ y0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y0))
    have hmem : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) R)), y ∈ Icc (0:ℝ) R :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hne, hmem] with y hy hyI
    have hK := (tendsto_K0 (M0 := M0) hy0 hyI.1 hy).comp (tendsto_P L)
    have hprod := (tendsto_expG L).mul hK
    rw [one_mul] at hprod
    have hev : (fun t => Real.exp (L.G t) * K0 M0 y0 y (P L t)) =ᶠ[𝓝[>] 0]
        fun t => U L M0 y0 y t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [U, not_le.2 ht]
    have h2 := ((hprod.congr' hev).sub_const (U L M0 y0 y 0)).abs
    rw [show (if y ≤ y0 then M0 else 0) - U L M0 y0 y 0 = 0 by rw [U_zero]; ring,
      abs_zero] at h2
    exact h2

end Super

end GrowingHost.HeatUpper

namespace GrowingHost

open HeatUpper

/-- **rev3 Theorem (unbdd-spread)(a), 1D erfc bound, eq:upper-1d**: proof of `fkpp_heat_upper_1d`
(statement copied verbatim from `Deep.lean`). -/
theorem fkpp_heat_upper_1d_proof (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0)) {θ : ℝ} (hθ : 0 < θ) :
    (∀ t > 0, ∀ y ≥ init.y0,
      sol.uHat y t ≤ init.M0 / 2 * Real.exp (L.G t - (y - init.y0) ^ 2 / (4 * L.s t))) ∧
    (∀ t > 0, ∀ y > init.y0 + Real.sqrt (4 * L.s t * (L.G t + Real.log (init.M0 / (2 * θ)))),
      sol.uHat y t < θ) := by
  have hM0 : 0 < init.M0 := init.hM0
  have hy0 : 0 < init.y0 := init.hyStar.trans_le init.hy_le
  obtain ⟨Mb, _, hbdd⟩ := sol.bdd
  -- comparison: û ≤ U on [0, ∞) × (0, ∞)
  have hmp := radial_max_principle (d := 1) one_pos (fun t => (L.g t)⁻¹ ^ 2)
    (A := 1) (K := 1) (B := Mb)
    (fun t ht => ⟨by have := L.g_pos t ht.le; positivity,
      pow_le_one₀ (inv_nonneg.2 (L.g_pos t ht.le).le) (inv_le_one_of_one_le₀ (L.one_le_g ht.le))⟩)
    (fun y t => sol.uHat y t - U L init.M0 init.y0 y t)
    (fun y t => sol.uHat_t y t - Ut L init.M0 init.y0 y t)
    (fun y t => sol.uHat_y y t - Uy L init.M0 init.y0 y t)
    (fun y t => sol.uHat_yy y t - Uyy L init.M0 init.y0 y t)
    (fun y hy t ht => by
      have h1 := hbdd y hy t ht.le
      have h2 := U_nonneg L hM0.le hy0.le (y := y) ht
      linarith)
    (sol.cont.sub (contOn_U L _ _)) (sol.cont_t.sub (contOn_Ut L _ _))
    (sol.cont_y.sub (contOn_Uy L _ _)) (sol.cont_yy.sub (contOn_Uyy L _ _))
    (fun y _ t ht => (sol.hasDeriv_t y ‹_› t ht).sub (hasDerivAt_U_t L _ _ y ht))
    (fun y hy t ht => (sol.hasDeriv_y y hy t ht).sub (hasDerivAt_U_y L _ _ ht).hasDerivWithinAt)
    (fun y hy t ht => (sol.hasDeriv_yy y hy t ht).sub (hasDerivAt_Uy_y L _ _ y t))
    (fun t ht => by simp only [sol.neumann t ht, Uy_zero, sub_self])
    (fun y hy t ht hw => by
      have hpde := sol.pde y hy t ht
      simp only [Nat.cast_one, sub_self, zero_div, zero_mul, add_zero, one_mul] at hpde ⊢
      have hU : U L init.M0 init.y0 y t =
          Real.exp (L.G t) * K0 init.M0 init.y0 y (P L t) := by
        simp [U, not_le.2 ht]
      have hγ := L.gamma_nonneg ht.le
      have h1 : 0 ≤ L.gamma t * (sol.uHat y t - U L init.M0 init.y0 y t) :=
        mul_nonneg hγ hw.le
      have h2 := sq_nonneg (sol.uHat y t)
      rw [hpde]
      simp only [Ut]
      rw [← hU]
      nlinarith)
    (hinit_of_initialTrace sol.trace (trace_U L hM0.le hy0) sol.cont (contOn_U L _ _)
      (fun y hy => by rw [U_zero]; exact init.upper y hy))
  have hcmp : ∀ y ≥ 0, ∀ t > 0,
      sol.uHat y t ≤ Real.exp (L.G t) * K0 init.M0 init.y0 y (P L t) := by
    intro y hy t ht
    have h := hmp y hy t ht
    have hU : U L init.M0 init.y0 y t =
        Real.exp (L.G t) * K0 init.M0 init.y0 y (P L t) := by
      simp [U, not_le.2 ht]
    linarith
  -- the erfc bound
  have hfirst : ∀ t > 0, ∀ y ≥ init.y0,
      sol.uHat y t ≤ init.M0 / 2 * Real.exp (L.G t - (y - init.y0) ^ 2 / (4 * L.s t)) := by
    intro t ht y hy
    have h1 := hcmp y (hy0.le.trans hy) t ht
    have h2 := K0_le_gauss hM0.le hy (P_pos L ht).le
    have h3 : Real.exp (L.G t) * K0 init.M0 init.y0 y (P L t) ≤
        Real.exp (L.G t) * (init.M0 / 2 * Real.exp (-((y - init.y0) * P L t) ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    have h4 : ((y - init.y0) * P L t) ^ 2 = (y - init.y0) ^ 2 / (4 * L.s t) := by
      rw [mul_pow, P_sq L ht]; ring
    rw [h4] at h3
    refine h1.trans (h3.trans (le_of_eq ?_))
    rw [Real.exp_sub, Real.exp_neg]; field_simp
  refine ⟨hfirst, ?_⟩
  -- the level-θ threshold
  intro t ht y hy
  have hs := s_pos' L ht
  set X := L.G t + Real.log (init.M0 / (2 * θ)) with hX
  have hsq0 := Real.sqrt_nonneg (4 * L.s t * X)
  have hyy0 : init.y0 ≤ y := by linarith
  have hgt : X < (y - init.y0) ^ 2 / (4 * L.s t) := by
    rw [lt_div_iff₀ (by positivity)]
    rcases le_or_gt 0 X with hX0 | hX0
    · have hlt : Real.sqrt (4 * L.s t * X) < y - init.y0 := by linarith
      have := Real.sq_sqrt (show 0 ≤ 4 * L.s t * X by positivity)
      nlinarith
    · nlinarith [sq_nonneg (y - init.y0)]
  have hb := hfirst t ht y hyy0
  have hexp : Real.exp (L.G t - (y - init.y0) ^ 2 / (4 * L.s t)) <
      Real.exp (-Real.log (init.M0 / (2 * θ))) := Real.exp_lt_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp
  have : init.M0 / 2 * Real.exp (L.G t - (y - init.y0) ^ 2 / (4 * L.s t)) <
      init.M0 / 2 * (init.M0 / (2 * θ))⁻¹ := mul_lt_mul_of_pos_left hexp (by positivity)
  have hθ' : init.M0 / 2 * (init.M0 / (2 * θ))⁻¹ = θ := by field_simp
  linarith

end GrowingHost

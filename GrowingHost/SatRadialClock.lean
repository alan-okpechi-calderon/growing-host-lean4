/-
  GrowingHost/SatRadialClock.lean

  Clock estimates under integrable saturation g(t) ↑ g_∞, ∫₀^∞ (g_∞ - g) < ∞
  (rev4 Theorem (sat-radial) hypotheses, tex:383-389 and Step 1, tex:1159-1163):

  * `tail L gI t₀ = ∫_{t₀}^∞ (g_∞ - g)` is ≥ 0 and → 0;
  * `clock_upper`: g_∞² (s(b) - s(a)) - (b - a) ≤ 2 g_∞ · tail(a)   (0 ≤ a ≤ b),
    i.e. τ(t) - t = g_∞² s(t) - t stays bounded (rev4: τ(t) = t + C_g + o(1));
  * `gap_mul_t_tendsto`: (g_∞ - g(t)) t → 0 (rev4 tex:387, "(g_∞ - g(t)) t → 0");
  * `eE_ge`: the exponent of the sandwich factor E(t) (`SatRadialSandwich`) satisfies
    eE(t) ≥ -eLow(t₀) := -(2 g_∞ tail(t₀) + d (ln g_∞ - ln g(t₀))) for t ≥ t₀, and eLow(t₀) → 0;
  * `Aup`: the constant A(t₀) = (g_∞/g(t₀))² e^{eLow(t₀)} → 1 satisfies the hypothesis of
    `sandwich_upper`: A(t₀) E(t) ≥ g_∞²/g(t)² for t ≥ t₀.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatRadialSandwich

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatRadial

/-- The tail ∫_{t₀}^∞ (g_∞ - g). -/
def tail (L : GrowthLaw) (gI t0 : ℝ) : ℝ := ∫ t in Ioi t0, (gI - L.g t)

variable {L : GrowthLaw} {gI : ℝ}

lemma tail_nonneg (hg : Tendsto L.g atTop (𝓝 gI)) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    0 ≤ tail L gI t0 :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    sub_nonneg.2 (SatSpeed.g_le_lim L hg (ht0.trans (le_of_lt ht)))

lemma tail_tendsto : Tendsto (tail L gI) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

lemma integrableOn_Ioi (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) {a : ℝ}
    (ha : 0 ≤ a) : IntegrableOn (fun t => gI - L.g t) (Ioi a) :=
  hint.mono_set fun _ hx => le_of_lt (lt_of_le_of_lt ha hx)

lemma intervalIntegral_le_tail (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (gI - L.g t) ≤ tail L gI a := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_Ioi hint ha) hab]
  have := tail_nonneg hg (ha.trans hab)
  unfold tail at this ⊢
  linarith

lemma gI_ge_one (hg : Tendsto L.g atTop (𝓝 gI)) : 1 ≤ gI :=
  (L.one_le_g le_rfl).trans (SatSpeed.g_le_lim L hg le_rfl)

/-- Pointwise: g_∞² g⁻² - 1 ≤ 2 g_∞ (g_∞ - g) when 1 ≤ g ≤ g_∞. -/
lemma pointwise_clock {g gI : ℝ} (hg1 : 1 ≤ g) (hgI : g ≤ gI) :
    gI ^ 2 * g⁻¹ ^ 2 - 1 ≤ 2 * gI * (gI - g) := by
  have hg0 : 0 < g := by linarith
  have key : gI ^ 2 * g⁻¹ ^ 2 - 1 = (gI - g) * (gI + g) * g⁻¹ ^ 2 := by
    field_simp; ring
  have hv : g⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hg1)
  have h1 : 0 ≤ (gI - g) * (gI + g) := mul_nonneg (by linarith) (by linarith)
  rw [key]
  calc (gI - g) * (gI + g) * g⁻¹ ^ 2 ≤ (gI - g) * (gI + g) * 1 :=
        mul_le_mul_of_nonneg_left hv h1
    _ ≤ 2 * gI * (gI - g) := by nlinarith

/-- **Clock bound.**  g_∞² (s(b) - s(a)) - (b - a) ≤ 2 g_∞ tail(a) for 0 ≤ a ≤ b. -/
theorem clock_upper (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gI ^ 2 * (L.s b - L.s a) - (b - a) ≤ 2 * gI * tail L gI a := by
  have hgI := gI_ge_one hg
  have hcont : ContinuousOn (fun τ => (L.g τ)⁻¹ ^ 2) (Icc a b) :=
    (BernoulliComp.diff_contOn L).mono fun x hx => ha.trans hx.1
  have hgc : ContinuousOn L.g (Icc a b) := L.g_continuousOn.mono fun x hx => ha.trans hx.1
  have hi1 : IntervalIntegrable (fun τ => gI ^ 2 * (L.g τ)⁻¹ ^ 2 - 1) volume a b :=
    ((continuousOn_const.mul hcont).sub continuousOn_const).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun τ => 2 * gI * (gI - L.g τ)) volume a b :=
    (continuousOn_const.mul (continuousOn_const.sub hgc)).intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on hab hi1 hi2 fun τ hτ =>
    pointwise_clock (L.one_le_g (ha.trans hτ.1)) (SatSpeed.g_le_lim L hg (ha.trans hτ.1))
  have hleft : ∫ τ in a..b, (gI ^ 2 * (L.g τ)⁻¹ ^ 2 - 1) = gI ^ 2 * (L.s b - L.s a) - (b - a) := by
    have hA : IntervalIntegrable (fun τ => gI ^ 2 * (L.g τ)⁻¹ ^ 2) volume a b :=
      (continuousOn_const.mul hcont).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_sub hA intervalIntegrable_const,
      intervalIntegral.integral_const_mul, SatSpeed.s_sub L ha hab]
    simp
  have hright : ∫ τ in a..b, 2 * gI * (gI - L.g τ) = 2 * gI * ∫ τ in a..b, (gI - L.g τ) :=
    intervalIntegral.integral_const_mul _ _
  rw [hleft, hright] at hmono
  have := intervalIntegral_le_tail hg hint ha hab
  nlinarith

/-- **(g_∞ - g(t)) t → 0** (rev4 tex:387). -/
theorem gap_mul_t_tendsto (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) :
    Tendsto (fun t => (gI - L.g t) * t) atTop (𝓝 0) := by
  have htail : Tendsto (fun t => 2 * tail L gI (t / 2)) atTop (𝓝 0) := by
    have := (tail_tendsto (L := L) (gI := gI)).comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    simpa using this.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_nonneg (sub_nonneg.2 (SatSpeed.g_le_lim L hg ht)) ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have ht2 : 0 ≤ t / 2 := by linarith
    have hle : t / 2 ≤ t := by linarith
    have hgc : ContinuousOn L.g (Icc (t / 2) t) := L.g_continuousOn.mono fun x hx => ht2.trans hx.1
    have hmono := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const (μ := volume) (c := gI - L.g t))
      ((continuousOn_const.sub hgc).intervalIntegrable_of_Icc hle) (fun σ hσ => by
        show gI - L.g t ≤ gI - L.g σ
        have := L.g_monotoneOn (ht2.trans hσ.1) ht hσ.2
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    simp only [Pi.sub_apply] at hmono
    have := intervalIntegral_le_tail hg hint ht2 hle
    nlinarith

/-- The lower constant eLow(t₀) = 2 g_∞ tail(t₀) + d (ln g_∞ - ln g(t₀)). -/
def eLow (L : GrowthLaw) (d : ℕ) (gI t0 : ℝ) : ℝ :=
  2 * gI * tail L gI t0 + (d : ℝ) * (Real.log gI - Real.log (L.g t0))

lemma eLow_nonneg (hg : Tendsto L.g atTop (𝓝 gI)) (d : ℕ) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    0 ≤ eLow L d gI t0 := by
  have hgI := gI_ge_one hg
  have h1 := tail_nonneg hg ht0
  have h2 : Real.log (L.g t0) ≤ Real.log gI :=
    Real.log_le_log (L.g_pos t0 ht0) (SatSpeed.g_le_lim L hg ht0)
  unfold eLow
  have : 0 ≤ (d : ℝ) * (Real.log gI - Real.log (L.g t0)) :=
    mul_nonneg (Nat.cast_nonneg d) (by linarith)
  nlinarith

lemma eLow_tendsto (hg : Tendsto L.g atTop (𝓝 gI)) (d : ℕ) :
    Tendsto (eLow L d gI) atTop (𝓝 0) := by
  have hgI := gI_ge_one hg
  have hlog : Tendsto (fun t => Real.log (L.g t)) atTop (𝓝 (Real.log gI)) :=
    ((Real.continuousAt_log (by linarith)).tendsto).comp hg
  have h := ((tail_tendsto (L := L) (gI := gI)).const_mul (2 * gI)).add
    ((tendsto_const_nhds (x := Real.log gI)).sub hlog |>.const_mul (d : ℝ))
  have e : (2 * gI * 0 + (d : ℝ) * (Real.log gI - Real.log gI)) = 0 := by ring
  rw [e] at h
  exact h

/-- The sandwich exponent is bounded below: eE(t) ≥ -eLow(t₀) for t ≥ t₀ ≥ 0. -/
theorem eE_ge (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) (d : ℕ) {t0 t : ℝ} (ht0 : 0 ≤ t0)
    (ht : t0 ≤ t) : -eLow L d gI t0 ≤ eE L d gI t0 t := by
  have h1 := clock_upper hg hint ht0 ht
  have h2 : Real.log (L.g t) ≤ Real.log gI :=
    Real.log_le_log (L.g_pos t (ht0.trans ht)) (SatSpeed.g_le_lim L hg (ht0.trans ht))
  have h3 : (d : ℝ) * (Real.log (L.g t) - Real.log (L.g t0)) ≤
      (d : ℝ) * (Real.log gI - Real.log (L.g t0)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  unfold eE eLow
  linarith

lemma Ef_ge (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) (d : ℕ) {t0 t : ℝ} (ht0 : 0 ≤ t0)
    (ht : t0 ≤ t) : Real.exp (-eLow L d gI t0) ≤ Ef L d gI t0 t :=
  Real.exp_le_exp.2 (eE_ge hg hint d ht0 ht)

/-- The upper sandwich constant A(t₀) = (g_∞/g(t₀))² e^{eLow(t₀)}. -/
def Aup (L : GrowthLaw) (d : ℕ) (gI t0 : ℝ) : ℝ :=
  (gI / L.g t0) ^ 2 * Real.exp (eLow L d gI t0)

lemma Aup_nonneg (d : ℕ) (t0 : ℝ) : 0 ≤ Aup L d gI t0 := by
  unfold Aup; positivity

lemma one_le_Aup (hg : Tendsto L.g atTop (𝓝 gI)) (d : ℕ) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    1 ≤ Aup L d gI t0 := by
  have hp := L.g_pos t0 ht0
  have h1 : 1 ≤ (gI / L.g t0) ^ 2 :=
    one_le_pow₀ ((one_le_div hp).2 (SatSpeed.g_le_lim L hg ht0))
  have h2 : 1 ≤ Real.exp (eLow L d gI t0) := Real.one_le_exp (eLow_nonneg hg d ht0)
  unfold Aup; nlinarith

lemma Aup_tendsto (hg : Tendsto L.g atTop (𝓝 gI)) (d : ℕ) :
    Tendsto (Aup L d gI) atTop (𝓝 1) := by
  have hgI := gI_ge_one hg
  have h1 : Tendsto (fun t => (gI / L.g t) ^ 2) atTop (𝓝 ((gI / gI) ^ 2)) :=
    ((tendsto_const_nhds.div hg (by linarith)).pow 2)
  have h2 : Tendsto (fun t => Real.exp (eLow L d gI t)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (eLow_tendsto hg d)
  have := h1.mul h2
  have e : ((gI / gI) ^ 2 * Real.exp 0) = 1 := by rw [div_self (by linarith : gI ≠ 0)]; simp
  rw [e] at this
  exact this

/-- `Aup` satisfies the hypothesis of `sandwich_upper`. -/
theorem Aup_spec (hg : Tendsto L.g atTop (𝓝 gI))
    (hint : IntegrableOn (fun t => gI - L.g t) (Ici 0)) (d : ℕ) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    ∀ t > t0, gI ^ 2 * (L.g t)⁻¹ ^ 2 ≤ Aup L d gI t0 * Ef L d gI t0 t := by
  intro t ht
  have hgt := L.g_pos t (ht0.trans ht.le)
  have hg0 := L.g_pos t0 ht0
  have hE := Ef_ge hg hint d ht0 ht.le
  have hprod : Real.exp (eLow L d gI t0) * Real.exp (-eLow L d gI t0) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmono : L.g t0 ≤ L.g t := L.g_monotoneOn ht0 (ht0.trans ht.le) ht.le
  have h1 : gI ^ 2 * (L.g t)⁻¹ ^ 2 ≤ (gI / L.g t0) ^ 2 := by
    rw [← mul_pow, ← div_eq_mul_inv]
    exact pow_le_pow_left₀ (div_nonneg (by linarith [gI_ge_one hg]) hgt.le)
      (div_le_div_of_nonneg_left (by linarith [gI_ge_one hg]) hg0 hmono) 2
  calc gI ^ 2 * (L.g t)⁻¹ ^ 2 ≤ (gI / L.g t0) ^ 2 := h1
    _ = (gI / L.g t0) ^ 2 * (Real.exp (eLow L d gI t0) * Real.exp (-eLow L d gI t0)) := by
        rw [hprod, mul_one]
    _ ≤ (gI / L.g t0) ^ 2 * (Real.exp (eLow L d gI t0) * Ef L d gI t0 t) := by
        gcongr
    _ = Aup L d gI t0 * Ef L d gI t0 t := by unfold Aup; ring

end GrowingHost.SatRadial

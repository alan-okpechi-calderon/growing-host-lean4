/-
  GrowingHost/SatEstKernel.lean

  Kernel and one-dimensional integral estimates for the interior estimate of the constructed
  static radial Fisher–KPP solution (SatExist*):
  * `transl_mod`: continuity of translations in L¹ for the Gaussian-dominated kernels,
      ∀ ε > 0, ∃ δ > 0, ‖b‖ < δ → ∫ |k(u + b) - k(u)| du < ε;
  * `abs_KI_sub_le`: |KI k h x' a - KI k h x a| ≤ M ∫ |k(u + a⁻¹(x' - x)) - k(u)| du;
  * `gamma_bound`: ∫₀ᵗ e^{-(t-s)} (t-s)^{p-1} ds ≤ Γ(p) for p > 0 (uniformly in t);
  * `beta_bound`: ∫₀ᵗ (√(t/2))⁻¹ ((√s)⁻¹ + (√(t-s))⁻¹) ds = 4√2 (the majorant of the
    product singularity (t-s)^{-1/2} s^{-1/2}).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatExistGrad

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatEst

open GrowingHost.SatExist

variable {d : ℕ}

/-! ### Continuity of translations in L¹ -/

theorem transl_tendsto {k : Sp d → ℝ} (hk : Continuous k) (hg : GDom k) :
    Tendsto (fun b : Sp d => ∫ u, |k (u + b) - k u|) (𝓝 0) (𝓝 0) := by
  obtain ⟨A, B, hAB⟩ := hg.shift 1
  have hki := hg.integrable hk
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝 (0 : Sp d))
    (F := fun b u => |k (u + b) - k u|) (f := fun _ => (0:ℝ))
    (fun u => (A + B * ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2 / 8) + |k u|)
    (Eventually.of_forall fun b => (by fun_prop : Continuous fun u => |k (u + b) - k u|).aestronglyMeasurable)
    (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : Sp d) one_pos] with b hb
      refine Eventually.of_forall fun u => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hAB u b hb) le_rfl))
    ((integrable_dom A B).add hki.abs)
    (Eventually.of_forall fun u => by
      have hc : Continuous fun b : Sp d => |k (u + b) - k u| := by fun_prop
      have := hc.tendsto 0
      simpa using this)
  simpa using key

theorem transl_mod {k : Sp d → ℝ} (hk : Continuous k) (hg : GDom k) :
    ∀ ε > 0, ∃ δ > 0, ∀ b : Sp d, ‖b‖ < δ → ∫ u, |k (u + b) - k u| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.1 (transl_tendsto hk hg) ε hε
  refine ⟨δ, hδ, fun b hb => ?_⟩
  have := h (by rwa [dist_zero_right])
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

/-- Translating the centre of a kernel integral. -/
theorem abs_KI_sub_le {k : Sp d → ℝ} (hki : Integrable k) {h : Sp d → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ y, |h y| ≤ M) {a : ℝ} (ha : 0 < a) (x x' : Sp d) :
    |KI k h x' a - KI k h x a| ≤ M * ∫ u, |k (u + a⁻¹ • (x' - x)) - k u| := by
  set b : Sp d := a⁻¹ • (x' - x) with hb
  have h1 : KI k h x' a = ∫ u, k (u + b) * h (x - a • u) := by
    have := KI_shift_rep k h (x' - x) x ha 1
    rw [one_smul, add_sub_cancel, one_div] at this
    exact this
  have hkb : Integrable (fun u => k (u + b)) := hki.comp_add_right b
  have hk1 : Integrable (fun u => k (u + b) - k u) := hkb.sub hki
  have e : KI k h x' a - KI k h x a = KI (fun u => k (u + b) - k u) h x a := by
    rw [h1]; unfold KI
    rw [← integral_sub (integrable_KI_integrand hkb hh hM x a)
      (integrable_KI_integrand hki hh hM x a)]
    congr 1; ext u; ring
  rw [e, mul_comm]
  exact abs_KI_le hk1 hh hM x a

/-! ### One-dimensional singular integrals -/

lemma gamma_integrableOn {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ => Real.exp (-u) * u ^ (p - 1)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact (Real.GammaIntegral_convergent hp).mono_set Ioc_subset_Ioi_self

lemma gamma_intervalIntegrable {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => Real.exp (-(t - s)) * (t - s) ^ (p - 1)) volume 0 t := by
  have := (gamma_integrableOn hp ht).comp_sub_left t
  simpa using this.symm

/-- ∫₀ᵗ e^{-(t-s)} (t-s)^{p-1} ds ≤ Γ(p), uniformly in t ≥ 0. -/
theorem gamma_bound {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, Real.exp (-(t - s)) * (t - s) ^ (p - 1) ≤ Real.Gamma p := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => Real.exp (-u) * u ^ (p - 1)) t]
  simp only [sub_self, sub_zero]
  rw [intervalIntegral.integral_of_le ht, Real.Gamma_eq_integral hp]
  refine setIntegral_mono_set (Real.GammaIntegral_convergent hp) ?_
    (Eventually.of_forall Ioc_subset_Ioi_self)
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun u hu =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hu) _)

lemma isq_eq_rpow' {u : ℝ} (hu : 0 ≤ u) : (Real.sqrt u)⁻¹ = u ^ ((1 / 2 : ℝ) - 1) := by
  rw [isq_eq_rpow hu]; norm_num

lemma gamma_half_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹) volume 0 t := by
  refine (gamma_intervalIntegrable (p := 1 / 2) (by norm_num) ht).congr fun s hs => ?_
  rw [uIoc_of_le ht] at hs
  rw [isq_eq_rpow' (by linarith [hs.2])]

theorem gamma_half_bound {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ ≤ Real.Gamma (1 / 2) := by
  refine le_of_eq_of_le ?_ (gamma_bound (p := 1 / 2) (by norm_num) ht)
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [isq_eq_rpow' (by linarith [hs.2])]

lemma beta_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => (Real.sqrt (t / 2))⁻¹ * ((Real.sqrt s)⁻¹ +
      (Real.sqrt (t - s))⁻¹)) volume 0 t :=
  ((intervalIntegrable_isq t ht).add (intervalIntegrable_isq_sub t ht)).const_mul _

theorem beta_bound {t : ℝ} (ht : 0 < t) :
    ∫ s in (0:ℝ)..t, (Real.sqrt (t / 2))⁻¹ * ((Real.sqrt s)⁻¹ + (Real.sqrt (t - s))⁻¹) =
      4 * Real.sqrt 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (intervalIntegrable_isq t ht.le) (intervalIntegrable_isq_sub t ht.le), integral_isq ht.le,
    integral_isq_sub ht.le, Real.sqrt_div ht.le]
  have h1 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  field_simp
  ring

end GrowingHost.SatEst

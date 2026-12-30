/-
  GrowingHost/SatExistTime.lean

  Time derivative of the mild solution for t > 0.  For 0 < t₁ < t₂,
      U(x, t₂) - U(x, t₁) = ∫_{t₁}^{t₂} (ΔU - U + g(U))(x, σ) dσ,
  proved from the heat identity e^{-β}P_β h - e^{-α}P_α h = ∫_α^β e^{-τ}(ΔP_τ h - P_τ h) dτ
  (h with bounded continuous first derivatives, ΔP_τ h = Σᵢ τ^{-1/2} KI ψ₁(eᵢ) ∂ᵢh) and Fubini
  on the triangle {0 < s < σ} (integrand bounded by C (σ-s)^{-1/2} s^{-1/2} + 1); the derivative
  then follows from the fundamental theorem of calculus.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatExistHess

open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatExist

variable {d : ℕ}

/-! ### The heat identity for data with bounded continuous first derivatives -/

lemma KI_psiL_eq_sum {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    (x : Sp d) (a : ℝ) : KI (psiL d) h x a = ∑ i : Fin d, KI (psi2 (ev i)) h x a := by
  unfold KI
  simp_rw [psiL_eq_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => integrable_KI_integrand (integrable_psi2 _) hh hM x a

lemma inv_sqrt_mul_self {σ : ℝ} (hσ : 0 < σ) : (Real.sqrt σ)⁻¹ * (Real.sqrt σ)⁻¹ = σ⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hσ.le]

lemma laplacian_data {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    {hi : Fin d → Sp d → ℝ} (hic : ∀ i, Continuous (hi i)) {Mi : ℝ} (hMi : ∀ i y, |hi i y| ≤ Mi)
    (hd : ∀ i y, HasDerivAt (fun ε : ℝ => h (y + ε • ev i)) (hi i y) 0) {σ : ℝ} (hσ : 0 < σ)
    (x : Sp d) :
    σ⁻¹ * KI (psiL d) h x (Real.sqrt σ) =
      ∑ i : Fin d, (Real.sqrt σ)⁻¹ * KI (psi1 (ev i)) (hi i) x (Real.sqrt σ) := by
  rw [KI_psiL_eq_sum hh hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hasDerivAt_KI_shift (ev i) (continuous_psi1 _) (continuous_psi2 _)
    (hasDerivAt_psi1_line _) (GDom_psi1 _) (GDom_psi2 _) hh hM (Real.sqrt_pos.2 hσ) x
  have h2 := hasDerivAt_KI_data (ev i) (continuous_psi1 (ev i)) (integrable_psi1 (ev i)) hh (hic i) hM
    (hMi i) (hd i) (Real.sqrt σ) x
  have e := h1.unique h2
  rw [← inv_sqrt_mul_self hσ, mul_assoc, e]

/-- The heat identity. -/
theorem heat_identity {h : Sp d → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    {hi : Fin d → Sp d → ℝ} (hic : ∀ i, Continuous (hi i)) {Mi : ℝ} (hMi : ∀ i y, |hi i y| ≤ Mi)
    (hd : ∀ i y, HasDerivAt (fun ε : ℝ => h (y + ε • ev i)) (hi i y) 0) (x : Sp d)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    Real.exp (-β) * KI (phi d) h x (Real.sqrt β) - Real.exp (-α) * KI (phi d) h x (Real.sqrt α) =
      ∫ τ in α..β, Real.exp (-τ) * (∑ i : Fin d, (Real.sqrt τ)⁻¹ *
        KI (psi1 (ev i)) (hi i) x (Real.sqrt τ) - KI (phi d) h x (Real.sqrt τ)) := by
  have hF : ContinuousOn (fun q : Sp d × ℝ => (fun y (_ : ℝ) => h y) q.1 q.2) (univ ×ˢ univ) :=
    (hh.comp continuous_fst).continuousOn
  have hcontP : ∀ k : Sp d → ℝ, Integrable k → ∀ (g : Sp d → ℝ), Continuous g →
      ∀ Mg : ℝ, (∀ y, |g y| ≤ Mg) → Continuous fun τ : ℝ => KI k g x (Real.sqrt τ) := by
    intro k hk g hg Mg hMg
    have hG : ContinuousOn (fun q : Sp d × ℝ => (fun y (_ : ℝ) => g y) q.1 q.2) (univ ×ˢ univ) :=
      (hg.comp continuous_fst).continuousOn
    exact continuousOn_univ.1 (contOn_KI_comp (X := ℝ) hk hG (M := Mg) (fun y s _ => hMg y)
      (xf := fun _ => x) (sf := fun _ => 0) (af := fun τ => Real.sqrt τ) (S := univ)
      continuousOn_const (by fun_prop) continuousOn_const fun _ _ => mem_univ _)
  have hcP := hcontP (phi d) integrable_phi h hh M hM
  have hc2 : Continuous fun τ : ℝ => Real.exp (-τ) * KI (phi d) h x (Real.sqrt τ) :=
    (by fun_prop : Continuous fun τ => Real.exp (-τ)).mul hcP
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun τ : ℝ => Real.exp (-τ) * KI (phi d) h x (Real.sqrt τ)) hαβ hc2.continuousOn
    (fun τ hτ => ?_) ?_
  · have hτ0 : 0 < τ := lt_of_le_of_lt hα hτ.1
    have h1 := (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
    have h2 := hasDerivAt_KI_phi_tau hh hM hτ0 x
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    rw [laplacian_data hh hM hic hMi hd hτ0 x]
    simp only [Function.comp]; ring
  · -- integrability of the derivative
    set K := ∑ i : Fin d, C1 (ev i) * Mi with hK
    have hM0 : 0 ≤ M := M_nonneg hM
    have hisq : IntervalIntegrable (fun τ => (Real.sqrt τ)⁻¹) volume α β :=
      ((intervalIntegrable_isq α hα).symm).trans (intervalIntegrable_isq β (hα.trans hαβ))
    have hbd : IntervalIntegrable (fun τ => K * (Real.sqrt τ)⁻¹ + M) volume α β :=
      (hisq.const_mul K).add intervalIntegrable_const
    refine hbd.mono_fun ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.sub ?_ hcP.continuousOn)
      refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_
        (hcontP _ (integrable_psi1 _) _ (hic i) Mi (hMi i)).continuousOn
      refine ContinuousOn.inv₀ (by fun_prop) fun τ hτ => ?_
      rw [uIoc_of_le hαβ] at hτ
      exact (Real.sqrt_pos.2 (lt_of_le_of_lt hα hτ.1)).ne'
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun τ hτ => ?_
      rw [uIoc_of_le hαβ] at hτ
      have hτ0 : 0 < τ := lt_of_le_of_lt hα hτ.1
      have hs := Real.sqrt_pos.2 hτ0
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hsum : |∑ i : Fin d, (Real.sqrt τ)⁻¹ * KI (psi1 (ev i)) (hi i) x (Real.sqrt τ)| ≤
          K * (Real.sqrt τ)⁻¹ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [hK, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 hs)]
        have := abs_KI_le (integrable_psi1 (ev i)) (hic i) (hMi i) x (Real.sqrt τ)
        have h' : |KI (psi1 (ev i)) (hi i) x (Real.sqrt τ)| ≤ C1 (ev i) * Mi := this
        nlinarith [inv_pos.2 hs]
      have hP := abs_KI_phi_le hh hM x (Real.sqrt τ)
      have hK0 : 0 ≤ K * (Real.sqrt τ)⁻¹ + M := by
        have : 0 ≤ K := Finset.sum_nonneg fun i _ =>
          mul_nonneg (C1_nonneg _) ((abs_nonneg _).trans (hMi i 0))
        positivity
      rw [abs_of_nonneg hK0]
      calc Real.exp (-τ) * |∑ i : Fin d, (Real.sqrt τ)⁻¹ * KI (psi1 (ev i)) (hi i) x
            (Real.sqrt τ) - KI (phi d) h x (Real.sqrt τ)|
          ≤ 1 * (K * (Real.sqrt τ)⁻¹ + M) :=
            mul_le_mul he ((abs_sub _ _).trans (add_le_add hsum hP)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _


/-! ### Fubini on the triangle {0 < s < σ < t₂} -/

lemma integrableOn_isq_shift {s b : ℝ} (hsb : s ≤ b) :
    IntegrableOn (fun σ => (Real.sqrt (σ - s))⁻¹) (Ioo s b) := by
  have h := (intervalIntegrable_isq (b - s) (by linarith)).comp_sub_right s
  simp only [zero_add, sub_add_cancel] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hsb).1 h

lemma integral_isq_shift {s b : ℝ} (hsb : s ≤ b) :
    ∫ σ in Ioo s b, (Real.sqrt (σ - s))⁻¹ = 2 * Real.sqrt (b - s) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsb,
    intervalIntegral.integral_comp_sub_right (fun σ => (Real.sqrt σ)⁻¹) s, sub_self]
  exact integral_isq (by linarith)

theorem fubini_triangle {f : ℝ → ℝ → ℝ} {t₁ t₂ Kc : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (hKc : 0 ≤ Kc)
    (hcont : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < t₂})
    (hbd : ∀ σ s, 0 < s → s < σ → σ < t₂ →
      |f σ s| ≤ Kc * ((Real.sqrt (σ - s))⁻¹ * (Real.sqrt s)⁻¹) + 1) :
    ∫ σ in t₁..t₂, (∫ s in (0:ℝ)..σ, f σ s) =
      ∫ s in (0:ℝ)..t₂, (∫ σ in (max s t₁)..t₂, f σ s) := by
  set O : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < t₂} with hOdef
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  set F : ℝ × ℝ → ℝ := O.indicator (fun q => f q.1 q.2) with hFdef
  set μσ : Measure ℝ := volume.restrict (Ioo t₁ t₂)
  set νs : Measure ℝ := volume.restrict (Ioo 0 t₂)
  have hFm : AEStronglyMeasurable F (μσ.prod νs) :=
    (aestronglyMeasurable_indicator_iff hO.measurableSet).2
      (hcont.aestronglyMeasurable hO.measurableSet)
  -- the diagonal singularity
  set g₂ : ℝ × ℝ → ℝ := O.indicator (fun q => (Real.sqrt (q.1 - q.2))⁻¹) with hg₂
  have hg₂c : ContinuousOn (fun q : ℝ × ℝ => (Real.sqrt (q.1 - q.2))⁻¹) O :=
    ContinuousOn.inv₀ (by fun_prop) fun q hq => (Real.sqrt_pos.2 (by linarith [hq.2.1])).ne'
  have hg₂m : AEStronglyMeasurable g₂ (μσ.prod νs) :=
    (aestronglyMeasurable_indicator_iff hO.measurableSet).2
      (hg₂c.aestronglyMeasurable hO.measurableSet)
  have hg₂slice : ∀ s, 0 < s → (fun σ => g₂ (σ, s)) =
      (Ioo s t₂).indicator (fun σ => (Real.sqrt (σ - s))⁻¹) := by
    intro s hs; funext σ
    simp only [hg₂, Set.indicator, hOdef, mem_ofPred_eq, mem_Ioo]
    by_cases h : s < σ ∧ σ < t₂
    · rw [if_pos ⟨hs, h⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.2.1, h'.2.2⟩), if_neg h]
  have hg₂int : Integrable g₂ (μσ.prod νs) := by
    refine (integrable_prod_iff' hg₂m).2 ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs => ?_
      rw [hg₂slice s hs.1, integrable_indicator_iff measurableSet_Ioo]
      exact (integrableOn_isq_shift hs.2.le).mono_measure Measure.restrict_le_self
    · refine Integrable.of_bound (hg₂m.norm.prod_swap.integral_prod_right') (2 * Real.sqrt t₂) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs => ?_
      have hnn : ∀ σ, 0 ≤ g₂ (σ, s) := fun σ => by
        simp only [hg₂]; exact Set.indicator_nonneg (fun q _ => inv_nonneg.2 (Real.sqrt_nonneg _)) _
      have e1 : (fun σ => ‖g₂ (σ, s)‖) = (Ioo s t₂).indicator
          (fun σ => (Real.sqrt (σ - s))⁻¹) := by
        funext σ
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn σ), show g₂ (σ, s) = (fun σ => g₂ (σ, s)) σ from rfl,
          hg₂slice s hs.1]
      rw [e1]
      have hI : 0 ≤ ∫ σ, (Ioo s t₂).indicator (fun σ => (Real.sqrt (σ - s))⁻¹) σ ∂μσ :=
        integral_nonneg fun σ => Set.indicator_nonneg (fun σ _ => inv_nonneg.2 (Real.sqrt_nonneg _)) _
      rw [Real.norm_eq_abs, abs_of_nonneg hI]
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
      calc ∫ σ in Ioo s t₂ ∩ Ioo t₁ t₂, (Real.sqrt (σ - s))⁻¹
          ≤ ∫ σ in Ioo s t₂, (Real.sqrt (σ - s))⁻¹ :=
            setIntegral_mono_set (integrableOn_isq_shift hs.2.le)
              (Eventually.of_forall fun σ => inv_nonneg.2 (Real.sqrt_nonneg _))
              (Eventually.of_forall inter_subset_left)
        _ = 2 * Real.sqrt (t₂ - s) := integral_isq_shift hs.2.le
        _ ≤ 2 * Real.sqrt t₂ := by gcongr; linarith [hs.1]
  -- integrability of F
  set c := Kc * (Real.sqrt (t₁ / 2))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hgb : Integrable (fun q : ℝ × ℝ => c * (Real.sqrt q.2)⁻¹ + c * g₂ q + 1) (μσ.prod νs) := by
    refine ((Integrable.add ?_ (hg₂int.const_mul c))).add (integrable_const _)
    have h1 : Integrable (fun _ : ℝ => c) μσ := integrable_const c
    have h2 : Integrable (fun s : ℝ => (Real.sqrt s)⁻¹) νs :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1
        (intervalIntegrable_isq t₂ (by linarith))
    exact h1.mul_prod h2
  have hFint : Integrable F (μσ.prod νs) := by
    refine hgb.mono' hFm ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine Eventually.of_forall fun q hq => ?_
    obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
    have hg0 : 0 ≤ g₂ q := Set.indicator_nonneg (fun q _ => inv_nonneg.2 (Real.sqrt_nonneg _)) _
    have hs0 : 0 ≤ c * (Real.sqrt q.2)⁻¹ := mul_nonneg hc0 (inv_nonneg.2 (Real.sqrt_nonneg _))
    rw [Real.norm_eq_abs]
    by_cases hqO : q ∈ O
    · simp only [hFdef, Set.indicator_of_mem hqO]
      have hg : g₂ q = (Real.sqrt (q.1 - q.2))⁻¹ := by simp only [hg₂, Set.indicator_of_mem hqO]
      rw [hg]
      obtain ⟨h1, h2, h3⟩ := hqO
      refine (hbd q.1 q.2 h1 h2 h3).trans ?_
      have hp := isq_prod_le h1 h2
      have hmono : (Real.sqrt (q.1 / 2))⁻¹ ≤ (Real.sqrt (t₁ / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      have hsum0 : 0 ≤ (Real.sqrt q.2)⁻¹ + (Real.sqrt (q.1 - q.2))⁻¹ := by positivity
      calc Kc * ((Real.sqrt (q.1 - q.2))⁻¹ * (Real.sqrt q.2)⁻¹) + 1
          ≤ Kc * ((Real.sqrt (t₁ / 2))⁻¹ * ((Real.sqrt q.2)⁻¹ + (Real.sqrt (q.1 - q.2))⁻¹)) + 1 :=
            by
              have := mul_le_mul_of_nonneg_left
                (hp.trans (mul_le_mul_of_nonneg_right hmono hsum0)) hKc
              linarith
        _ = c * (Real.sqrt q.2)⁻¹ + c * (Real.sqrt (q.1 - q.2))⁻¹ + 1 := by ring
    · simp only [hFdef, Set.indicator_of_notMem hqO, abs_zero]
      positivity
  -- swap
  have hswap := integral_integral_swap (f := fun σ s => F (σ, s)) hFint
  -- left side
  have hL : ∫ σ in t₁..t₂, (∫ s in (0:ℝ)..σ, f σ s) = ∫ σ, ∫ s, F (σ, s) ∂νs ∂μσ := by
    rw [intervalIntegral.integral_of_le ht₁₂, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
    have e : (fun s => F (σ, s)) = (Ioo 0 σ).indicator (f σ) := by
      funext s
      simp only [hFdef, Set.indicator, hOdef, mem_ofPred_eq, mem_Ioo]
      by_cases h : 0 < s ∧ s < σ
      · rw [if_pos ⟨h.1, h.2, hσ.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]
    rw [e, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_right hσ.2.le),
      intervalIntegral.integral_of_le (by linarith [hσ.1]), integral_Ioc_eq_integral_Ioo]
  have hR : ∫ s in (0:ℝ)..t₂, (∫ σ in (max s t₁)..t₂, f σ s) = ∫ s, ∫ σ, F (σ, s) ∂μσ ∂νs := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have e : (fun σ => F (σ, s)) = (Ioo s t₂).indicator (fun σ => f σ s) := by
      funext σ
      simp only [hFdef, Set.indicator, hOdef, mem_ofPred_eq, mem_Ioo]
      by_cases h : s < σ ∧ σ < t₂
      · rw [if_pos ⟨hs.1, h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.2.1, h'.2.2⟩), if_neg h]
    rw [e, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Ioo_inter_Ioo, max_comm, min_self,
      intervalIntegral.integral_of_le (max_le ht₁₂ hs.2.le), integral_Ioc_eq_integral_Ioo]
  rw [hL, hR, hswap]


/-! ### Application to the mild solution -/

/-- The σ-derivative kernel k(σ, s) = ∂_τ[e^{-τ} P_τ g(U(s))]|_{τ = σ - s}. -/
def kf (U0 : Sp d → ℝ) (U : Sp d → ℝ → ℝ) (x : Sp d) (σ s : ℝ) : ℝ :=
  Real.exp (-(σ - s)) * (∑ i : Fin d, (Real.sqrt (σ - s))⁻¹ *
    KI (psi1 (ev i)) (fun y => dgR (U y s) * Vf U0 U (ev i) y s) x (Real.sqrt (σ - s)) -
    KI (phi d) (fun y => gR (U y s)) x (Real.sqrt (σ - s)))

/-- e^{-τ} P_τ g(U(s)) at x. -/
def Af (U : Sp d → ℝ → ℝ) (x : Sp d) (s τ : ℝ) : ℝ :=
  Real.exp (-τ) * KI (phi d) (fun y => gR (U y s)) x (Real.sqrt τ)

section Time

variable {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
  (S : MildSol d U0)
include hU0c hU0

/-- Sum of the derivative bounds. -/
def Bsum (T : ℝ) : ℝ := ∑ i : Fin d, 2 * (C1 (ev i : Sp d) * (1 + 2 * T))

lemma abs_dGi_le_sum (i : Fin d) (y : Sp d) {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    |dgR (S.U y s) * Vf U0 S.U (ev i) y s| ≤ Bsum (d := d) T * (Real.sqrt s)⁻¹ := by
  refine (abs_dG_le hU0c hU0 S (ev i) y hs hsT).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hT : 0 ≤ T := hs.le.trans hsT
  exact Finset.single_le_sum (f := fun i : Fin d => 2 * (C1 (ev i : Sp d) * (1 + 2 * T)))
    (fun j _ => by have := C1_nonneg (ev j : Sp d); positivity) (Finset.mem_univ i)

lemma kf_inner (x : Sp d) {s α β : ℝ} (hs : 0 < s) (hsα : s ≤ α) (hαβ : α ≤ β) :
    ∫ σ in α..β, kf U0 S.U x σ s = Af S.U x s (β - s) - Af S.U x s (α - s) := by
  have hA := S.adm hU0c hU0
  have hGc : Continuous fun y => gR (S.U y s) :=
    continuous_slice (F := fun y s => gR (S.U y s)) hA.contG (show s ∈ Ici 0 from hs.le)
  have hdGc : ∀ i : Fin d, Continuous fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s := fun i =>
    continuous_slice (F := fun y s => dgR (S.U y s) * Vf U0 S.U (ev i) y s)
      (contOn_dG hU0c hU0 S (ev i)) (show s ∈ Ioi 0 from hs)
  have h := heat_identity hGc (fun y => hA.boundG y s hs.le) hdGc
    (fun i y => abs_dGi_le_sum hU0c hU0 S i y hs le_rfl)
    (fun i y => hasDerivAt_G hU0c hU0 S (ev i) y hs) x (sub_nonneg.2 hsα)
    (sub_le_sub_right hαβ s)
  unfold Af
  rw [h]
  unfold kf
  rw [intervalIntegral.integral_comp_sub_right (fun τ => Real.exp (-τ) * (∑ i : Fin d,
    (Real.sqrt τ)⁻¹ * KI (psi1 (ev i)) (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x
      (Real.sqrt τ) - KI (phi d) (fun y => gR (S.U y s)) x (Real.sqrt τ))) s]

lemma kf_bd (x : Sp d) {σ s t₂ : ℝ} (hs : 0 < s) (hsσ : s < σ) (hσ : σ < t₂) :
    |kf U0 S.U x σ s| ≤
      (∑ i : Fin d, C1 (ev i : Sp d)) * Bsum (d := d) t₂ *
        ((Real.sqrt (σ - s))⁻¹ * (Real.sqrt s)⁻¹) + 1 := by
  have hA := S.adm hU0c hU0
  have hst : s ≤ t₂ := by linarith
  unfold kf
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(σ - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hP := abs_KI_phi_le (continuous_slice (F := fun y s => gR (S.U y s)) hA.contG
    (show s ∈ Ici 0 from hs.le)) (fun y => hA.boundG y s hs.le) x (Real.sqrt (σ - s))
  have hsum : |∑ i : Fin d, (Real.sqrt (σ - s))⁻¹ * KI (psi1 (ev i))
      (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x (Real.sqrt (σ - s))| ≤
      (∑ i : Fin d, C1 (ev i : Sp d)) * Bsum (d := d) t₂ *
        ((Real.sqrt (σ - s))⁻¹ * (Real.sqrt s)⁻¹) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hk := abs_KI_le (integrable_psi1 (ev i))
      (continuous_slice (F := fun y s => dgR (S.U y s) * Vf U0 S.U (ev i) y s)
        (contOn_dG hU0c hU0 S (ev i)) (show s ∈ Ioi 0 from hs))
      (fun y => abs_dGi_le_sum hU0c hU0 S i y hs hst) x (Real.sqrt (σ - s))
    have hk' : |KI (psi1 (ev i)) (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x
        (Real.sqrt (σ - s))| ≤ C1 (ev i) * (Bsum (d := d) t₂ * (Real.sqrt s)⁻¹) := hk
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    calc (Real.sqrt (σ - s))⁻¹ * |KI (psi1 (ev i))
          (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x (Real.sqrt (σ - s))|
        ≤ (Real.sqrt (σ - s))⁻¹ * (C1 (ev i) * (Bsum (d := d) t₂ * (Real.sqrt s)⁻¹)) :=
          mul_le_mul_of_nonneg_left hk' (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hK0 : 0 ≤ (∑ i : Fin d, C1 (ev i : Sp d)) * Bsum (d := d) t₂ *
      ((Real.sqrt (σ - s))⁻¹ * (Real.sqrt s)⁻¹) := by
    have h1 : 0 ≤ ∑ i : Fin d, C1 (ev i : Sp d) := Finset.sum_nonneg fun i _ => C1_nonneg _
    have h2 : 0 ≤ Bsum (d := d) t₂ := Finset.sum_nonneg fun i _ => by
      have := C1_nonneg (ev i : Sp d); have : 0 ≤ t₂ := by linarith
      positivity
    positivity
  calc Real.exp (-(σ - s)) * |∑ i : Fin d, (Real.sqrt (σ - s))⁻¹ * KI (psi1 (ev i))
        (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x (Real.sqrt (σ - s)) -
        KI (phi d) (fun y => gR (S.U y s)) x (Real.sqrt (σ - s))|
      ≤ 1 * ((∑ i : Fin d, C1 (ev i : Sp d)) * Bsum (d := d) t₂ *
          ((Real.sqrt (σ - s))⁻¹ * (Real.sqrt s)⁻¹) + 1) :=
        mul_le_mul he ((abs_sub _ _).trans (add_le_add hsum hP)) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma kf_cont (x : Sp d) (t₂ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => kf U0 S.U x q.1 q.2) {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < t₂} := by
  have hA := S.adm hU0c hU0
  set O : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < t₂} with hOdef
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  intro q hq
  set c := q.2 / 2 with hc
  have hc0 : 0 < c := by simp only [hc]; linarith [hq.1]
  set Oc : Set (ℝ × ℝ) := O ∩ {r | c < r.2} with hOc
  have hOco : IsOpen Oc := hO.inter (isOpen_lt continuous_const continuous_snd)
  have hqOc : q ∈ Oc := ⟨hq, by simp only [hc, mem_ofPred_eq]; linarith [hq.1]⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ => kf U0 S.U x q.1 q.2) Oc := by
    unfold kf
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.sub ?_ ?_)
    · refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.inv₀ (by fun_prop) fun r hr =>
          (Real.sqrt_pos.2 (by linarith [hr.1.2.1])).ne'
      · refine contOn_KI_comp (X := ℝ × ℝ) (integrable_psi1 (ev i)) (T := Ioo c t₂)
          (F := fun y s => dgR (S.U y s) * Vf U0 S.U (ev i) y s)
          ((contOn_dG hU0c hU0 S (ev i)).mono (prod_mono subset_rfl
            fun s (hs : s ∈ Ioo c t₂) => (show (0:ℝ) < s from lt_trans hc0 hs.1)))
          (M := Bsum (d := d) t₂ * (Real.sqrt c)⁻¹) (fun y s hs => ?_)
          (xf := fun _ => x) (sf := Prod.snd) (af := fun r => Real.sqrt (r.1 - r.2))
          continuousOn_const (by fun_prop) continuousOn_snd (fun r hr => ?_)
        · refine (abs_dGi_le_sum hU0c hU0 S i y (lt_trans hc0 hs.1) hs.2.le).trans ?_
          have h2 : 0 ≤ Bsum (d := d) t₂ := Finset.sum_nonneg fun i _ => by
            have := C1_nonneg (ev i : Sp d)
            have : 0 ≤ t₂ := by linarith [hs.1, hs.2]
            positivity
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.2 hc0)
            (Real.sqrt_le_sqrt hs.1.le)) h2
        · exact ⟨hr.2, by linarith [hr.1.2.1, hr.1.2.2]⟩
    · refine contOn_KI_comp (X := ℝ × ℝ) integrable_phi hA.contG hA.boundG
        (xf := fun _ => x) (sf := Prod.snd) (af := fun r => Real.sqrt (r.1 - r.2))
        continuousOn_const (by fun_prop) continuousOn_snd (fun r hr => ?_)
      exact (show (0:ℝ) < r.2 from hr.1.1).le
  exact (hcont.continuousAt (hOco.mem_nhds hqOc)).continuousWithinAt

lemma intervalIntegrable_Hterm (x : Sp d) (i : Fin d) {σ : ℝ} (hσ : 0 < σ) :
    IntervalIntegrable (fun s => Real.exp (-(σ - s)) * ((Real.sqrt (σ - s))⁻¹ *
      KI (psi1 (ev i)) (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x (Real.sqrt (σ - s))))
      volume 0 σ := by
  set Bv := 2 * (C1 (ev i : Sp d) * (1 + 2 * σ)) with hBv
  have hBv0 : 0 ≤ Bv := by have := C1_nonneg (ev i : Sp d); positivity
  have hC0 := C1_nonneg (ev i : Sp d)
  have hb := (intervalIntegrable_iff_integrableOn_Ioo_of_le hσ.le).1
    ((((intervalIntegrable_isq σ hσ.le).add (intervalIntegrable_isq_sub σ hσ.le)).const_mul
      (Real.sqrt (σ / 2))⁻¹).const_mul (C1 (ev i) * Bv))
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hσ.le).2 (hb.mono' ?_ ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.inv₀ (by fun_prop) fun s hs =>
        (Real.sqrt_pos.2 (show (0:ℝ) < σ - s by linarith [hs.2])).ne'
    · exact contOn_KI_dG hU0c hU0 S (integrable_psi1 _) (ev i) x
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs => ?_
    have hs0 : 0 < s := hs.1
    have hk := abs_KI_le (integrable_psi1 (ev i))
      (continuous_slice (F := fun y s => dgR (S.U y s) * Vf U0 S.U (ev i) y s)
        (contOn_dG hU0c hU0 S (ev i)) (show s ∈ Ioi 0 from hs0))
      (fun y => abs_dG_le hU0c hU0 S (ev i) y hs0 hs.2.le) x (Real.sqrt (σ - s))
    have hk' : |KI (psi1 (ev i)) (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x
        (Real.sqrt (σ - s))| ≤ C1 (ev i) * (Bv * (Real.sqrt s)⁻¹) := hk
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have he : Real.exp (-(σ - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.2])
    calc Real.exp (-(σ - s)) * ((Real.sqrt (σ - s))⁻¹ * |KI (psi1 (ev i))
          (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x (Real.sqrt (σ - s))|)
        ≤ 1 * ((Real.sqrt (σ - s))⁻¹ * (C1 (ev i) * (Bv * (Real.sqrt s)⁻¹))) :=
          mul_le_mul he (mul_le_mul_of_nonneg_left hk' (inv_nonneg.2 (Real.sqrt_nonneg _)))
            (by positivity) zero_le_one
      _ = C1 (ev i) * Bv * ((Real.sqrt (σ - s))⁻¹ * (Real.sqrt s)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (isq_prod_le hs0 hs.2) (mul_nonneg hC0 hBv0)

lemma lap_decomp (x : Sp d) {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin d, Hf U0 S.U (ev i) x σ - S.U x σ =
      Real.exp (-σ) * (σ⁻¹ * KI (psiL d) U0 x (Real.sqrt σ) - KI (phi d) U0 x (Real.sqrt σ)) +
        ∫ s in (0:ℝ)..σ, kf U0 S.U x σ s := by
  have hA := S.adm hU0c hU0
  rw [S.mild x σ hσ.le]
  unfold Hf GrowingHost.SatExist.Phi
  rw [Finset.sum_add_distrib]
  have e1 : ∑ i : Fin d, Real.exp (-σ) * ((Real.sqrt σ)⁻¹ * ((Real.sqrt σ)⁻¹ *
      KI (psi2 (ev i)) U0 x (Real.sqrt σ))) = Real.exp (-σ) * (σ⁻¹ * KI (psiL d) U0 x (Real.sqrt σ)) := by
    rw [KI_psiL_eq_sum hU0c (abs_U0 hU0c hU0), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inv_sqrt_mul_self hσ]; ring
  have e2 := (intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := σ)
    (s := Finset.univ) (f := fun i s => Real.exp (-(σ - s)) * ((Real.sqrt (σ - s))⁻¹ *
      KI (psi1 (ev i)) (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x (Real.sqrt (σ - s))))
    fun i _ => intervalIntegrable_Hterm hU0c hU0 S x i hσ).symm
  have hPint := (contOn_integrand hU0c hU0 hA x σ).intervalIntegrable_of_Icc (μ := volume) hσ.le
  have hSint : IntervalIntegrable (fun s => ∑ i : Fin d, Real.exp (-(σ - s)) *
      ((Real.sqrt (σ - s))⁻¹ * KI (psi1 (ev i)) (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x
        (Real.sqrt (σ - s)))) volume 0 σ :=
    (IntervalIntegrable.sum Finset.univ fun i _ => intervalIntegrable_Hterm hU0c hU0 S x i hσ).congr
      (fun s _ => by simp only [Finset.sum_apply])
  have e3 : (∫ s in (0:ℝ)..σ, ∑ i : Fin d, Real.exp (-(σ - s)) *
      ((Real.sqrt (σ - s))⁻¹ * KI (psi1 (ev i)) (fun y => dgR (S.U y s) * Vf U0 S.U (ev i) y s) x
        (Real.sqrt (σ - s)))) - ∫ s in (0:ℝ)..σ, Real.exp (-(σ - s)) *
        KI (phi d) (fun y => gR (S.U y s)) x (Real.sqrt (σ - s)) =
      ∫ s in (0:ℝ)..σ, kf U0 S.U x σ s := by
    rw [← intervalIntegral.integral_sub hSint hPint]
    refine intervalIntegral.integral_congr fun s _ => ?_
    unfold kf
    rw [mul_sub, Finset.mul_sum]
  rw [e1, e2]
  linarith [e3]

lemma contOn_Lap (x : Sp d) :
    ContinuousOn (fun σ => ∑ i : Fin d, Hf U0 S.U (ev i) x σ) (Ioi 0) :=
  continuousOn_finsetSum _ fun i _ => (contOn_Hf hU0c hU0 S (ev i)).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hσ => ⟨mem_univ _, hσ⟩

lemma contOn_Ux (x : Sp d) : ContinuousOn (fun σ => S.U x σ) (Ici 0) :=
  S.cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hσ => ⟨mem_univ _, hσ⟩

lemma contOn_P (k : Sp d → ℝ) (hk : Integrable k) (x : Sp d) :
    Continuous (fun σ => KI k U0 x (Real.sqrt σ)) := by
  have hF : ContinuousOn (fun q : Sp d × ℝ => (fun y (_ : ℝ) => U0 y) q.1 q.2) (univ ×ˢ univ) :=
    (hU0c.comp continuous_fst).continuousOn
  exact continuousOn_univ.1 (contOn_KI_comp (X := ℝ) hk hF (M := 1)
    (fun y s _ => abs_U0 hU0c hU0 y) (xf := fun _ => x) (sf := fun _ => 0)
    (af := fun σ => Real.sqrt σ) (S := univ) continuousOn_const (by fun_prop)
    continuousOn_const fun _ _ => mem_univ _)

lemma contOn_p1 (x : Sp d) : ContinuousOn (fun σ => Real.exp (-σ) * (σ⁻¹ *
    KI (psiL d) U0 x (Real.sqrt σ) - KI (phi d) U0 x (Real.sqrt σ))) (Ioi 0) := by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.sub (ContinuousOn.mul ?_
    (contOn_P hU0c hU0 _ integrable_psiL x).continuousOn)
    (contOn_P hU0c hU0 _ integrable_phi x).continuousOn)
  exact ContinuousOn.inv₀ continuousOn_id fun σ hσ => (show (0:ℝ) < σ from hσ).ne'

/-- **The integrated PDE.** -/
theorem integrated_pde (x : Sp d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    S.U x t₂ - S.U x t₁ =
      ∫ σ in t₁..t₂, (∑ i : Fin d, Hf U0 S.U (ev i) x σ + S.U x σ - S.U x σ ^ 2) := by
  have hA := S.adm hU0c hU0
  have hsub : uIcc t₁ t₂ ⊆ Ioi 0 := by
    rw [uIcc_of_le ht₁₂]; exact fun σ hσ => lt_of_lt_of_le ht₁ hσ.1
  have hsub' : uIcc t₁ t₂ ⊆ Ici 0 := fun σ hσ => (show (0:ℝ) < σ from hsub hσ).le
  set p1 : ℝ → ℝ := fun σ => Real.exp (-σ) * (σ⁻¹ * KI (psiL d) U0 x (Real.sqrt σ) -
    KI (phi d) U0 x (Real.sqrt σ)) with hp1
  set Lap : ℝ → ℝ := fun σ => ∑ i : Fin d, Hf U0 S.U (ev i) x σ with hLap
  have iLap : IntervalIntegrable Lap volume t₁ t₂ := ((contOn_Lap hU0c hU0 S x).mono hsub).intervalIntegrable
  have iU : IntervalIntegrable (fun σ => S.U x σ) volume t₁ t₂ :=
    ((contOn_Ux hU0c hU0 S x).mono hsub').intervalIntegrable
  have ip1 : IntervalIntegrable p1 volume t₁ t₂ := ((contOn_p1 hU0c hU0 x).mono hsub).intervalIntegrable
  have iG : IntervalIntegrable (fun σ => gR (S.U x σ)) volume t₁ t₂ :=
    ((continuous_gR.comp_continuousOn (contOn_Ux hU0c hU0 S x)).mono hsub').intervalIntegrable
  -- split the integrand
  have hsplit : (∫ σ in t₁..t₂, (∑ i : Fin d, Hf U0 S.U (ev i) x σ + S.U x σ - S.U x σ ^ 2)) =
      (∫ σ in t₁..t₂, (Lap σ - S.U x σ - p1 σ)) + (∫ σ in t₁..t₂, p1 σ) +
        ∫ σ in t₁..t₂, gR (S.U x σ) := by
    rw [← intervalIntegral.integral_add ((iLap.sub iU).sub ip1) ip1,
      ← intervalIntegral.integral_add (((iLap.sub iU).sub ip1).add ip1) iG]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [hLap, gR]; ring
  -- piece 1: FTC
  have hP1 : ∫ σ in t₁..t₂, p1 σ = Real.exp (-t₂) * KI (phi d) U0 x (Real.sqrt t₂) -
      Real.exp (-t₁) * KI (phi d) U0 x (Real.sqrt t₁) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ => Real.exp (-σ) * KI (phi d) U0 x (Real.sqrt σ)) (fun σ hσ => ?_) ip1
    have hσ0 : 0 < σ := hsub hσ
    have h1 := (Real.hasDerivAt_exp (-σ)).comp σ (hasDerivAt_neg σ)
    have h2 := hasDerivAt_KI_phi_tau hU0c (abs_U0 hU0c hU0) hσ0 x
    refine (h1.mul h2).congr_deriv ?_
    simp only [hp1, Function.comp]; ring
  -- piece 2: decomposition, Fubini, heat identity
  have hP2 : ∫ σ in t₁..t₂, (Lap σ - S.U x σ - p1 σ) =
      ∫ σ in t₁..t₂, (∫ s in (0:ℝ)..σ, kf U0 S.U x σ s) := by
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    simp only [hLap, hp1]
    rw [lap_decomp hU0c hU0 S x (hsub hσ)]; ring
  have hKc : 0 ≤ (∑ i : Fin d, C1 (ev i : Sp d)) * Bsum (d := d) t₂ := by
    have h1 : 0 ≤ ∑ i : Fin d, C1 (ev i : Sp d) := Finset.sum_nonneg fun i _ => C1_nonneg _
    have h2 : 0 ≤ Bsum (d := d) t₂ := Finset.sum_nonneg fun i _ => by
      have := C1_nonneg (ev i : Sp d); have : 0 ≤ t₂ := by linarith
      positivity
    positivity
  have hFub := fubini_triangle (f := kf U0 S.U x) ht₁ ht₁₂ hKc (kf_cont hU0c hU0 S x t₂)
    (fun σ s hs hsσ hσ => kf_bd hU0c hU0 S x hs hsσ hσ)
  have hAc : ∀ (a : ℝ → ℝ), Continuous a →
      ContinuousOn (fun s => Af S.U x s (a s)) (Icc 0 t₂) := by
    intro a ha
    unfold Af
    refine ContinuousOn.mul (ha.neg.rexp.continuousOn) ?_
    exact contOn_KI_comp (X := ℝ) integrable_phi hA.contG hA.boundG (xf := fun _ => x)
      (sf := id) (af := fun s => Real.sqrt (a s)) (S := Icc 0 t₂) continuousOn_const
      (Real.continuous_sqrt.comp ha).continuousOn continuousOn_id fun s hs => hs.1
  have hinner : ∫ s in (0:ℝ)..t₂, (∫ σ in (max s t₁)..t₂, kf U0 S.U x σ s) =
      ∫ s in (0:ℝ)..t₂, (Af S.U x s (t₂ - s) - Af S.U x s (max s t₁ - s)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le (by linarith)] at hs
    exact kf_inner hU0c hU0 S x hs.1 (le_max_left _ _) (max_le hs.2 ht₁₂)
  have ht₂ : 0 ≤ t₂ := by linarith
  have hc1 := hAc (fun s => t₂ - s) (by fun_prop)
  have hc2 := hAc (fun s => max s t₁ - s) (by fun_prop)
  have hsplit2 : ∫ s in (0:ℝ)..t₂, (Af S.U x s (t₂ - s) - Af S.U x s (max s t₁ - s)) =
      (∫ s in (0:ℝ)..t₂, Af S.U x s (t₂ - s)) - ∫ s in (0:ℝ)..t₂, Af S.U x s (max s t₁ - s) :=
    intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc ht₂)
      (hc2.intervalIntegrable_of_Icc ht₂)
  have hmax : ∫ s in (0:ℝ)..t₂, Af S.U x s (max s t₁ - s) =
      (∫ s in (0:ℝ)..t₁, Af S.U x s (t₁ - s)) + ∫ s in t₁..t₂, gR (S.U x s) := by
    have i1 : IntervalIntegrable (fun s => Af S.U x s (max s t₁ - s)) volume 0 t₁ :=
      (hc2.mono (Icc_subset_Icc_right ht₁₂)).intervalIntegrable_of_Icc ht₁.le
    have i2 : IntervalIntegrable (fun s => Af S.U x s (max s t₁ - s)) volume t₁ t₂ :=
      (hc2.mono (Icc_subset_Icc_left ht₁.le)).intervalIntegrable_of_Icc ht₁₂
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht₁.le] at hs
      simp only [max_eq_right hs.2]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht₁₂] at hs
      simp only [max_eq_left hs.1, sub_self, Af, neg_zero, Real.exp_zero, one_mul,
        Real.sqrt_zero, KI_phi_zero]
  have hmild : ∀ t ≥ 0, S.U x t = Real.exp (-t) * KI (phi d) U0 x (Real.sqrt t) +
      ∫ s in (0:ℝ)..t, Af S.U x s (t - s) := fun t ht => S.mild x t ht
  rw [hsplit, hP2, hFub, hinner, hsplit2, hmax, hP1, hmild t₂ ht₂, hmild t₁ ht₁.le]
  ring

theorem hasDerivAt_time (x : Sp d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => S.U x τ)
      (∑ i : Fin d, Hf U0 S.U (ev i) x t + S.U x t - S.U x t ^ 2) t := by
  set L : ℝ → ℝ := fun σ => ∑ i : Fin d, Hf U0 S.U (ev i) x σ + S.U x σ - S.U x σ ^ 2 with hL
  have hLc : ContinuousOn L (Ioi 0) := by
    have hU := (contOn_Ux hU0c hU0 S x).mono (Ioi_subset_Ici_self)
    exact ((contOn_Lap hU0c hU0 S x).add hU).sub (hU.pow 2)
  have ht1 : 0 < t / 2 := by linarith
  have hint : IntervalIntegrable L volume (t / 2) t :=
    (hLc.mono fun σ hσ => (show (0:ℝ) < σ from lt_of_lt_of_le ht1
      (by rw [uIcc_of_le (by linarith)] at hσ; exact hσ.1))).intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    (hLc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hLc.continuousAt (Ioi_mem_nhds ht))
  have hd2 := hd.const_add (S.U x (t / 2))
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with τ hτ
  have := integrated_pde hU0c hU0 S x ht1 (le_of_lt hτ)
  simp only [hL] at this ⊢
  linarith

end Time

/-- **Existence of a regular radial solution** of U_t = ΔU + U - U² on ℝ^d with continuous
radial datum U₀ ∈ [0, 1]. -/
theorem exists_regSol (U0 : Sp d → ℝ) (hU0c : Continuous U0) (h0 : ∀ y, 0 ≤ U0 y)
    (h1 : ∀ y, U0 y ≤ 1) (hrad : ∀ (Q : Sp d ≃ₗᵢ[ℝ] Sp d) y, U0 (Q y) = U0 y) :
    Nonempty (RegSol d U0) := by
  obtain ⟨S⟩ := exists_mildSol U0 hU0c h0 h1 hrad
  have hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1 := fun y => ⟨h0 y, h1 y⟩
  exact ⟨{ S with
    V := Vf U0 S.U
    H := Hf U0 S.U
    hasDeriv_V := fun v x t ht => hasDerivAt_U hU0c hU0 S v x ht
    hasDeriv_H := fun v x t ht => hasDerivAt_V hU0c hU0 S v x ht
    cont_V := fun v => contOn_Vf hU0c hU0 S v
    cont_H := fun v => contOn_Hf hU0c hU0 S v
    hasDeriv_t := fun x t ht => hasDerivAt_time hU0c hU0 S x ht }⟩

end GrowingHost.SatExist

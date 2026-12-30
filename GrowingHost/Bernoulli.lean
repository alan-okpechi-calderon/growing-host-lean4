/-
  GrowingHost/Bernoulli.lean

  Proofs of the two Bernoulli comparison statements of `Deep.lean` from the parabolic comparison
  principle `radial_max_principle` (`MaxPrinciple.lean`):

    * `fkpp_bernoulli_supersol_proof` — same hypotheses and conclusion as
      `fkpp_bernoulli_supersol` (rev3 Theorem (bern-sup), eq:bern-sup, tex:422-427):
      û(y, t) ≤ e^{G(t)} v(y, s(t)) / (1 + I(t) v(y, s(t))),  I(t) = ∫₀ᵗ e^{G}.
    * `fkpp_bernoulli_subsol_d_proof` — same hypotheses and conclusion as
      `fkpp_bernoulli_subsol_d` (rev3 Lemma (bernoulli-sub), eq:bernoulli-sub, tex:219-224):
      e^{G_d(t)} v(y, s(t)) / (1 + A ∫₀ᵗ e^{G_d}) ≤ û(y, t).

  Method.  The heat solution v is composed with the diffusive clock s(t) = ∫₀ᵗ g⁻² (chain rule:
  ∂_t v(y, s(t)) = g(t)⁻² v_s(y, s(t)); s(t) > 0 for t > 0).
  (a) Super-solution (d = 1): U = E v(y,s)/(1 + I v(y,s)), E = e^{G}, I' = E, E' = (1 - γ)E.  Then
      U_t = g⁻² U_yy + (1 - γ)U - U² + g⁻² · 2 E I v_y² / (1 + I v)³, so w = û - U satisfies
      w_t ≤ g⁻² w_yy + w where w > 0 (using γ ≥ 0, û, U ≥ 0).
  (b) Sub-solution (d ≥ 1): first v ≤ A (comparison for the heat equation itself, a ≡ 1, K = 0);
      then U = c(t) v(y,s), c = e^{G_d}/(1 + A I), c' = (1 - dγ)c - A c², so
      U_t = g⁻²(U_yy + ((d-1)/y)U_y) + (1 - dγ)U - A c U and A c U ≥ U² (v ≤ A); w = U - û
      satisfies w_t ≤ g⁻² L w + w where w > 0.  The bound w ≤ A + 1 uses e^{G_d} ≤ 1 + I
      ((e^{G_d} - I)' = -dγ e^{G_d} ≤ 0).
  Initial traces: U(·, 0) = v(·, 0) and |U(y, t) - v(y, s(t))| ≤ ε(t) → 0 uniformly in y, while
  s(t) ↓ 0 as t ↓ 0, so the L¹_loc trace of v transfers to U (`hasInitialTrace_of_heat_comp`).
  The t = 0 case of each conclusion is the hypothesis on the datum.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MaxPrinciple
import GrowingHost.Comparison

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace GrowingHost

namespace BernoulliComp

/-! ### Primitives of functions continuous on [0, ∞) -/

lemma primitive_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t => ∫ τ in (0:ℝ)..t, f τ) (Ici 0) := by
  intro t ht
  have ht' : (0:ℝ) ≤ t := ht
  have hint : IntegrableOn f (uIcc 0 (t + 1)) := by
    rw [uIcc_of_le (by linarith)]
    exact (hf.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by linarith)] at hc
  refine (hc t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp,
    fun z hz => ⟨hz.2, le_of_lt hz.1⟩⟩

lemma primitive_hasDerivAt {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => ∫ τ in (0:ℝ)..t, f τ) (f t) t := by
  have hmem : Ici (0:ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have hint : IntervalIntegrable f volume 0 t :=
    (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
  have hsm : StronglyMeasurableAtFilter f (𝓝 t) volume := by
    have h := hf.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ici t
    rwa [nhdsWithin_eq_nhds.mpr hmem] at h
  exact intervalIntegral.integral_hasDerivAt_right hint hsm (hf.continuousAt hmem)

/-! ### The clocks -/

variable (L : GrowthLaw)

lemma diff_contOn : ContinuousOn (fun τ => (L.g τ)⁻¹ ^ 2) (Ici 0) :=
  (L.g_continuousOn.inv₀ (fun τ hτ => (L.g_pos τ hτ).ne')).pow 2

lemma gamma_contOn : ContinuousOn L.gamma (Ici 0) := by
  show ContinuousOn (fun t => L.g' t / L.g t) (Ici 0)
  exact L.g'_cont.div L.g_continuousOn (fun t ht => (L.g_pos t ht).ne')

lemma s_contOn : ContinuousOn L.s (Ici 0) := primitive_continuousOn (diff_contOn L)

lemma s_pos {t : ℝ} (ht : 0 < t) : 0 < L.s t := by
  unfold GrowthLaw.s
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ ht
  · exact ((diff_contOn L).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
  · intro x hx
    have := L.g_pos x hx.1.le
    positivity

lemma s_tendsto : Tendsto L.s (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (s_contOn L 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rwa [L.s_zero] at h
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact s_pos L ht

lemma Gd_contOn (d : ℕ) : ContinuousOn (L.Gd d) (Ici 0) := fun _ ht =>
  (L.hasDerivAt_Gd d ht).continuousAt.continuousWithinAt

lemma expGd_contOn (d : ℕ) : ContinuousOn (fun τ => Real.exp (L.Gd d τ)) (Ici 0) :=
  continuous_exp.comp_continuousOn (Gd_contOn L d)

/-- I_d(t) = ∫₀ᵗ e^{G_d}. -/
def primI (d : ℕ) (t : ℝ) : ℝ := ∫ τ in (0:ℝ)..t, Real.exp (L.Gd d τ)

lemma primI_contOn (d : ℕ) : ContinuousOn (primI L d) (Ici 0) :=
  primitive_continuousOn (expGd_contOn L d)

lemma primI_hasDerivAt (d : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primI L d) (Real.exp (L.Gd d t)) t :=
  primitive_hasDerivAt (expGd_contOn L d) ht

lemma primI_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ primI L d t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => (exp_pos _).le)

lemma primI_zero (d : ℕ) : primI L d 0 = 0 := by simp [primI]

lemma expGd_hasDerivAt (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ => Real.exp (L.Gd d τ))
      (Real.exp (L.Gd d t) * (1 - (d : ℝ) * L.gamma t)) t :=
  (L.hasDerivAt_Gd d ht).exp

/-- e^{G_d(t)} ≤ 1 + I_d(t) for t ≥ 0, since (e^{G_d} - I_d)' = -dγ e^{G_d} ≤ 0. -/
lemma expGd_le (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : Real.exp (L.Gd d t) ≤ 1 + primI L d t := by
  set f : ℝ → ℝ := fun τ => Real.exp (L.Gd d τ) - primI L d τ with hf
  have hfc : ContinuousOn f (Ici 0) := (expGd_contOn L d).sub (primI_contOn L d)
  have hderiv : ∀ τ > 0, HasDerivAt f
      (Real.exp (L.Gd d τ) * (1 - (d : ℝ) * L.gamma τ) - Real.exp (L.Gd d τ)) τ :=
    fun τ hτ => (expGd_hasDerivAt L d hτ.le).sub (primI_hasDerivAt L d hτ)
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hfc
    · intro τ hτ
      rw [interior_Ici] at hτ
      exact (hderiv τ hτ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      have hτ' : 0 < τ := hτ
      rw [(hderiv τ hτ').deriv]
      have hE := exp_pos (L.Gd d τ)
      have hγ := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (L.gamma_nonneg hτ'.le)
      nlinarith
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hf0 : f 0 = 1 := by simp [hf, primI_zero, L.Gd_zero]
  simp only [hf] at h hf0
  linarith

/-! ### Lifting continuity to [0, ∞) × (0, ∞) -/

lemma mapsTo_snd : Set.MapsTo Prod.snd (Ici (0:ℝ) ×ˢ Ioi (0:ℝ)) (Ici 0) :=
  fun _ hp => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hp.2))

lemma liftT {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => f p.2) (Ici 0 ×ˢ Ioi 0) :=
  hf.comp continuous_snd.continuousOn mapsTo_snd

lemma liftH {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ioi 0)) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1 (L.s p.2)) (Ici 0 ×ˢ Ioi 0) := by
  have hφ : ContinuousOn (fun p : ℝ × ℝ => (p.1, L.s p.2)) (Ici 0 ×ˢ Ioi 0) :=
    continuousOn_fst.prodMk (liftT (s_contOn L))
  refine hf.comp hφ ?_
  intro p hp
  exact ⟨hp.1, s_pos L hp.2⟩

/-! ### Transfer of the initial trace through the clock -/

/-- If `U(·, 0) = v(·, 0)` and `|U(y, t) - v(y, s(t))| ≤ ε(t) → 0` uniformly in y ≥ 0, then the
L¹_loc initial trace of the heat solution v transfers to `U`. -/
lemma hasInitialTrace_of_heat_comp {d : ℕ} (heat : RadialHeatSol d) (U : ℝ → ℝ → ℝ)
    (ε : ℝ → ℝ) (hU0 : ∀ y ≥ 0, U y 0 = heat.v y 0) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ t > 0, ∀ y ≥ 0, |U y t - heat.v y (L.s t)| ≤ ε t) : HasInitialTrace U := by
  intro R hR
  obtain ⟨hv0, hvt⟩ := heat.trace R hR
  have hint0 : IntegrableOn (fun y => U y 0) (Icc 0 R) :=
    hv0.congr_fun (fun y hy => (hU0 y hy.1).symm) measurableSet_Icc
  refine ⟨hint0, ?_⟩
  have hcomp : Tendsto (fun t => ∫ y in Icc (0:ℝ) R, |heat.v y (L.s t) - heat.v y 0|)
      (𝓝[>] 0) (𝓝 0) := hvt.comp (s_tendsto L)
  have hup : Tendsto (fun t => volume.real (Icc (0:ℝ) R) * ε t +
      ∫ y in Icc (0:ℝ) R, |heat.v y (L.s t) - heat.v y 0|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hε.const_mul (volume.real (Icc (0:ℝ) R))).add hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun t =>
      setIntegral_nonneg measurableSet_Icc (fun y _ => abs_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hvs : IntegrableOn (fun y => heat.v y (L.s t)) (Icc 0 R) := by
      have hsl : ContinuousOn (fun y => heat.v y (L.s t)) (Ici 0) :=
        heat.cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun y hy => ⟨hy, s_pos L ht⟩)
      exact (hsl.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
    have hi : IntegrableOn (fun y => |heat.v y (L.s t) - heat.v y 0|) (Icc 0 R) :=
      (hvs.sub hv0).abs
    have hci : IntegrableOn (fun _ : ℝ => ε t) (Icc 0 R) :=
      integrableOn_const (by simp)
    have hsplit : (∫ y in Icc (0:ℝ) R, (ε t + |heat.v y (L.s t) - heat.v y 0|)) =
        volume.real (Icc (0:ℝ) R) * ε t +
          ∫ y in Icc (0:ℝ) R, |heat.v y (L.s t) - heat.v y 0| := by
      rw [integral_add hci hi, setIntegral_const, smul_eq_mul]
    rw [← hsplit]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) (hci.add hi) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    have h1 := hbound t ht y hy.1
    have h2 : |U y t - U y 0| ≤ |U y t - heat.v y (L.s t)| + |heat.v y (L.s t) - U y 0| :=
      abs_sub_le _ _ _
    rw [hU0 y hy.1] at h2
    show |U y t - U y 0| ≤ ε t + |heat.v y (L.s t) - heat.v y 0|
    rw [hU0 y hy.1]
    linarith

/-! ### The heat solution composed with the clock -/

lemma heat_comp_hasDerivAt_t {d : ℕ} (heat : RadialHeatSol d) {y t : ℝ} (hy : 0 ≤ y)
    (ht : 0 < t) :
    HasDerivAt (fun τ => heat.v y (L.s τ)) (heat.v_s y (L.s t) * (L.g t)⁻¹ ^ 2) t :=
  (heat.hasDeriv_s y hy (L.s t) (s_pos L ht)).comp t (L.hasDerivAt_s ht)

/-- Comparison for the heat equation itself: a heat solution with v(·, 0) ≤ A stays ≤ A. -/
lemma heat_le_of_init {d : ℕ} (hd : 0 < d) (heat : RadialHeatSol d) {A : ℝ}
    (h0 : ∀ y ≥ 0, heat.v y 0 ≤ A) : ∀ y ≥ 0, ∀ σ ≥ 0, heat.v y σ ≤ A := by
  obtain ⟨Mv, _, hvM⟩ := heat.bdd
  have hmp := radial_max_principle hd (fun _ => (1:ℝ)) (A := 1) (K := 0) (B := Mv - A)
    (fun _ _ => ⟨one_pos, le_rfl⟩)
    (fun y σ => heat.v y σ - A) heat.v_s heat.v_y heat.v_yy
    (fun y hy σ hσ => by have := hvM y hy σ hσ.le; linarith)
    (heat.cont.sub continuousOn_const) heat.cont_s heat.cont_y heat.cont_yy
    (fun y hy σ hσ => (heat.hasDeriv_s y hy σ hσ).sub_const A)
    (fun y hy σ hσ => (heat.hasDeriv_y y hy σ hσ).sub_const A)
    heat.hasDeriv_yy heat.neumann
    (fun y hy σ hσ _ => by rw [heat.pde y hy σ hσ]; simp)
    (hinit_of_initialTrace heat.trace (hasInitialTrace_of_time (V := fun _ => A)
      tendsto_const_nhds) heat.cont continuousOn_const (fun y hy => h0 y hy))
  intro y hy σ hσ
  rcases hσ.eq_or_lt with h | h
  · subst h; exact h0 y hy
  · have := hmp y hy σ h
    linarith

end BernoulliComp

open BernoulliComp in
/-- **rev3 Lemma (bernoulli-sub)**: proof of `fkpp_bernoulli_subsol_d` (statement copied verbatim
from `Deep.lean`). -/
theorem fkpp_bernoulli_subsol_d_proof (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    {A : ℝ} (hA : 0 < A) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ A)
    (heat : RadialHeatSol d) (hv_init : ∀ y ≥ 0, heat.v y 0 = sol.uHat y 0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      Real.exp (L.Gd d t) * heat.v y (L.s t) /
        (1 + A * ∫ τ in (0 : ℝ)..t, Real.exp (L.Gd d τ)) ≤ sol.uHat y t := by
  -- v ≤ A
  have hvA : ∀ y ≥ 0, ∀ σ ≥ 0, heat.v y σ ≤ A :=
    heat_le_of_init hd heat (fun y hy => by rw [hv_init y hy]; exact hinit y hy)
  obtain ⟨Mv, hMv, hvM⟩ := heat.bdd
  have hsnn : ∀ t ≥ 0, 0 ≤ L.s t := fun t ht => L.s_nonneg ht
  -- the factor c(t) = e^{G_d(t)} / (1 + A I_d(t))
  have hDn : ∀ t ≥ 0, 0 < 1 + A * primI L d t := fun t ht => by
    have := primI_nonneg L d ht; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t => Real.exp (L.Gd d t) / (1 + A * primI L d t) :=
    ⟨_, rfl⟩
  have hc_cont : ContinuousOn c (Ici 0) := by
    rw [hc]
    exact (expGd_contOn L d).div (continuousOn_const.add (continuousOn_const.mul
      (primI_contOn L d))) (fun t ht => (hDn t ht).ne')
  have hc_d : ∀ t > 0, HasDerivAt c ((1 - (d : ℝ) * L.gamma t) * c t - A * c t ^ 2) t := by
    intro t ht
    have h1 := expGd_hasDerivAt L d ht.le
    have h2 : HasDerivAt (fun τ => 1 + A * primI L d τ) (A * Real.exp (L.Gd d t)) t :=
      ((primI_hasDerivAt L d ht).const_mul A).const_add 1
    rw [hc]
    refine (h1.div h2 (hDn t ht.le).ne').congr_deriv ?_
    have := (hDn t ht.le).ne'
    field_simp
  have hc_nn : ∀ t ≥ 0, 0 ≤ c t := fun t ht => by
    rw [hc]; exact div_nonneg (exp_pos _).le (hDn t ht).le
  have hc0 : c 0 = 1 := by rw [hc]; simp [primI_zero, L.Gd_zero]
  have hc_le : ∀ t ≥ 0, c t * A ≤ A + 1 := by
    intro t ht
    have hE := expGd_le L d ht
    have hI := primI_nonneg L d ht
    have hEp := exp_pos (L.Gd d t)
    rw [hc]
    show Real.exp (L.Gd d t) / (1 + A * primI L d t) * A ≤ A + 1
    rw [div_mul_eq_mul_div, div_le_iff₀ (hDn t ht)]
    nlinarith [mul_nonneg (mul_nonneg hA.le hA.le) hI]
  have hc'cont : ContinuousOn (fun t => (1 - (d : ℝ) * L.gamma t) * c t - A * c t ^ 2) (Ici 0) :=
    ((continuousOn_const.sub (continuousOn_const.mul (gamma_contOn L))).mul hc_cont).sub
      (continuousOn_const.mul (hc_cont.pow 2))
  -- initial trace of U = c v(·, s)
  have hUtr : HasInitialTrace (fun y t => c t * heat.v y (L.s t)) := by
    refine hasInitialTrace_of_heat_comp L heat _ (fun t => Mv * |c t - 1|) ?_ ?_ ?_
    · intro y _
      simp [hc0, L.s_zero]
    · have h := (hc_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [hc0] at h
      simpa using ((h.sub_const 1).abs).const_mul Mv
    · intro t ht y hy
      have hV0 := heat.nonneg y hy (L.s t) (hsnn t ht.le)
      have hVM := hvM y hy (L.s t) (hsnn t ht.le)
      rw [show c t * heat.v y (L.s t) - heat.v y (L.s t) = (c t - 1) * heat.v y (L.s t) by ring,
        abs_mul, abs_of_nonneg hV0, mul_comm Mv]
      exact mul_le_mul_of_nonneg_left hVM (abs_nonneg _)
  have hUcont : ContinuousOn (fun p : ℝ × ℝ => c p.2 * heat.v p.1 (L.s p.2)) (Ici 0 ×ˢ Ioi 0) :=
    (liftT hc_cont).mul (liftH L heat.cont)
  obtain ⟨Mb, _, hbdd⟩ := sol.bdd
  have hmp := radial_max_principle hd (fun t => (L.g t)⁻¹ ^ 2) (A := 1) (K := 1) (B := A + 1)
    (fun t ht => L.diffCoef_mem ht.le)
    (fun y t => c t * heat.v y (L.s t) - sol.uHat y t)
    (fun y t => ((1 - (d : ℝ) * L.gamma t) * c t - A * c t ^ 2) * heat.v y (L.s t) +
      c t * (heat.v_s y (L.s t) * (L.g t)⁻¹ ^ 2) - sol.uHat_t y t)
    (fun y t => c t * heat.v_y y (L.s t) - sol.uHat_y y t)
    (fun y t => c t * heat.v_yy y (L.s t) - sol.uHat_yy y t)
    (fun y hy t ht => by
      have h1 := sol.nonneg y hy t ht.le
      have h2 := hvA y hy (L.s t) (hsnn t ht.le)
      have h3 := hc_le t ht.le
      have h4 := hc_nn t ht.le
      have h5 : c t * heat.v y (L.s t) ≤ c t * A := mul_le_mul_of_nonneg_left h2 h4
      linarith)
    (hUcont.sub sol.cont)
    ((((liftT hc'cont).mul (liftH L heat.cont)).add
      ((liftT hc_cont).mul ((liftH L heat.cont_s).mul (liftT (diff_contOn L))))).sub sol.cont_t)
    (((liftT hc_cont).mul (liftH L heat.cont_y)).sub sol.cont_y)
    (((liftT hc_cont).mul (liftH L heat.cont_yy)).sub sol.cont_yy)
    (fun y hy t ht => ((hc_d t ht).mul (heat_comp_hasDerivAt_t L heat hy ht)).sub
      (sol.hasDeriv_t y hy t ht))
    (fun y hy t ht => ((heat.hasDeriv_y y hy (L.s t) (s_pos L ht)).const_mul (c t)).sub
      (sol.hasDeriv_y y hy t ht))
    (fun y hy t ht => ((heat.hasDeriv_yy y hy (L.s t) (s_pos L ht)).const_mul (c t)).sub
      (sol.hasDeriv_yy y hy t ht))
    (fun t ht => by simp [heat.neumann (L.s t) (s_pos L ht), sol.neumann t ht])
    (fun y hy t ht hw => by
      have hσ := s_pos L ht
      have hpu := sol.pde y hy t ht
      have hpv := heat.pde y hy (L.s t) hσ
      have hV0 := heat.nonneg y hy.le (L.s t) hσ.le
      have hVA := hvA y hy.le (L.s t) hσ.le
      have hu0 := sol.nonneg y hy.le t ht.le
      have hc0' := hc_nn t ht.le
      have hγ0 : 0 ≤ (d : ℝ) * L.gamma t := mul_nonneg (Nat.cast_nonneg d) (L.gamma_nonneg ht.le)
      have k1 := mul_nonneg hγ0 hw.le
      have k2 : 0 ≤ c t ^ 2 * heat.v y (L.s t) * (A - heat.v y (L.s t)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hV0) (by linarith)
      have k3 := mul_nonneg hw.le (add_nonneg (mul_nonneg hc0' hV0) hu0)
      rw [hpu, hpv]
      linear_combination k1 + k2 + k3)
    (hinit_of_initialTrace hUtr sol.trace hUcont sol.cont
      (fun y hy => by simp [hc0, L.s_zero, hv_init y hy]))
  intro y hy t ht
  have hfinal : c t * heat.v y (L.s t) ≤ sol.uHat y t := by
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0; simp [hc0, L.s_zero, hv_init y hy]
    · have := hmp y hy t hpos
      beta_reduce at this
      linarith
  rw [hc] at hfinal
  rw [mul_div_right_comm]
  exact hfinal


open BernoulliComp in
/-- **rev3 Theorem (bern-sup)**: proof of `fkpp_bernoulli_supersol` (statement copied verbatim
from `Deep.lean`). -/
theorem fkpp_bernoulli_supersol_proof (L : GrowthLaw) (sol : FKPPSol L 1)
    (heat : RadialHeatSol 1) (hv_init : ∀ y ≥ 0, sol.uHat y 0 ≤ heat.v y 0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      sol.uHat y t ≤
        Real.exp (L.G t) * heat.v y (L.s t) /
          (1 + (∫ τ in (0 : ℝ)..t, Real.exp (L.G τ)) * heat.v y (L.s t)) := by
  obtain ⟨Mv, hMv, hvM⟩ := heat.bdd
  have hsnn : ∀ t ≥ 0, 0 ≤ L.s t := fun t ht => L.s_nonneg ht
  -- E = e^{G}, I = ∫₀ᵗ e^{G}
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => Real.exp (L.Gd 1 t) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, I = primI L 1 := ⟨_, rfl⟩
  have hE_cont : ContinuousOn E (Ici 0) := by rw [hE]; exact expGd_contOn L 1
  have hI_cont : ContinuousOn I (Ici 0) := by rw [hI]; exact primI_contOn L 1
  have hE_d : ∀ t > 0, HasDerivAt E (E t * (1 - L.gamma t)) t := by
    intro t ht
    rw [hE]
    exact (expGd_hasDerivAt L 1 ht.le).congr_deriv (by simp)
  have hI_d : ∀ t > 0, HasDerivAt I (E t) t := by
    intro t ht; rw [hI, hE]; exact primI_hasDerivAt L 1 ht
  have hE_pos : ∀ t, 0 < E t := fun t => by rw [hE]; exact exp_pos _
  have hI_nn : ∀ t ≥ 0, 0 ≤ I t := fun t ht => by rw [hI]; exact primI_nonneg L 1 ht
  have hE0 : E 0 = 1 := by rw [hE]; simp [L.Gd_zero]
  have hI0 : I 0 = 0 := by rw [hI]; exact primI_zero L 1
  have hγ_cont := gamma_contOn L
  -- positivity of the denominator 1 + I v(y, s)
  have hD : ∀ y ≥ 0, ∀ t ≥ 0, 0 < 1 + I t * heat.v y (L.s t) := fun y hy t ht => by
    have := mul_nonneg (hI_nn t ht) (heat.nonneg y hy (L.s t) (hsnn t ht)); linarith
  have hDc : ContinuousOn (fun p : ℝ × ℝ => 1 + I p.2 * heat.v p.1 (L.s p.2)) (Ici 0 ×ˢ Ioi 0) :=
    continuousOn_const.add ((liftT hI_cont).mul (liftH L heat.cont))
  have hDne : ∀ p ∈ Ici (0:ℝ) ×ˢ Ioi (0:ℝ), 1 + I p.2 * heat.v p.1 (L.s p.2) ≠ 0 :=
    fun p hp => (hD p.1 hp.1 p.2 (le_of_lt hp.2)).ne'
  have hDne2 : ∀ p ∈ Ici (0:ℝ) ×ˢ Ioi (0:ℝ), (1 + I p.2 * heat.v p.1 (L.s p.2)) ^ 2 ≠ 0 :=
    fun p hp => pow_ne_zero 2 (hDne p hp)
  have hDne3 : ∀ p ∈ Ici (0:ℝ) ×ˢ Ioi (0:ℝ), (1 + I p.2 * heat.v p.1 (L.s p.2)) ^ 3 ≠ 0 :=
    fun p hp => pow_ne_zero 3 (hDne p hp)
  -- the super-solution U = E v / (1 + I v)
  have hUcont : ContinuousOn
      (fun p : ℝ × ℝ => E p.2 * heat.v p.1 (L.s p.2) / (1 + I p.2 * heat.v p.1 (L.s p.2)))
      (Ici 0 ×ˢ Ioi 0) :=
    ((liftT hE_cont).mul (liftH L heat.cont)).div hDc hDne
  have hUnn : ∀ y ≥ 0, ∀ t ≥ 0,
      0 ≤ E t * heat.v y (L.s t) / (1 + I t * heat.v y (L.s t)) := fun y hy t ht =>
    div_nonneg (mul_nonneg (hE_pos t).le (heat.nonneg y hy (L.s t) (hsnn t ht))) (hD y hy t ht).le
  have hUtr : HasInitialTrace
      (fun y t => E t * heat.v y (L.s t) / (1 + I t * heat.v y (L.s t))) := by
    refine hasInitialTrace_of_heat_comp L heat _ (fun t => Mv * |E t - 1| + I t * Mv ^ 2) ?_ ?_ ?_
    · intro y _
      simp [hE0, hI0, L.s_zero]
    · have h1 := (hE_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have h2 := (hI_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [hE0] at h1
      rw [hI0] at h2
      simpa using (((h1.sub_const 1).abs).const_mul Mv).add (h2.mul_const (Mv ^ 2))
    · intro t ht y hy
      have hV0 := heat.nonneg y hy (L.s t) (hsnn t ht.le)
      have hVM := hvM y hy (L.s t) (hsnn t ht.le)
      have hDt := hD y hy t ht.le
      have hIt := hI_nn t ht.le
      set V := heat.v y (L.s t)
      have heq : E t * V / (1 + I t * V) - V = (V * (E t - 1) - I t * V ^ 2) / (1 + I t * V) := by
        field_simp; ring
      rw [heq, abs_div, abs_of_pos hDt, div_le_iff₀ hDt]
      have hn : |V * (E t - 1) - I t * V ^ 2| ≤ Mv * |E t - 1| + I t * Mv ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hV0, abs_of_nonneg (mul_nonneg hIt (sq_nonneg V))]
        have := mul_le_mul_of_nonneg_right hVM (abs_nonneg (E t - 1))
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV0 hVM 2) hIt
        linarith
      have hε0 : 0 ≤ Mv * |E t - 1| + I t * Mv ^ 2 := by positivity
      nlinarith [mul_nonneg hε0 (mul_nonneg hIt hV0)]
  obtain ⟨Mb, _, hbdd⟩ := sol.bdd
  have hmp := radial_max_principle (d := 1) one_pos (fun t => (L.g t)⁻¹ ^ 2) (A := 1) (K := 1)
    (B := Mb) (fun t ht => L.diffCoef_mem ht.le)
    (fun y t => sol.uHat y t - E t * heat.v y (L.s t) / (1 + I t * heat.v y (L.s t)))
    (fun y t => sol.uHat_t y t -
      ((1 - L.gamma t) * (E t * heat.v y (L.s t) / (1 + I t * heat.v y (L.s t))) -
        (E t * heat.v y (L.s t) / (1 + I t * heat.v y (L.s t))) ^ 2 +
        E t * (heat.v_s y (L.s t) * (L.g t)⁻¹ ^ 2) / (1 + I t * heat.v y (L.s t)) ^ 2))
    (fun y t => sol.uHat_y y t - E t * heat.v_y y (L.s t) / (1 + I t * heat.v y (L.s t)) ^ 2)
    (fun y t => sol.uHat_yy y t -
      (E t * heat.v_yy y (L.s t) / (1 + I t * heat.v y (L.s t)) ^ 2 -
        2 * E t * I t * heat.v_y y (L.s t) ^ 2 / (1 + I t * heat.v y (L.s t)) ^ 3))
    (fun y hy t ht => by
      have h1 := hbdd y hy t ht.le
      have h2 := hUnn y hy t ht.le
      linarith)
    (sol.cont.sub hUcont)
    (sol.cont_t.sub ((((continuousOn_const.sub (liftT hγ_cont)).mul hUcont).sub (hUcont.pow 2)).add
      (((liftT hE_cont).mul ((liftH L heat.cont_s).mul (liftT (diff_contOn L)))).div
        (hDc.pow 2) hDne2)))
    (sol.cont_y.sub (((liftT hE_cont).mul (liftH L heat.cont_y)).div (hDc.pow 2) hDne2))
    (sol.cont_yy.sub ((((liftT hE_cont).mul (liftH L heat.cont_yy)).div (hDc.pow 2) hDne2).sub
      ((((continuousOn_const.mul (liftT hE_cont)).mul (liftT hI_cont)).mul
        ((liftH L heat.cont_y).pow 2)).div (hDc.pow 3) hDne3)))
    (fun y hy t ht => by
      have hV := heat_comp_hasDerivAt_t L heat hy ht
      have hDt := hD y hy t ht.le
      have hden : HasDerivAt (fun τ => 1 + I τ * heat.v y (L.s τ))
          (E t * heat.v y (L.s t) + I t * (heat.v_s y (L.s t) * (L.g t)⁻¹ ^ 2)) t :=
        ((hI_d t ht).mul hV).const_add 1
      refine (sol.hasDeriv_t y hy t ht).sub ((((hE_d t ht).mul hV).div hden hDt.ne').congr_deriv ?_)
      simp only [Pi.mul_apply]
      field_simp
      ring)
    (fun y hy t ht => by
      have hv := heat.hasDeriv_y y hy (L.s t) (s_pos L ht)
      have hDt := hD y hy t ht.le
      refine (sol.hasDeriv_y y hy t ht).sub
        (((hv.const_mul (E t)).div ((hv.const_mul (I t)).const_add 1) hDt.ne').congr_deriv ?_)
      try simp only [Pi.mul_apply, Pi.pow_apply]
      field_simp
      ring)
    (fun y hy t ht => by
      have hσ := s_pos L ht
      have hv : HasDerivAt (fun r => heat.v r (L.s t)) (heat.v_y y (L.s t)) y :=
        (heat.hasDeriv_y y hy.le (L.s t) hσ).hasDerivAt (Ici_mem_nhds hy)
      have hvy := heat.hasDeriv_yy y hy (L.s t) hσ
      have hDt := hD y hy.le t ht.le
      refine (sol.hasDeriv_yy y hy t ht).sub
        (((hvy.const_mul (E t)).div (((hv.const_mul (I t)).const_add 1).pow 2)
          (pow_ne_zero 2 hDt.ne')).congr_deriv ?_)
      simp only [Pi.pow_apply]
      field_simp
      ring)
    (fun t ht => by simp [heat.neumann (L.s t) (s_pos L ht), sol.neumann t ht])
    (fun y hy t ht hw => by
      have hσ := s_pos L ht
      have hpu := sol.pde y hy t ht
      have hpv := heat.pde y hy (L.s t) hσ
      simp only [Nat.cast_one, sub_self, zero_div, zero_mul, add_zero, one_mul] at hpu hpv ⊢
      have hV0 := heat.nonneg y hy.le (L.s t) hσ.le
      have hu0 := sol.nonneg y hy.le t ht.le
      have hDt := hD y hy.le t ht.le
      have hU0 := hUnn y hy.le t ht.le
      have ha := (L.diffCoef_mem ht.le).1
      have hQ : 0 ≤ 2 * E t * I t * heat.v_y y (L.s t) ^ 2 / (1 + I t * heat.v y (L.s t)) ^ 3 :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hE_pos t).le)
          (hI_nn t ht.le)) (sq_nonneg _)) (pow_pos hDt 3).le
      have k1 := mul_nonneg (L.gamma_nonneg ht.le) hw.le
      have k2 := mul_nonneg hw.le (add_nonneg hu0 hU0)
      have k3 := mul_nonneg ha.le hQ
      rw [hpu, hpv]
      linear_combination k1 + k2 + k3)
    (hinit_of_initialTrace sol.trace hUtr sol.cont hUcont
      (fun y hy => by simpa [hE0, hI0, L.s_zero] using hv_init y hy))
  intro y hy t ht
  have hfinal : sol.uHat y t ≤ E t * heat.v y (L.s t) / (1 + I t * heat.v y (L.s t)) := by
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0; simpa [hE0, hI0, L.s_zero] using hv_init y hy
    · have := hmp y hy t hpos
      beta_reduce at this
      linarith
  rw [hE, hI] at hfinal
  exact hfinal


end GrowingHost

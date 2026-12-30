/-
  GrowingHost/SatEstMain.lean

  Static radial Fisher–KPP solution with the interior a-priori estimate.

  The regular solution of SatExist* is built explicitly (`regSolOf`), so that its gradient and
  Hessian fields are the Duhamel formulas `Vf`, `Hf` of SatExistGrad / SatExistHess.  Then:
  * u = Z, p = Z_r, q = Z_rr, w = Z_σ along the ray r e₀ are bounded for σ ≥ 1, uniformly in r
    (`abs_Vf_le'`, `abs_Hf_le'` of SatEstBound; |Z - Z²| ≤ 1);
  * q has a spatial modulus of continuity, uniform in σ ≥ 1 (`Hf_mod`);
  * the interpolation lemmas of SatEstInterp give the time moduli of p and q, and Lipschitz
    bounds give those of u;
  * on r ≥ 1, Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z² (`RegSol.lap_radial`), which is uniformly
    continuous as a combination of bounded uniformly continuous fields.
  This is `StaticInteriorEst d Z` with R₀ = T₀ = 1.

  Main results:
  * `static_exists_est`: same hypotheses and conclusions as `SatExist.static_exists`, plus
    `SatConv.StaticInteriorEst d Z`;
  * `static_exists_est_of_sol`: the same for the datum Z₀(r) = û(r / g_∞, t₀) of `hstat`
    (as `SatExist.static_exists_of_sol`);
  * `hstat_exists_est`: the existence half of `hstat` (as `SatExist.hstat_exists`), plus
    `StaticInteriorEst`.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatEstBound
import GrowingHost.SatEstInterp
import GrowingHost.SatExistRadial
import GrowingHost.SatConvCompact

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatEst

open GrowingHost.SatExist GrowingHost.SatRadial

variable {d : ℕ}

/-- The regular solution of `exists_regSol`, with explicit gradient and Hessian fields. -/
def regSolOf {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
    (S : MildSol d U0) : RegSol d U0 :=
  { S with
    V := Vf U0 S.U
    H := Hf U0 S.U
    hasDeriv_V := fun v x _ ht => hasDerivAt_U hU0c hU0 S v x ht
    hasDeriv_H := fun v x _ ht => hasDerivAt_V hU0c hU0 S v x ht
    cont_V := fun v => contOn_Vf hU0c hU0 S v
    cont_H := fun v => contOn_Hf hU0c hU0 S v
    hasDeriv_t := fun x _ ht => hasDerivAt_time hU0c hU0 S x ht }

/-- A Lipschitz bound in time gives a uniform time modulus. -/
lemma time_mod_of_lip {f : ℝ → ℝ → ℝ} {R0 T0 A : ℝ}
    (h : ∀ r t t', T0 ≤ t → T0 ≤ t' → |f r t - f r t'| ≤ A * |t - t'|) :
    ∀ ε > 0, ∃ δ > 0, ∀ r t t', R0 ≤ r → T0 ≤ t → T0 ≤ t' → |t - t'| < δ →
      |f r t - f r t'| < ε := by
  intro ε hε
  refine ⟨ε / (|A| + 1), by positivity, fun r t t' _ ht ht' htt => ?_⟩
  calc |f r t - f r t'| ≤ A * |t - t'| := h r t t' ht ht'
    _ ≤ |A| * |t - t'| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ ≤ |A| * (ε / (|A| + 1)) := by gcongr
    _ < ε := by
        rw [show |A| * (ε / (|A| + 1)) = ε * (|A| / (|A| + 1)) by field_simp]
        have : |A| / (|A| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith

/-- `UCon` only depends on the values in the region. -/
lemma UCon.congr {f g : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : UCon f R0 T0)
    (hfg : ∀ r ≥ R0, ∀ t ≥ T0, f r t = g r t) : UCon g R0 T0 := by
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := hf ε hε
  refine ⟨δ, hδ, fun r r' t t' hr hr' ht ht' hrr htt => ?_⟩
  rw [← hfg r hr t ht, ← hfg r' hr' t' ht']
  exact hm r r' t t' hr hr' ht ht' hrr htt

lemma isq_le_one {t : ℝ} (ht : 1 ≤ t) : (Real.sqrt t)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ht)

lemma norm_smul_sub_smul (e : Sp d) (he : ‖e‖ = 1) (r r' : ℝ) :
    ‖r • e - r' • e‖ = |r - r'| := by
  rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]

section Profile

variable {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
  (S : MildSol d U0)
include hU0c hU0

/-- Uniform bound for the Hessian field for t ≥ 1. -/
def Hb (v : Sp d) : ℝ := C2 v + 2 * C1 v ^ 2 * (4 * Real.sqrt 2 + Gh ^ 2)

omit hU0c hU0 in
lemma Hb_nonneg (v : Sp d) : 0 ≤ Hb v := by
  unfold Hb; have := C1_nonneg v; have := C2_nonneg v; positivity

lemma abs_Hf_le_Hb (v x : Sp d) {t : ℝ} (ht : 1 ≤ t) : |Hf U0 S.U v x t| ≤ Hb v := by
  refine (abs_Hf_le' hU0c hU0 S v x (one_pos.trans_le ht)).trans ?_
  unfold Hb
  have := C2_nonneg v
  have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  nlinarith

lemma abs_Vf_le_one (v x : Sp d) {t : ℝ} (ht : 1 ≤ t) :
    |Vf U0 S.U v x t| ≤ C1 v * (1 + Gh) := by
  refine (abs_Vf_le' hU0c hU0 S v x (one_pos.trans_le ht)).trans ?_
  have := C1_nonneg v
  have := isq_le_one ht
  gcongr

/-- **Interior estimate for the constructed static solution** (R₀ = T₀ = 1). -/
theorem profile_interiorEst (hd : 0 < d) :
    SatConv.StaticInteriorEst d ((regSolOf hU0c hU0 S).profile hd) := by
  set e0 : Sp d := ev ⟨0, hd⟩ with he0
  have he0n : ‖e0‖ = 1 := norm_ev _
  set u : ℝ → ℝ → ℝ := fun r t => S.U (r • e0) t with hu
  set p : ℝ → ℝ → ℝ := fun r t => Vf U0 S.U e0 (r • e0) t with hp
  set q : ℝ → ℝ → ℝ := fun r t => Hf U0 S.U e0 (r • e0) t with hq
  set w : ℝ → ℝ → ℝ := fun r t =>
    ∑ i : Fin d, Hf U0 S.U (ev i) (r • e0) t + u r t - u r t ^ 2 with hw
  set Mp : ℝ := C1 e0 * (1 + Gh) with hMp
  set Mq : ℝ := Hb e0 with hMq
  set Mw : ℝ := ∑ i : Fin d, Hb (ev i) + 1 with hMw
  have hMp0 : 0 ≤ Mp := by have := C1_nonneg e0; have := Gh_pos; positivity
  have hMq0 : 0 ≤ Mq := Hb_nonneg e0
  have hMw0 : 0 ≤ Mw := by
    have := Finset.sum_nonneg fun (i : Fin d) (_ : i ∈ Finset.univ) => Hb_nonneg (ev i : Sp d)
    linarith
  -- derivatives
  have hup : ∀ r, ∀ t ≥ (1:ℝ), HasDerivAt (fun r => u r t) (p r t) r := fun r t ht =>
    (regSolOf hU0c hU0 S).hasDerivAt_ray e0 (one_pos.trans_le ht) r
  have hpq : ∀ r, ∀ t ≥ (1:ℝ), HasDerivAt (fun r => p r t) (q r t) r := fun r t ht =>
    (regSolOf hU0c hU0 S).hasDerivAt_ray_V e0 (one_pos.trans_le ht) r
  have huw : ∀ r, ∀ t ≥ (1:ℝ), HasDerivAt (fun τ => u r τ) (w r t) t := fun r t ht =>
    hasDerivAt_time hU0c hU0 S (r • e0) (one_pos.trans_le ht)
  -- bounds
  have hu01 : ∀ r, ∀ t ≥ (1:ℝ), 0 ≤ u r t ∧ u r t ≤ 1 := fun r t ht =>
    ⟨S.nonneg _ t (zero_le_one.trans ht), S.le_one _ t (zero_le_one.trans ht)⟩
  have hub : ∀ r, ∀ t ≥ (1:ℝ), |u r t| ≤ 1 := fun r t ht => by
    rw [abs_le]; constructor <;> linarith [(hu01 r t ht).1, (hu01 r t ht).2]
  have hpb : ∀ r, ∀ t ≥ (1:ℝ), |p r t| ≤ Mp := fun r t ht => abs_Vf_le_one hU0c hU0 S e0 _ ht
  have hqb : ∀ r, ∀ t ≥ (1:ℝ), |q r t| ≤ Mq := fun r t ht => abs_Hf_le_Hb hU0c hU0 S e0 _ ht
  have hwb : ∀ r, ∀ t ≥ (1:ℝ), |w r t| ≤ Mw := by
    intro r t ht
    have h1 : |∑ i : Fin d, Hf U0 S.U (ev i) (r • e0) t| ≤ ∑ i : Fin d, Hb (ev i) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_Hf_le_Hb hU0c hU0 S (ev i) _ ht)
    have h2 : |u r t - u r t ^ 2| ≤ 1 := by
      obtain ⟨a, b⟩ := hu01 r t ht
      rw [abs_le]; constructor <;> nlinarith
    calc |w r t| = |∑ i : Fin d, Hf U0 S.U (ev i) (r • e0) t + (u r t - u r t ^ 2)| := by
          simp only [hw]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  -- spatial modulus of q
  have hqmod : ∀ ε > 0, ∃ δ > 0, ∀ r r' t, (1:ℝ) ≤ t → |r - r'| < δ →
      |q r t - q r' t| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := Hf_mod hU0c hU0 S e0 ε hε
    refine ⟨δ, hδ, fun r r' t ht hrr => ?_⟩
    exact hm (r' • e0) (r • e0) t ht (by rw [norm_smul_sub_smul e0 he0n]; exact hrr)
  -- uniform continuity of the four fields on [1, ∞) × [1, ∞)
  have huc : UCon u 1 1 :=
    ucon_of_lip_space_time (A := Mp)
      (fun r r' t _ _ ht => u_space_lip hup hpb ht)
      (time_mod_of_lip fun r t t' ht ht' => u_time_lip huw hwb r ht ht')
  have hpc : UCon p 1 1 := by
    refine ucon_of_lip_space_time (A := Mq) (fun r r' t _ _ ht => p_space_lip hpq hqb ht)
      (fun ε hε => ?_)
    obtain ⟨δ, hδ, hm⟩ := p_time_mod hup hpq huw hqb hwb ε hε
    exact ⟨δ, hδ, fun r t t' _ ht ht' htt => hm r t t' ht ht' htt⟩
  have hqc : UCon q 1 1 := by
    refine UCon.of_space_time (fun ε hε => ?_) (fun ε hε => ?_)
    · obtain ⟨δ, hδ, hm⟩ := hqmod ε hε
      exact ⟨δ, hδ, fun r r' t _ _ ht hrr => hm r r' t ht hrr⟩
    · obtain ⟨δ, hδ, hm⟩ := q_time_mod hup hpq huw hqb hwb hqmod ε hε
      exact ⟨δ, hδ, fun r t t' _ ht ht' htt => hm r t t' ht ht' htt⟩
  have hubd : BddOn u 1 1 := ⟨1, fun r _ t ht => hub r t ht⟩
  have hpbd : BddOn p 1 1 := ⟨Mp, fun r _ t ht => hpb r t ht⟩
  have hwc : UCon w 1 1 := by
    have h := ((hqc.add (((ucon_div_r ((d : ℝ) - 1) one_pos).mul hpc
      (bdd_div_r ((d : ℝ) - 1) one_pos) hpbd))).add huc).sub (huc.mul huc hubd hubd)
    refine h.congr fun r hr t ht => ?_
    have hr0 : (0:ℝ) < r := one_pos.trans_le hr
    have ht0 : (0:ℝ) < t := one_pos.trans_le ht
    have hl := (regSolOf hU0c hU0 S).lap_radial hd hr0 ht0
    change ∑ i : Fin d, Hf U0 S.U (ev i) (r • e0) t =
      Hf U0 S.U e0 (r • e0) t + ((d : ℝ) - 1) / r * Vf U0 S.U e0 (r • e0) t at hl
    simp only [hw, hq, hp, hl]
    ring
  -- assemble
  refine ⟨1, 1, max (max 1 Mp) (max Mq Mw), one_pos, one_pos, ?_, ?_⟩
  · intro r _ σ hσ
    refine ⟨(hub r σ hσ).trans ?_, (hwb r σ hσ).trans ?_, (hpb r σ hσ).trans ?_,
      (hqb r σ hσ).trans ?_⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · intro ε hε
    obtain ⟨δ1, h1, m1⟩ := huc ε hε
    obtain ⟨δ2, h2, m2⟩ := hwc ε hε
    obtain ⟨δ3, h3, m3⟩ := hpc ε hε
    obtain ⟨δ4, h4, m4⟩ := hqc ε hε
    refine ⟨min (min δ1 δ2) (min δ3 δ4), lt_min (lt_min h1 h2) (lt_min h3 h4),
      fun r r' σ σ' hr hr' hσ hσ' hrr hσσ => ?_⟩
    have a1 : min (min δ1 δ2) (min δ3 δ4) ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
    have a2 : min (min δ1 δ2) (min δ3 δ4) ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
    have a3 : min (min δ1 δ2) (min δ3 δ4) ≤ δ3 := (min_le_right _ _).trans (min_le_left _ _)
    have a4 : min (min δ1 δ2) (min δ3 δ4) ≤ δ4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨m1 r r' σ σ' hr hr' hσ hσ' (hrr.trans_le a1) (hσσ.trans_le a1),
      m2 r r' σ σ' hr hr' hσ hσ' (hrr.trans_le a2) (hσσ.trans_le a2),
      m3 r r' σ σ' hr hr' hσ hσ' (hrr.trans_le a3) (hσσ.trans_le a3),
      m4 r r' σ σ' hr hr' hσ hσ' (hrr.trans_le a4) (hσσ.trans_le a4)⟩

end Profile

/-- **Static existence with the interior estimate.** Same hypotheses and conclusions as
`SatExist.static_exists`, plus `StaticInteriorEst d Z` (with R₀ = T₀ = 1). -/
theorem static_exists_est (d : ℕ) (hd : 0 < d) (Z0 : ℝ → ℝ) (hc : ContinuousOn Z0 (Ici 0))
    (h0 : ∀ r ≥ 0, 0 ≤ Z0 r) (h1 : ∀ r ≥ 0, Z0 r ≤ 1) :
    ∃ Z : FKPPSol SatRadial.L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r ≥ 0, Z.uHat r 0 = Z0 r) ∧ SatConv.StaticInteriorEst d Z := by
  set U0 : Sp d → ℝ := fun y => Z0 ‖y‖ with hU0def
  have hU0c : Continuous U0 := hc.comp_continuous continuous_norm fun y => norm_nonneg y
  have hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1 := fun y => ⟨h0 _ (norm_nonneg y), h1 _ (norm_nonneg y)⟩
  obtain ⟨S⟩ := exists_mildSol U0 hU0c (fun y => (hU0 y).1) (fun y => (hU0 y).2)
    (fun Q y => by simp only [hU0def, LinearIsometryEquiv.norm_map])
  set R := regSolOf hU0c hU0 S with hR
  refine ⟨R.profile hd, ?_, fun r hr => ?_, profile_interiorEst hU0c hU0 S hd⟩
  · exact R.cont.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd).continuousOn
      fun p hp => ⟨mem_univ _, hp.2⟩
  · show R.U (r • ev ⟨0, hd⟩) 0 = Z0 r
    rw [R.mild _ 0 le_rfl]
    simp only [GrowingHost.SatExist.Phi, neg_zero, Real.exp_zero, one_mul, Real.sqrt_zero,
      KI_phi_zero, intervalIntegral.integral_same, add_zero, hU0def]
    rw [norm_smul, norm_ev, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

/-- The datum of `hstat`, Z₀(r) = û(r / g_∞, t₀), with the interior estimate
(as `SatExist.static_exists_of_sol`). -/
theorem static_exists_est_of_sol {L : GrowthLaw} {d : ℕ} (hd : 0 < d) (sol : FKPPSol L d)
    (h0 : ∀ y ≥ 0, sol.uHat y 0 ≤ 1) {gInf t0 : ℝ} (hg : 0 < gInf) (ht0 : 0 < t0) :
    ∃ Z : FKPPSol SatRadial.L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gInf) t0) ∧ SatConv.StaticInteriorEst d Z := by
  refine static_exists_est d hd (fun r => sol.uHat (r / gInf) t0) ?_ (fun r hr => ?_)
    (fun r hr => ?_)
  · have hmap : ContinuousOn (fun r : ℝ => (r / gInf, t0)) (Ici 0) := by fun_prop
    exact sol.cont.comp hmap fun r hr => ⟨div_nonneg hr hg.le, ht0⟩
  · exact sol.nonneg _ (div_nonneg hr hg.le) t0 ht0.le
  · exact SatRadial.u_le_one hd sol h0 _ (div_nonneg hr hg.le) t0 ht0.le

/-- The existence half of `hstat` (as `SatExist.hstat_exists`), with the interior estimate. -/
theorem hstat_exists_est (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) :
    ∀ T : ℝ, ∃ t0 ≥ T, ∃ Z : FKPPSol SatRadial.L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gInf) t0) ∧ SatConv.StaticInteriorEst d Z := by
  intro T
  have h0 : ∀ y ≥ 0, sol.uHat y 0 ≤ 1 := by
    intro y hy
    have h := init.upper y hy
    split_ifs at h
    · linarith
    · linarith
  obtain ⟨Z, hZc, hZ0, hZe⟩ := static_exists_est_of_sol hd sol h0
    (by linarith : (0:ℝ) < gInf) (lt_of_lt_of_le one_pos (le_max_right T 1))
  exact ⟨max T 1, le_max_left T 1, Z, hZc, hZ0, hZe⟩

end GrowingHost.SatEst

/-
  GrowingHost/SatExistRadial.lean

  From the regular radial solution U of U_t = ΔU + U - U² on ℝ^d to the radial profile
      Z(r, σ) = U(r e₀, σ),
  a `FKPPSol L1 d` (static radial Fisher–KPP solution): for r > 0, by rotation invariance,
  ∂ᵢᵢU(r e₀) = ∂_r Z(r)/r for every coordinate direction i ≠ 0, so ΔU = Z_rr + ((d-1)/r) Z_r;
  the Neumann condition Z_r(0) = 0 follows from U(-x) = U(x).

  Main results:
  * `static_exists` (piece M1 of `hstat`): for d ≥ 1 and every Z₀ continuous on [0, ∞) with
    0 ≤ Z₀ ≤ 1 there is Z : FKPPSol L1 d, jointly continuous on [0, ∞) × [0, ∞), with
    Z(r, 0) = Z₀(r) for r ≥ 0.
  * `static_exists_of_sol`: the datum Z₀(r) = û(r / g_∞, t₀) of `hstat` is admissible.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatExistTime
import GrowingHost.SatRadialStatic
import GrowingHost.MaxPrinciple

open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatExist

variable {d : ℕ}

section Radial

variable {U0 : Sp d → ℝ} (R : RegSol d U0)

/-- A radial function is determined by its values on the ray through e. -/
lemma RegSol.U_norm {e : Sp d} (he : ‖e‖ = 1) (z : Sp d) {t : ℝ} (ht : 0 ≤ t) :
    R.U z t = R.U (‖z‖ • e) t := by
  have hn : ‖z‖ = ‖‖z‖ • e‖ := by rw [norm_smul, he, mul_one, norm_norm]
  have h := R.radial (Submodule.reflection (ℝ ∙ (z - ‖z‖ • e))ᗮ) z t ht
  rw [Submodule.reflection_sub hn] at h
  exact h.symm

lemma RegSol.U_neg (z : Sp d) {t : ℝ} (ht : 0 ≤ t) : R.U (-z) t = R.U z t :=
  R.radial (LinearIsometryEquiv.neg ℝ) z t ht

/-- Derivative along the line through 0 in direction v. -/
lemma RegSol.hasDerivAt_ray (v : Sp d) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun r : ℝ => R.U (r • v) t) (R.V v (r • v) t) r := by
  have := hasDerivAt_line_of_zero v (f := fun z => R.U z t) (f' := fun z => R.V v z t)
    (fun y => R.hasDeriv_V v y t ht) 0 r
  simpa using this

lemma RegSol.hasDerivAt_ray_V (v : Sp d) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun r : ℝ => R.V v (r • v) t) (R.H v (r • v) t) r := by
  have := hasDerivAt_line_of_zero v (f := fun z => R.V v z t) (f' := fun z => R.H v z t)
    (fun y => R.hasDeriv_H v y t ht) 0 r
  simpa using this

lemma RegSol.V_zero (v : Sp d) {t : ℝ} (ht : 0 < t) : R.V v 0 t = 0 := by
  have h1 := R.hasDerivAt_ray v ht 0
  simp only [zero_smul] at h1
  have h2 : HasDerivAt (fun r : ℝ => R.U ((-r) • v) t) (-R.V v 0 t) 0 := by
    have := (R.hasDerivAt_ray v ht (-0)).comp (0:ℝ) (hasDerivAt_neg 0)
    simp only [neg_zero, zero_smul, mul_neg, mul_one] at this
    exact this
  have e : (fun r : ℝ => R.U ((-r) • v) t) = fun r => R.U (r • v) t := by
    funext r; rw [neg_smul, R.U_neg _ ht.le]
  rw [e] at h2
  have := h1.unique h2
  linarith

lemma norm_ray_add {e f : Sp d} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (y η : ℝ) :
    ‖y • e + η • f‖ = Real.sqrt (y ^ 2 + η ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul, he, hf,
    real_inner_smul_left, real_inner_smul_right, hef, Real.norm_eq_abs, Real.norm_eq_abs]
  congr 1
  simp [sq_abs]

/-- ∂_ff U(y e) = ∂_r Z(y)/y for a unit vector f ⊥ e, y > 0. -/
lemma RegSol.H_perp {e f : Sp d} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
    {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    R.H f (y • e) t = R.V e (y • e) t / y := by
  set ρ : ℝ → ℝ := fun η => Real.sqrt (y ^ 2 + η ^ 2) with hρ
  have hρpos : ∀ η, 0 < ρ η := fun η => Real.sqrt_pos.2 (by positivity)
  have hρ0 : ρ 0 = y := by simp only [hρ]; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy.le]
  have hρd : ∀ η, HasDerivAt ρ (η / ρ η) η := by
    intro η
    have h1 : HasDerivAt (fun η : ℝ => y ^ 2 + η ^ 2) (2 * η) η := by
      simpa using (hasDerivAt_pow 2 η).const_add (y ^ 2)
    have h2 := h1.sqrt (by positivity : y ^ 2 + η ^ 2 ≠ 0)
    refine h2.congr_deriv ?_
    simp only [hρ]; field_simp
  -- U(y e + η f) = Z(ρ η)
  have hU : ∀ η, R.U (y • e + η • f) t = R.U (ρ η • e) t := by
    intro η
    rw [R.U_norm he _ ht.le, norm_ray_add he hf hef]
  -- V(f)(y e + η f) = V(e)(ρ η e) η / ρ η
  have hV : ∀ η, R.V f (y • e + η • f) t = R.V e (ρ η • e) t * (η / ρ η) := by
    intro η
    have h1 := hasDerivAt_line_of_zero f (f := fun z => R.U z t) (f' := fun z => R.V f z t)
      (fun z => R.hasDeriv_V f z t ht) (y • e) η
    have h2 := (R.hasDerivAt_ray e ht (ρ η)).comp η (hρd η)
    have e2 : (fun η => R.U (y • e + η • f) t) = (fun r => R.U (r • e) t) ∘ ρ := funext hU
    rw [e2] at h1
    exact h1.unique h2
  -- k(η) = V(e)(ρ η e)/ρ η is differentiable at 0
  have hk : HasDerivAt (fun η => R.V e (ρ η • e) t * (ρ η)⁻¹)
      (R.H e (ρ 0 • e) t * (0 / ρ 0) * (ρ 0)⁻¹ +
        R.V e (ρ 0 • e) t * (-(0 / ρ 0) / ρ 0 ^ 2)) 0 := by
    have h1 := (R.hasDerivAt_ray_V e ht (ρ 0)).comp (0:ℝ) (hρd 0)
    have h2 := (hρd 0).inv (hρpos 0).ne'
    exact h1.mul h2
  have hprod := (hasDerivAt_id' (0:ℝ)).mul hk
  have hfun : (fun η : ℝ => R.V f (y • e + η • f) t) =
      fun η => η * (R.V e (ρ η • e) t * (ρ η)⁻¹) := by
    funext η; rw [hV]; ring
  have hH := R.hasDeriv_H f (y • e) t ht
  rw [hfun] at hH
  rw [hH.unique hprod, hρ0]
  ring

lemma inner_ev_ev {i j : Fin d} (hij : i ≠ j) : ⟪(ev i : Sp d), ev j⟫_ℝ = 0 := by
  rw [inner_ev]; simp [ev, hij.symm]

/-- Laplacian at r e₀ in radial form. -/
lemma RegSol.lap_radial (hd : 0 < d) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    ∑ i : Fin d, R.H (ev i) (y • ev ⟨0, hd⟩) t =
      R.H (ev ⟨0, hd⟩) (y • ev ⟨0, hd⟩) t + ((d : ℝ) - 1) / y * R.V (ev ⟨0, hd⟩) (y • ev ⟨0, hd⟩) t := by
  set i0 : Fin d := ⟨0, hd⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => R.V (ev i0) (y • ev i0) t / y) fun i hi =>
    R.H_perp (norm_ev i0) (norm_ev i) (inner_ev_ev (Ne.symm (Finset.ne_of_mem_erase hi))) hy ht]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne'), Nat.cast_one]
  ring

end Radial

open GrowingHost.SatRadial in
/-- The radial profile of a regular radial solution is a static radial Fisher–KPP solution. -/
def RegSol.profile {U0 : Sp d → ℝ} (R : RegSol d U0) (hd : 0 < d) : FKPPSol L1 d where
  uHat r t := R.U (r • ev ⟨0, hd⟩) t
  nonneg y _ t ht := R.nonneg _ t ht
  bdd := ⟨1, one_pos, fun y _ t ht => R.le_one _ t ht⟩
  uHat_t r t := ∑ i : Fin d, R.H (ev i) (r • ev ⟨0, hd⟩) t + R.U (r • ev ⟨0, hd⟩) t -
    R.U (r • ev ⟨0, hd⟩) t ^ 2
  uHat_y r t := R.V (ev ⟨0, hd⟩) (r • ev ⟨0, hd⟩) t
  uHat_yy r t := R.H (ev ⟨0, hd⟩) (r • ev ⟨0, hd⟩) t
  cont := R.cont.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd).continuousOn
    fun p hp => ⟨mem_univ _, (show (0:ℝ) < p.2 from hp.2).le⟩
  trace := GrowingHost.hasInitialTrace_of_continuousOn
    (R.cont.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd).continuousOn
      fun p hp => ⟨mem_univ _, hp.2⟩)
  cont_t := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1 • (ev ⟨0, hd⟩ : Sp d), p.2)) (Ici 0 ×ˢ Ioi 0) :=
      ((continuous_fst.smul continuous_const).prodMk continuous_snd).continuousOn
    have hU := R.cont.comp hmap fun p hp => ⟨mem_univ _, (show (0:ℝ) < p.2 from hp.2).le⟩
    refine ((continuousOn_finsetSum _ fun i _ => ?_).add hU).sub (hU.pow 2)
    exact (R.cont_H (ev i)).comp hmap fun p hp => ⟨mem_univ _, hp.2⟩
  cont_y := (R.cont_V _).comp ((continuous_fst.smul continuous_const).prodMk
    continuous_snd).continuousOn fun p hp => ⟨mem_univ _, hp.2⟩
  cont_yy := (R.cont_H _).comp ((continuous_fst.smul continuous_const).prodMk
    continuous_snd).continuousOn fun p hp => ⟨mem_univ _, hp.2⟩
  hasDeriv_t y _ t ht := R.hasDeriv_t _ t ht
  hasDeriv_y y _ t ht := (R.hasDerivAt_ray _ ht y).hasDerivWithinAt
  hasDeriv_yy y _ t ht := R.hasDerivAt_ray_V _ ht y
  pde y hy t ht := by
    simp only [L1_g, L1_gamma, inv_one, one_pow, one_mul, mul_zero, sub_zero]
    rw [R.lap_radial hd hy ht]
  neumann t ht := by simp only [zero_smul]; exact R.V_zero _ ht

/-- **Piece M1 of `hstat` (existence).** For d ≥ 1 and every Z₀ continuous on [0, ∞) with
0 ≤ Z₀ ≤ 1 there, there is a static radial Fisher–KPP solution Z : FKPPSol L1 d, jointly
continuous on [0, ∞) × [0, ∞), with Z(r, 0) = Z₀(r) for r ≥ 0. -/
theorem static_exists (d : ℕ) (hd : 0 < d) (Z0 : ℝ → ℝ) (hc : ContinuousOn Z0 (Ici 0))
    (h0 : ∀ r ≥ 0, 0 ≤ Z0 r) (h1 : ∀ r ≥ 0, Z0 r ≤ 1) :
    ∃ Z : FKPPSol SatRadial.L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      ∀ r ≥ 0, Z.uHat r 0 = Z0 r := by
  set U0 : Sp d → ℝ := fun y => Z0 ‖y‖ with hU0
  have hU0c : Continuous U0 := hc.comp_continuous continuous_norm fun y => norm_nonneg y
  obtain ⟨R⟩ := exists_regSol U0 hU0c (fun y => h0 _ (norm_nonneg y))
    (fun y => h1 _ (norm_nonneg y)) (fun Q y => by simp only [hU0, LinearIsometryEquiv.norm_map])
  refine ⟨R.profile hd, ?_, fun r hr => ?_⟩
  · exact R.cont.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd).continuousOn
      fun p hp => ⟨mem_univ _, hp.2⟩
  · show R.U (r • ev ⟨0, hd⟩) 0 = Z0 r
    rw [R.mild _ 0 le_rfl]
    simp only [GrowingHost.SatExist.Phi, neg_zero, Real.exp_zero, one_mul, Real.sqrt_zero,
      KI_phi_zero, intervalIntegral.integral_same, add_zero, hU0]
    rw [norm_smul, norm_ev, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]


/-- The datum of `hstat`, Z₀(r) = û(r / g_∞, t₀) (t₀ > 0, data ≤ 1), is admissible:
continuous on [0, ∞) (field `cont` of `FKPPSol` at t₀ > 0), with 0 ≤ Z₀ ≤ 1 (`nonneg`, `u_le_one`). -/
theorem static_exists_of_sol {L : GrowthLaw} {d : ℕ} (hd : 0 < d) (sol : FKPPSol L d)
    (h0 : ∀ y ≥ 0, sol.uHat y 0 ≤ 1) {gInf t0 : ℝ} (hg : 0 < gInf) (ht0 : 0 < t0) :
    ∃ Z : FKPPSol SatRadial.L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      ∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gInf) t0 := by
  refine static_exists d hd (fun r => sol.uHat (r / gInf) t0) ?_ (fun r hr => ?_) (fun r hr => ?_)
  · have hmap : ContinuousOn (fun r : ℝ => (r / gInf, t0)) (Ici 0) := by fun_prop
    exact sol.cont.comp hmap fun r hr => ⟨div_nonneg hr hg.le, ht0⟩
  · exact sol.nonneg _ (div_nonneg hr hg.le) t0 ht0.le
  · exact SatRadial.u_le_one hd sol h0 _ (div_nonneg hr hg.le) t0 ht0.le

/-- The existence half of `hstat` in `fkpp_sat_radial_d_of_static`, under that theorem's
hypotheses (`CompactInitData` with M₀ ≤ 1, g_∞ ≥ 1): for every T there are t₀ ≥ T and a static
solution Z, continuous up to σ = 0, with Z(r, 0) = û(r / g_∞, t₀).  (The other half of `hstat`,
`StaticCore d W Z`, is not addressed here.) -/
theorem hstat_exists (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) :
    ∀ T : ℝ, ∃ t0 ≥ T, ∃ Z : FKPPSol SatRadial.L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gInf) t0) := by
  intro T
  have h0 : ∀ y ≥ 0, sol.uHat y 0 ≤ 1 := by
    intro y hy
    have h := init.upper y hy
    split_ifs at h
    · linarith
    · linarith
  obtain ⟨Z, hZc, hZ0⟩ := static_exists_of_sol hd sol h0 (by linarith : (0:ℝ) < gInf)
    (lt_of_lt_of_le one_pos (le_max_right T 1))
  exact ⟨max T 1, le_max_left T 1, Z, hZc, hZ0⟩

end GrowingHost.SatExist

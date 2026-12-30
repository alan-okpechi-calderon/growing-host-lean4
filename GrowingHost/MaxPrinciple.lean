/-
  GrowingHost/MaxPrinciple.lean

  A parabolic comparison (maximum) principle for radial sub-solutions on the half-line
  [0, ∞) × (0, ∞), for bounded-above functions whose initial value is attained only in the
  L¹_loc sense (the `HasInitialTrace` notion of `Framework.lean`).

  Main result: `GrowingHost.radial_max_principle`.  If w is C^{2,1} on [0, ∞) × (0, ∞) (up to the
  axis, Neumann condition w_y(0, t) = 0), w ≤ B, and wherever w > 0
      w_t ≤ a(t) (w_yy + ((d-1)/y) w_y) + K w,    0 < a(t) ≤ A,
  and ∫₀^R w(·, t)⁺ dy → 0 as t ↓ 0 for every R > 0, then w ≤ 0.

  Proof (energy method, no pointwise information at t = 0 is used).  With ψ(w) = (w⁺)³ (C², with
  ψ' = 3(w⁺)², ψ'' = 6w⁺, ψ'²/ψ'' = (3/2)ψ) and φ_R(y) = e^{-y}(1 - y/R)², the energy
      E_R(t) = ∫₀^R ψ(w(y,t)) φ_R(y)² y^{d-1} dy
  is differentiated under the integral sign; on {w > 0} the differential inequality is used; one
  integration by parts against (y^{d-1} w_y)_y (the boundary terms vanish: φ_R(R) = 0, and
  y^{d-1} = 0 at y = 0 for d ≥ 2, w_y(0,t) = 0 for d = 1) and the bound
  |2ψ' w_y φ φ'| ≤ ψ'' w_y² φ² + (3/2) ψ φ'², φ'² ≤ 2φ² + 8e^{-2y}/R², give
      E_R' ≤ C E_R + D / R²,   C = 3A + 3|K| + 1,  D = 12 A (B⁺)³ (d-1)!.
  Since E_R(τ) ≤ (B⁺)² R^{d-1} ∫₀^R w(·,τ)⁺ → 0, Grönwall gives E_R(t) ≤ D e^{Ct} / (C R²).  If
  w(y₀, t) > 0, a fixed positive lower bound for E_R(t) on a small interval near y₀ (valid for all
  large R) contradicts E_R(t) → 0 as R → ∞.

  Helpers: `hinit_of_initialTrace` (two initial traces with u(·,0) ≤ U(·,0) give the `hinit`
  hypothesis for w = u - U), `hasInitialTrace_of_time` (a right-continuous function of t alone),
  `hasInitialTrace_of_continuousOn` (a function jointly continuous up to t = 0).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.Framework
open Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section
namespace GrowingHost.MaxPrinciple

lemma hasDerivAt_posPart_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ (k + 2)) (((k : ℝ) + 2) * max x 0 ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hev : (fun x : ℝ => max x 0 ^ (k + 2)) =ᶠ[𝓝 x] fun _y => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [max_eq_right (le_of_lt hy)]; simp
    rw [max_eq_right hx.le]
    simpa using (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev
  · subst hx
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hfun : (fun h : ℝ => max (0 + h) 0 ^ (k + 2) - max (0:ℝ) 0 ^ (k + 2) -
        h • (((k:ℝ) + 2) * max (0:ℝ) 0 ^ (k + 1))) = fun h => max h 0 ^ (k + 2) := by
      funext h; simp
    rw [hfun, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min hc one_pos)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hm0 : 0 ≤ max h 0 := le_max_right _ _
    have hmh : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    have hm1 : max h 0 ≤ 1 := hmh.trans (hh.le.trans (min_le_right _ _))
    have hmc : max h 0 ≤ c := hmh.trans (hh.le.trans (min_le_left _ _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hm0 _), pow_succ]
    have : max h 0 ^ (k + 1) ≤ c :=
      (pow_le_of_le_one hm0 hm1 (Nat.succ_ne_zero k)).trans hmc
    exact mul_le_mul this hmh hm0 hc.le
  · have hev : (fun x : ℝ => max x 0 ^ (k + 2)) =ᶠ[𝓝 x] fun y => y ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hx.le]
    have := (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq hev
    refine this.congr_deriv ?_
    rw [show k + 2 - 1 = k + 1 by omega]; push_cast; ring


/-- ψ(x) = (x⁺)³. -/
def psi (x : ℝ) : ℝ := max x 0 ^ 3
/-- ψ'(x) = 3 (x⁺)². -/
def psi1 (x : ℝ) : ℝ := 3 * max x 0 ^ 2
/-- ψ''(x) = 6 x⁺. -/
def psi2 (x : ℝ) : ℝ := 6 * max x 0

lemma hasDerivAt_psi (x : ℝ) : HasDerivAt psi (psi1 x) x := by
  have h := hasDerivAt_posPart_pow 1 x
  refine HasDerivAt.congr_deriv (f := psi) h ?_
  unfold psi1; norm_num

lemma hasDerivAt_psi1 (x : ℝ) : HasDerivAt psi1 (psi2 x) x := by
  have h := (hasDerivAt_posPart_pow 0 x).const_mul 3
  refine HasDerivAt.congr_deriv (f := psi1) h ?_
  unfold psi2; norm_num; ring

lemma continuous_psi : Continuous psi := (continuous_id.max continuous_const).pow 3
lemma continuous_psi1 : Continuous psi1 :=
  continuous_const.mul ((continuous_id.max continuous_const).pow 2)
lemma continuous_psi2 : Continuous psi2 :=
  continuous_const.mul (continuous_id.max continuous_const)

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := pow_nonneg (le_max_right _ _) _
lemma psi1_nonneg (x : ℝ) : 0 ≤ psi1 x := mul_nonneg (by norm_num) (pow_nonneg (le_max_right _ _) _)
lemma psi2_nonneg (x : ℝ) : 0 ≤ psi2 x := mul_nonneg (by norm_num) (le_max_right _ _)

lemma psi1_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi1 x = 0 := by
  simp [psi1, max_eq_right hx]

lemma psi_pos {x : ℝ} (hx : 0 < x) : 0 < psi x := by
  unfold psi; rw [max_eq_left hx.le]; positivity

lemma psi1_mul_self (x : ℝ) : psi1 x * x = 3 * psi x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [psi1, psi, max_eq_right hx]
  · simp only [psi1, psi, max_eq_left hx.le]; ring

lemma psi_le_of_le {x B : ℝ} (hx : x ≤ B) : psi x ≤ max B 0 ^ 2 * max x 0 := by
  have h0 : 0 ≤ max x 0 := le_max_right _ _
  have h1 : max x 0 ≤ max B 0 := max_le_max hx le_rfl
  unfold psi
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) h0

lemma psi_le_cube {x B : ℝ} (hx : x ≤ B) : psi x ≤ max B 0 ^ 3 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max hx le_rfl) 3

/-- The algebraic cross-term bound: ψ'' q² Φ² + 2 ψ' q Φ Φ' + (3/2) ψ Φ'² ≥ 0. -/
lemma cross_bound (x q Φ Φ' : ℝ) :
    -(psi2 x * q ^ 2 * Φ ^ 2) - 3 / 2 * psi x * Φ' ^ 2 ≤ 2 * psi1 x * q * Φ * Φ' := by
  have hm : 0 ≤ max x 0 := le_max_right _ _
  unfold psi psi1 psi2
  nlinarith [mul_nonneg hm (sq_nonneg (2 * q * Φ + max x 0 * Φ'))]

/-! ### The cut-off weight φ_R(y) = e^{-y} (1 - y/R)² -/

/-- φ_R(y) = e^{-y} (1 - y/R)². -/
def phi (R y : ℝ) : ℝ := exp (-y) * (1 - y / R) ^ 2
/-- φ_R'(y). -/
def phi' (R y : ℝ) : ℝ := -(exp (-y) * (1 - y / R) ^ 2) + exp (-y) * (2 * (1 - y / R) * (-(1 / R)))

lemma hasDerivAt_phi (R y : ℝ) : HasDerivAt (phi R) (phi' R y) y := by
  have h1 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have h2 : HasDerivAt (fun y : ℝ => (1 - y / R) ^ 2) (2 * (1 - y / R) * (-(1 / R))) y := by
    have h := ((hasDerivAt_id y).div_const R).const_sub 1
    have h' := h.pow 2
    refine h'.congr_deriv ?_
    simp
  refine HasDerivAt.congr_deriv (f := phi R) (h1.mul h2) ?_
  unfold phi'; ring

lemma continuous_phi (R : ℝ) : Continuous (phi R) := by unfold phi; fun_prop
lemma continuous_phi' (R : ℝ) : Continuous (phi' R) := by unfold phi'; fun_prop

lemma phi_nonneg (R y : ℝ) : 0 ≤ phi R y := mul_nonneg (exp_pos _).le (sq_nonneg _)

lemma phi_self {R : ℝ} (hR : R ≠ 0) : phi R R = 0 := by simp [phi, div_self hR]

lemma phi_le_one {R y : ℝ} (hR : 0 < R) (hy0 : 0 ≤ y) (hyR : y ≤ R) : phi R y ≤ 1 := by
  have h1 : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 : 0 ≤ 1 - y / R := by rw [sub_nonneg, div_le_one hR]; exact hyR
  have h3 : 1 - y / R ≤ 1 := by have := div_nonneg hy0 hR.le; linarith
  have h4 : (1 - y / R) ^ 2 ≤ 1 := pow_le_one₀ h2 h3
  unfold phi
  calc exp (-y) * (1 - y / R) ^ 2 ≤ 1 * 1 := mul_le_mul h1 h4 (sq_nonneg _) zero_le_one
    _ = 1 := by ring

lemma phi_ge {R y : ℝ} (hR : 0 < R) (hy : y ≤ R / 2) : exp (-y) / 4 ≤ phi R y := by
  have h2 : 1 / 2 ≤ 1 - y / R := by
    have : y / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
    linarith
  have h4 : 1 / 4 ≤ (1 - y / R) ^ 2 := by nlinarith
  unfold phi
  have := exp_pos (-y)
  nlinarith

lemma phi'_sq_le {R y : ℝ} (hR : 0 < R) (hy0 : 0 ≤ y) (hyR : y ≤ R) :
    phi' R y ^ 2 ≤ 2 * phi R y ^ 2 + 8 * exp (-y) ^ 2 / R ^ 2 := by
  have h2 : 0 ≤ 1 - y / R := by rw [sub_nonneg, div_le_one hR]; exact hyR
  have h3 : 1 - y / R ≤ 1 := by have := div_nonneg hy0 hR.le; linarith
  have h4 : (1 - y / R) ^ 2 ≤ 1 := pow_le_one₀ h2 h3
  set v := exp (-y) * (2 * (1 - y / R) * (-(1 / R))) with hv
  have hv2 : v ^ 2 ≤ 4 * exp (-y) ^ 2 / R ^ 2 := by
    have : v ^ 2 = 4 * exp (-y) ^ 2 / R ^ 2 * (1 - y / R) ^ 2 := by
      rw [hv]; field_simp; ring
    rw [this]
    have h5 : 0 ≤ 4 * exp (-y) ^ 2 / R ^ 2 := by positivity
    calc 4 * exp (-y) ^ 2 / R ^ 2 * (1 - y / R) ^ 2 ≤ 4 * exp (-y) ^ 2 / R ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = _ := by ring
  have hphi' : phi' R y = -phi R y + v := by unfold phi' phi; rw [hv]
  rw [hphi']
  have : (-phi R y + v) ^ 2 ≤ 2 * phi R y ^ 2 + 2 * v ^ 2 := by
    nlinarith [sq_nonneg (phi R y + v)]
  have h8 : 2 * v ^ 2 ≤ 8 * exp (-y) ^ 2 / R ^ 2 := by
    have := mul_le_mul_of_nonneg_left hv2 (by norm_num : (0:ℝ) ≤ 2)
    calc 2 * v ^ 2 ≤ 2 * (4 * exp (-y) ^ 2 / R ^ 2) := this
      _ = _ := by ring
  linarith

lemma exp_sq_mul_pow_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    exp (-y) ^ 2 * y ^ n ≤ (n.factorial : ℝ) * exp (-y) := by
  have h := Real.pow_div_factorial_le_exp y hy n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h' : y ^ n ≤ n.factorial * exp y := by
    rw [div_le_iff₀ hf] at h; linarith
  have he : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
  calc exp (-y) ^ 2 * y ^ n ≤ exp (-y) ^ 2 * (n.factorial * exp y) :=
        mul_le_mul_of_nonneg_left h' (sq_nonneg _)
    _ = n.factorial * exp (-y) * (exp (-y) * exp y) := by ring
    _ = n.factorial * exp (-y) := by rw [he, mul_one]

lemma integral_exp_neg_le {R : ℝ} : ∫ y in (0:ℝ)..R, exp (-y) = 1 - exp (-R) := by
  rw [intervalIntegral.integral_comp_neg (fun y => exp y)]
  simp [integral_exp]


/-! ### Setting -/

/-- The hypotheses of the comparison principle in dimension `n + 1` (so the radial Laplacian is
`∂_yy + (n / y) ∂_y`). -/
structure Setup (n : ℕ) where
  a : ℝ → ℝ
  A : ℝ
  K : ℝ
  B : ℝ
  w : ℝ → ℝ → ℝ
  wt : ℝ → ℝ → ℝ
  wy : ℝ → ℝ → ℝ
  wyy : ℝ → ℝ → ℝ
  ha : ∀ t > 0, 0 < a t ∧ a t ≤ A
  hB : ∀ y ≥ 0, ∀ t > 0, w y t ≤ B
  cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_t : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_y : ContinuousOn (fun p : ℝ × ℝ => wy p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_yy : ContinuousOn (fun p : ℝ × ℝ => wyy p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  hderiv_t : ∀ y ≥ 0, ∀ t > 0, HasDerivAt (fun τ => w y τ) (wt y t) t
  hderiv_y : ∀ y ≥ 0, ∀ t > 0, HasDerivWithinAt (fun r => w r t) (wy y t) (Ici 0) y
  hderiv_yy : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => wy r t) (wyy y t) y
  hneu : ∀ t > 0, wy 0 t = 0
  hineq : ∀ y > 0, ∀ t > 0, 0 < w y t →
    wt y t ≤ a t * (wyy y t + (n : ℝ) / y * wy y t) + K * w y t
  hinit : ∀ R > 0, Tendsto (fun t => ∫ y in Icc (0:ℝ) R, max (w y t) 0) (𝓝[>] 0) (𝓝 0)

lemma slice {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ioi 0))
    {t : ℝ} (ht : 0 < t) : ContinuousOn (fun y => f y t) (Ici 0) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy, ht⟩)

namespace Setup

variable {n : ℕ} (S : Setup n)

/-- The localized energy E_R(t) = ∫₀^R ψ(w(y,t)) φ_R(y)² yⁿ dy. -/
def energy (R t : ℝ) : ℝ := ∫ y in (0:ℝ)..R, psi (S.w y t) * (phi R y ^ 2 * y ^ n)

/-- Its time derivative integrand. -/
def energyDeriv (R t : ℝ) : ℝ := ∫ y in (0:ℝ)..R, psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n)

lemma A_nonneg : 0 ≤ S.A := (S.ha 1 one_pos).1.le.trans (S.ha 1 one_pos).2

lemma contOn_F (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y => psi (S.w y t) * (phi R y ^ 2 * y ^ n)) (Ici 0) := by
  have hw := slice S.cont ht
  exact (continuous_psi.comp_continuousOn hw).mul
    (((continuous_phi R).pow 2).mul (continuous_pow n)).continuousOn

lemma contOn_F' (R : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => psi1 (S.w p.1 p.2) * S.wt p.1 p.2 * (phi R p.1 ^ 2 * p.1 ^ n))
      (Ici 0 ×ˢ Ioi 0) := by
  refine ((continuous_psi1.comp_continuousOn S.cont).mul S.cont_t).mul ?_
  exact ((((continuous_phi R).comp continuous_fst).pow 2).mul
    (continuous_fst.pow n)).continuousOn

lemma hasDerivAt_energy {R : ℝ} (hR : 0 < R) {t0 : ℝ} (ht0 : 0 < t0) :
    HasDerivAt (S.energy R) (S.energyDeriv R t0) t0 := by
  have hsub : Ι (0:ℝ) R ⊆ Ici 0 := by
    rw [uIoc_of_le hR.le]; exact fun y hy => le_of_lt hy.1
  have hsubc : uIcc (0:ℝ) R ⊆ Ici 0 := by
    rw [uIcc_of_le hR.le]; exact Icc_subset_Ici_self
  have hKs : Icc (0:ℝ) R ×ˢ Icc (t0 / 2) (2 * t0) ⊆ Ici 0 ×ˢ Ioi 0 := by
    intro p hp
    exact ⟨hp.1.1, lt_of_lt_of_le (by linarith) hp.2.1⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((S.contOn_F' R).mono hKs)
  have hs : Ioo (t0 / 2) (2 * t0) ∈ 𝓝 t0 := Ioo_mem_nhds (by linarith) (by linarith)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := R) (bound := fun _ => M)
    (F := fun t y => psi (S.w y t) * (phi R y ^ 2 * y ^ n))
    (F' := fun t y => psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n)) hs ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [Ioi_mem_nhds ht0] with t ht
    exact ((S.contOn_F R ht).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact ((S.contOn_F R ht0).mono hsubc).intervalIntegrable
  · have hc : ContinuousOn (fun y => psi1 (S.w y t0) * S.wt y t0 * (phi R y ^ 2 * y ^ n))
        (Ici 0) :=
      slice (f := fun y t => psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n)) (S.contOn_F' R) ht0
    exact (hc.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun y hy t ht => ?_
    rw [uIoc_of_le hR.le] at hy
    exact hM (y, t) ⟨Ioc_subset_Icc_self hy, Ioo_subset_Icc_self ht⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun y hy t ht => ?_
    rw [uIoc_of_le hR.le] at hy
    have htpos : 0 < t := lt_trans (by linarith) ht.1
    exact ((hasDerivAt_psi _).comp t (S.hderiv_t y (le_of_lt hy.1) t htpos)).mul_const _


/-- The y-derivative of ψ'(w) φ_R² yⁿ w_y (for y > 0). -/
def ibpDeriv (R t y : ℝ) : ℝ :=
  psi2 (S.w y t) * S.wy y t * phi R y ^ 2 * (y ^ n * S.wy y t) +
  psi1 (S.w y t) * (2 * phi R y * phi' R y) * (y ^ n * S.wy y t) +
  psi1 (S.w y t) * phi R y ^ 2 * ((n : ℝ) * y ^ (n - 1) * S.wy y t + y ^ n * S.wyy y t)

lemma contOn_ibpDeriv (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y => S.ibpDeriv R t y) (Ici 0) := by
  have hw := slice S.cont ht
  have hy := slice S.cont_y ht
  have hyy := slice S.cont_yy ht
  have h2 := continuous_psi2.comp_continuousOn hw
  have h1 := continuous_psi1.comp_continuousOn hw
  have hp := (continuous_phi R).continuousOn (s := Ici (0:ℝ))
  have hp' := (continuous_phi' R).continuousOn (s := Ici (0:ℝ))
  have hpow := (continuous_pow n).continuousOn (s := Ici (0:ℝ))
  have hpow1 := (continuous_pow (n - 1)).continuousOn (s := Ici (0:ℝ))
  have hc : ContinuousOn (fun _ : ℝ => (n : ℝ)) (Ici 0) := continuousOn_const
  have hc2 : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Ici 0) := continuousOn_const
  exact ((((h2.mul hy).mul (hp.pow 2)).mul (hpow.mul hy)).add
    ((h1.mul ((hc2.mul hp).mul hp')).mul (hpow.mul hy))).add
    ((h1.mul (hp.pow 2)).mul (((hc.mul hpow1).mul hy).add (hpow.mul hyy)))

lemma integral_ibpDeriv {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    ∫ y in (0:ℝ)..R, S.ibpDeriv R t y = 0 := by
  have hw := slice S.cont ht
  have hy := slice S.cont_y ht
  have h1 := continuous_psi1.comp_continuousOn hw
  have hp := (continuous_phi R).continuousOn (s := Ici (0:ℝ))
  have hpow := (continuous_pow n).continuousOn (s := Ici (0:ℝ))
  have hFcont : ContinuousOn (fun y => psi1 (S.w y t) * phi R y ^ 2 * (y ^ n * S.wy y t))
      (Icc 0 R) := ((h1.mul (hp.pow 2)).mul (hpow.mul hy)).mono Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hFcont ?_
    (((S.contOn_ibpDeriv R ht).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le)]
  · have h0 : (0:ℝ) ^ n * S.wy 0 t = 0 := by
      rcases n with _ | k
      · simp [S.hneu t ht]
      · simp
    simp [phi_self hR.ne', h0]
  · intro y hy
    have hw' : HasDerivAt (fun r => S.w r t) (S.wy y t) y :=
      (S.hderiv_y y hy.1.le t ht).hasDerivAt (Ici_mem_nhds hy.1)
    have e1 := (hasDerivAt_psi1 (S.w y t)).comp y hw'
    have e2 := (hasDerivAt_phi R y).pow 2
    have e3 := (hasDerivAt_pow n y).mul (S.hderiv_yy y hy.1 t ht)
    refine ((e1.mul e2).mul e3).congr_deriv ?_
    unfold ibpDeriv; norm_num; ring

/-- The growth constant of the energy inequality. -/
def Cc : ℝ := 3 * S.A + 3 * |S.K| + 1
/-- The cut-off error constant of the energy inequality. -/
def Dc : ℝ := 12 * S.A * max S.B 0 ^ 3 * n.factorial

lemma Cc_pos : 0 < S.Cc := by
  unfold Cc; have := S.A_nonneg; have := abs_nonneg S.K; linarith

lemma Dc_nonneg : 0 ≤ S.Dc := by
  unfold Dc; have := S.A_nonneg; have := le_max_right S.B 0; positivity

lemma pointwise {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 < t) {y : ℝ} (hy0 : 0 < y) (hyR : y ≤ R) :
    psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n) ≤
      S.a t * S.ibpDeriv R t y +
        (S.Cc * (psi (S.w y t) * (phi R y ^ 2 * y ^ n)) + S.Dc / R ^ 2 * exp (-y)) := by
  obtain ⟨ha0, haA⟩ := S.ha t ht
  have hN : 0 ≤ y ^ n := pow_nonneg hy0.le n
  have hΦ := phi_nonneg R y
  have hp1 := psi1_nonneg (S.w y t)
  have hp := psi_nonneg (S.w y t)
  have step1 : psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n) ≤
      psi1 (S.w y t) * (S.a t * (S.wyy y t + (n : ℝ) / y * S.wy y t) + S.K * S.w y t) *
        (phi R y ^ 2 * y ^ n) := by
    rcases le_or_gt (S.w y t) 0 with hm | hm
    · rw [psi1_of_nonpos hm]; simp
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (S.hineq y hy0 t ht hm) hp1
  have hop : y ^ n * (S.wyy y t + (n : ℝ) / y * S.wy y t) =
      (n : ℝ) * y ^ (n - 1) * S.wy y t + y ^ n * S.wyy y t := by
    rcases n with _ | k
    · simp
    · rw [show k + 1 - 1 = k by omega]
      field_simp
      ring
  have hX : 0 ≤ psi (S.w y t) * (phi R y ^ 2 * y ^ n) := by positivity
  have hcross := cross_bound (S.w y t) (S.wy y t) (phi R y) (phi' R y)
  have hphi' := phi'_sq_le hR hy0.le hyR
  have hpsiB := psi_le_cube (S.hB y hy0.le t ht)
  have herr := exp_sq_mul_pow_le n hy0.le
  have hB0 : 0 ≤ max S.B 0 ^ 3 := pow_nonneg (le_max_right _ _) 3
  have hf0 : (0:ℝ) ≤ n.factorial := by positivity
  set Z := max S.B 0 ^ 3 * (n.factorial * exp (-y)) / R ^ 2 with hZ
  have hinner : psi1 (S.w y t) * phi R y ^ 2 *
      ((n : ℝ) * y ^ (n - 1) * S.wy y t + y ^ n * S.wyy y t) ≤
      S.ibpDeriv R t y + 3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n)) + 12 * Z := by
    have hD : S.ibpDeriv R t y =
        psi2 (S.w y t) * S.wy y t * phi R y ^ 2 * (y ^ n * S.wy y t) +
        psi1 (S.w y t) * (2 * phi R y * phi' R y) * (y ^ n * S.wy y t) +
        psi1 (S.w y t) * phi R y ^ 2 *
          ((n : ℝ) * y ^ (n - 1) * S.wy y t + y ^ n * S.wyy y t) := rfl
    have h1 := mul_le_mul_of_nonneg_left hcross hN
    have h2 := mul_le_mul_of_nonneg_left hphi' (mul_nonneg hp hN)
    have h3 : psi (S.w y t) * (exp (-y) ^ 2 * y ^ n) ≤
        max S.B 0 ^ 3 * (n.factorial * exp (-y)) :=
      mul_le_mul hpsiB herr (by positivity) hB0
    have h4 : psi (S.w y t) * (exp (-y) ^ 2 * y ^ n) / R ^ 2 ≤ Z :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have expand : psi (S.w y t) * y ^ n * (2 * phi R y ^ 2 + 8 * exp (-y) ^ 2 / R ^ 2) =
        2 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n)) +
          8 * (psi (S.w y t) * (exp (-y) ^ 2 * y ^ n) / R ^ 2) := by ring
    have e1 : y ^ n * (-(psi2 (S.w y t) * S.wy y t ^ 2 * phi R y ^ 2) -
        3 / 2 * psi (S.w y t) * phi' R y ^ 2) =
        -(psi2 (S.w y t) * S.wy y t * phi R y ^ 2 * (y ^ n * S.wy y t)) -
          3 / 2 * (psi (S.w y t) * y ^ n * phi' R y ^ 2) := by ring
    have e2 : y ^ n * (2 * psi1 (S.w y t) * S.wy y t * phi R y * phi' R y) =
        psi1 (S.w y t) * (2 * phi R y * phi' R y) * (y ^ n * S.wy y t) := by ring
    rw [e1, e2] at h1
    linarith
  have hT := mul_le_mul_of_nonneg_left hinner ha0.le
  have hAX : S.a t * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) ≤
      S.A * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) :=
    mul_le_mul_of_nonneg_right haA (by positivity)
  have hZ0 : 0 ≤ Z := by positivity
  have hAZ : S.a t * (12 * Z) ≤ S.A * (12 * Z) := mul_le_mul_of_nonneg_right haA (by positivity)
  have hK : S.K * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) ≤
      |S.K| * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hDc : S.Dc / R ^ 2 * exp (-y) = S.A * (12 * Z) := by
    rw [hZ]; unfold Dc; ring
  have hCc : S.Cc * (psi (S.w y t) * (phi R y ^ 2 * y ^ n)) =
      S.A * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) +
        |S.K| * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) +
        psi (S.w y t) * (phi R y ^ 2 * y ^ n) := by unfold Cc; ring
  have hrhs : psi1 (S.w y t) * (S.a t * (S.wyy y t + (n : ℝ) / y * S.wy y t) + S.K * S.w y t) *
        (phi R y ^ 2 * y ^ n) =
      S.a t * (psi1 (S.w y t) * phi R y ^ 2 *
        ((n : ℝ) * y ^ (n - 1) * S.wy y t + y ^ n * S.wyy y t)) +
      S.K * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) := by
    rw [← hop]
    linear_combination (S.K * (phi R y ^ 2 * y ^ n)) * psi1_mul_self (S.w y t)
  rw [hrhs] at step1
  rw [hDc, hCc]
  have e3 : S.a t * (S.ibpDeriv R t y + 3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n)) + 12 * Z) =
      S.a t * S.ibpDeriv R t y + S.a t * (3 * (psi (S.w y t) * (phi R y ^ 2 * y ^ n))) +
        S.a t * (12 * Z) := by ring
  rw [e3] at hT
  linarith

lemma energyDeriv_le {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    S.energyDeriv R t ≤ S.Cc * S.energy R t + S.Dc / R ^ 2 := by
  have hsub : Icc (0:ℝ) R ⊆ Ici 0 := Icc_subset_Ici_self
  have hint_lhs : IntervalIntegrable
      (fun y => psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n)) volume 0 R :=
    ((slice (f := fun y t => psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n))
      (S.contOn_F' R) ht).mono hsub).intervalIntegrable_of_Icc hR.le
  have hint_ibp : IntervalIntegrable (fun y => S.ibpDeriv R t y) volume 0 R :=
    ((S.contOn_ibpDeriv R ht).mono hsub).intervalIntegrable_of_Icc hR.le
  have hint_F : IntervalIntegrable (fun y => psi (S.w y t) * (phi R y ^ 2 * y ^ n)) volume 0 R :=
    ((S.contOn_F R ht).mono hsub).intervalIntegrable_of_Icc hR.le
  have hint_e : IntervalIntegrable (fun y : ℝ => exp (-y)) volume 0 R :=
    (by fun_prop : Continuous fun y : ℝ => exp (-y)).intervalIntegrable _ _
  have hint_rhs := (hint_ibp.const_mul (S.a t)).add
    ((hint_F.const_mul S.Cc).add (hint_e.const_mul (S.Dc / R ^ 2)))
  unfold energyDeriv energy
  calc (∫ y in (0:ℝ)..R, psi1 (S.w y t) * S.wt y t * (phi R y ^ 2 * y ^ n))
      ≤ ∫ y in (0:ℝ)..R, (S.a t * S.ibpDeriv R t y +
          (S.Cc * (psi (S.w y t) * (phi R y ^ 2 * y ^ n)) + S.Dc / R ^ 2 * exp (-y))) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hR.le hint_lhs hint_rhs
          (fun y hy => S.pointwise hR ht hy.1 hy.2.le)
    _ = S.a t * (∫ y in (0:ℝ)..R, S.ibpDeriv R t y) +
          (S.Cc * (∫ y in (0:ℝ)..R, psi (S.w y t) * (phi R y ^ 2 * y ^ n)) +
            S.Dc / R ^ 2 * ∫ y in (0:ℝ)..R, exp (-y)) := by
        rw [intervalIntegral.integral_add (hint_ibp.const_mul _)
          ((hint_F.const_mul _).add (hint_e.const_mul _)),
          intervalIntegral.integral_add (hint_F.const_mul _) (hint_e.const_mul _)]
        simp only [intervalIntegral.integral_const_mul]
    _ = S.Cc * (∫ y in (0:ℝ)..R, psi (S.w y t) * (phi R y ^ 2 * y ^ n)) +
          S.Dc / R ^ 2 * (1 - exp (-R)) := by
        rw [S.integral_ibpDeriv hR ht, integral_exp_neg_le]; ring
    _ ≤ _ := by
        have h1 : 0 ≤ S.Dc / R ^ 2 := div_nonneg S.Dc_nonneg (by positivity)
        have h2 := exp_pos (-R)
        nlinarith


lemma energy_tendsto_zero {R : ℝ} (hR : 0 < R) : Tendsto (S.energy R) (𝓝[>] 0) (𝓝 0) := by
  have hlim := (S.hinit R hR).const_mul (max S.B 0 ^ 2 * R ^ n)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    unfold energy
    refine intervalIntegral.integral_nonneg hR.le (fun y hy => ?_)
    exact mul_nonneg (psi_nonneg _) (mul_nonneg (pow_nonneg (phi_nonneg R y) 2) (pow_nonneg hy.1 n))
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsub : Icc (0:ℝ) R ⊆ Ici 0 := Icc_subset_Ici_self
    have hint_F : IntervalIntegrable (fun y => psi (S.w y t) * (phi R y ^ 2 * y ^ n)) volume 0 R :=
      ((S.contOn_F R ht).mono hsub).intervalIntegrable_of_Icc hR.le
    have hint_m : IntervalIntegrable (fun y => max S.B 0 ^ 2 * R ^ n * max (S.w y t) 0)
        volume 0 R :=
      ((continuousOn_const.mul (ContinuousOn.sup (slice S.cont ht) continuousOn_const)).mono
        hsub).intervalIntegrable_of_Icc hR.le
    calc S.energy R t ≤ ∫ y in (0:ℝ)..R, max S.B 0 ^ 2 * R ^ n * max (S.w y t) 0 := by
          refine intervalIntegral.integral_mono_on hR.le hint_F hint_m (fun y hy => ?_)
          have h1 := psi_le_of_le (S.hB y hy.1 t ht)
          have hp1 : phi R y ^ 2 ≤ 1 := pow_le_one₀ (phi_nonneg R y) (phi_le_one hR hy.1 hy.2)
          have hp2 : y ^ n ≤ R ^ n := pow_le_pow_left₀ hy.1 hy.2 n
          have h2 : phi R y ^ 2 * y ^ n ≤ 1 * R ^ n :=
            mul_le_mul hp1 hp2 (pow_nonneg hy.1 n) zero_le_one
          have h3 := mul_le_mul h1 h2
            (mul_nonneg (pow_nonneg (phi_nonneg R y) 2) (pow_nonneg hy.1 n))
            (mul_nonneg (pow_nonneg (le_max_right _ _) 2) (le_max_right _ _))
          calc psi (S.w y t) * (phi R y ^ 2 * y ^ n)
              ≤ max S.B 0 ^ 2 * max (S.w y t) 0 * (1 * R ^ n) := h3
            _ = _ := by ring
      _ = max S.B 0 ^ 2 * R ^ n * ∫ y in Icc (0:ℝ) R, max (S.w y t) 0 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR.le,
            integral_Icc_eq_integral_Ioc]

end Setup

/-- Grönwall: E' ≤ C E + D on (0, ∞) and E(0⁺) = 0 give E(t) ≤ (D/C) e^{Ct}. -/
lemma gronwall_aux {E E' : ℝ → ℝ} {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hderiv : ∀ t > 0, HasDerivAt E (E' t) t) (hle : ∀ t > 0, E' t ≤ C * E t + D)
    (h0 : Tendsto E (𝓝[>] 0) (𝓝 0)) : ∀ t > 0, E t ≤ D / C * exp (C * t) := by
  set f : ℝ → ℝ := fun t => exp (-(C * t)) * (E t + D / C) with hf
  have hfd : ∀ t > 0, HasDerivAt f (exp (-(C * t)) * (E' t - C * E t - D)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => exp (-(C * t))) (exp (-(C * t)) * (-(C * 1))) t :=
      ((hasDerivAt_id t).const_mul C).neg.exp
    have h2 := (hderiv t ht).add_const (D / C)
    refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  have hanti : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht => (hfd t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun t ht => (hfd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro t ht
      rw [(hfd t ht).deriv]
      have h1 := hle t ht
      have h2 := exp_pos (-(C * t))
      nlinarith
  intro t ht
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (exp (-(C * 0)) * (0 + D / C))) := by
    refine Tendsto.mul ?_ (h0.add_const _)
    exact ((by fun_prop : Continuous fun t : ℝ => exp (-(C * t))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hft : f t ≤ exp (-(C * 0)) * (0 + D / C) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with τ hτ
    exact hanti hτ.1 ht hτ.2.le
  simp only [mul_zero, neg_zero, exp_zero, one_mul, zero_add] at hft
  have hexp : exp (C * t) * exp (-(C * t)) = 1 := by rw [← exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left hft (exp_pos (C * t)).le
  have hf' : exp (C * t) * f t = E t + D / C := by
    simp only [hf]; rw [← mul_assoc, hexp, one_mul]
  have hDC : 0 ≤ D / C := div_nonneg hD hC.le
  have h4 : 0 ≤ exp (C * t) := (exp_pos _).le
  nlinarith

namespace Setup

variable {n : ℕ} (S : Setup n)

/-- **Comparison principle** (in the `Setup` form). -/
theorem nonpos : ∀ y ≥ 0, ∀ t > 0, S.w y t ≤ 0 := by
  intro y0 hy0 t ht
  by_contra hcon
  rw [not_le] at hcon
  have hcw := slice S.cont ht y0 hy0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcw (S.w y0 t / 2) (by linarith)
  set y1 := y0 + δ / 4 with hy1def
  set y2 := y0 + δ / 2 with hy2def
  have hy1 : 0 < y1 := by rw [hy1def]; linarith
  have hy12 : y1 < y2 := by rw [hy1def, hy2def]; linarith
  have hpos : ∀ y ∈ Icc y1 y2, 0 < S.w y t := by
    intro y hy
    have hy' : y ∈ Ici (0:ℝ) := le_trans hy1.le hy.1
    have hd : dist y y0 < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have h := hball hy' hd
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have hsub12 : Icc y1 y2 ⊆ Ici 0 := fun y hy => le_trans hy1.le hy.1
  have hGcont : ContinuousOn (fun y => psi (S.w y t) * (exp (-y) ^ 2 / 16 * y ^ n)) (Icc y1 y2) :=
    ((continuous_psi.comp_continuousOn (slice S.cont ht)).mul
      (by fun_prop : Continuous fun y : ℝ => exp (-y) ^ 2 / 16 * y ^ n).continuousOn).mono hsub12
  have hP : 0 < ∫ y in y1..y2, psi (S.w y t) * (exp (-y) ^ 2 / 16 * y ^ n) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hGcont.intervalIntegrable_of_Icc hy12.le) (fun y hy => ?_) hy12
    have h1 := psi_pos (hpos y (Ioo_subset_Icc_self hy))
    have h2 : 0 < y := lt_trans hy1 hy.1
    have h3 := exp_pos (-y)
    positivity
  set P := ∫ y in y1..y2, psi (S.w y t) * (exp (-y) ^ 2 / 16 * y ^ n) with hPdef
  have hCc := S.Cc_pos
  set X := S.Dc * exp (S.Cc * t) / (S.Cc * P) with hXdef
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg S.Dc_nonneg (exp_pos _).le) (by positivity)
  set R := 2 * y2 + 1 + X with hRdef
  have hy2pos : 0 < y2 := lt_trans hy1 hy12
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have hR0 : 0 < R := by linarith
  have hR2 : 2 * y2 ≤ R := by rw [hRdef]; linarith
  have hRX : X < R := by rw [hRdef]; linarith
  have hE := gronwall_aux hCc (div_nonneg S.Dc_nonneg (by positivity))
    (fun t ht => S.hasDerivAt_energy hR0 ht) (fun t ht => S.energyDeriv_le hR0 ht)
    (S.energy_tendsto_zero hR0) t ht
  have hint_F : IntervalIntegrable (fun y => psi (S.w y t) * (phi R y ^ 2 * y ^ n)) volume 0 R :=
    ((S.contOn_F R ht).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR0.le
  have hint_F12 : IntervalIntegrable (fun y => psi (S.w y t) * (phi R y ^ 2 * y ^ n))
      volume y1 y2 :=
    ((S.contOn_F R ht).mono hsub12).intervalIntegrable_of_Icc hy12.le
  have hlow : P ≤ S.energy R t := by
    calc P ≤ ∫ y in y1..y2, psi (S.w y t) * (phi R y ^ 2 * y ^ n) := by
          refine intervalIntegral.integral_mono_on hy12.le
            (hGcont.intervalIntegrable_of_Icc hy12.le) hint_F12 (fun y hy => ?_)
          have hy0' : 0 ≤ y := le_trans hy1.le hy.1
          have hyR : y ≤ R / 2 := by linarith [hy.2]
          have hge := phi_ge hR0 hyR
          have he : 0 ≤ exp (-y) / 4 := by positivity
          have hsq : exp (-y) ^ 2 / 16 ≤ phi R y ^ 2 := by
            have := pow_le_pow_left₀ he hge 2
            calc exp (-y) ^ 2 / 16 = (exp (-y) / 4) ^ 2 := by ring
              _ ≤ _ := this
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq (pow_nonneg hy0' n)) (psi_nonneg _)
      _ ≤ ∫ y in (0:ℝ)..R, psi (S.w y t) * (phi R y ^ 2 * y ^ n) := by
          refine intervalIntegral.integral_mono_interval hy1.le hy12.le (by linarith) ?_ hint_F
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_)
          exact mul_nonneg (psi_nonneg _)
            (mul_nonneg (pow_nonneg (phi_nonneg R y) 2) (pow_nonneg (le_of_lt hy.1) n))
      _ = S.energy R t := rfl
  have hlt : S.Dc / R ^ 2 / S.Cc * exp (S.Cc * t) < P := by
    have hXP : S.Dc * exp (S.Cc * t) = X * (S.Cc * P) := by
      rw [hXdef]; field_simp
    have hR2' : X < R ^ 2 := lt_of_lt_of_le hRX (by nlinarith)
    have hRR : 0 < R ^ 2 := by positivity
    rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), hXP]
    have : X * (S.Cc * P) < R ^ 2 * (S.Cc * P) := mul_lt_mul_of_pos_right hR2' (by positivity)
    linarith
  linarith

end Setup

end GrowingHost.MaxPrinciple

namespace GrowingHost

open MaxPrinciple

/-- **Parabolic comparison principle for radial sub-solutions on a half-line, with an L¹_loc
initial trace.**  Let `w` be bounded above and of class C^{2,1} on `[0, ∞) × (0, ∞)` (up to the axis
`y = 0`, with Neumann condition `w_y(0, t) = 0`), and suppose that wherever `w > 0`,
  `w_t ≤ a(t) (w_yy + ((d - 1)/y) w_y) + K w`
with `0 < a(t) ≤ A`.  If `∫₀^R w(·, t)⁺ → 0` as `t ↓ 0` for every `R > 0`, then `w ≤ 0` on
`[0, ∞) × (0, ∞)`.  (Energy method with the convex function `(w⁺)³`, weight
`e^{-2y}(1 - y/R)⁴ y^{d-1}`, Grönwall, `R → ∞`.)  No growth or decay condition at `y = ∞` beyond
the upper bound `B` is needed. -/
theorem radial_max_principle {d : ℕ} (hd : 0 < d) (a : ℝ → ℝ) {A K B : ℝ}
    (ha : ∀ t > 0, 0 < a t ∧ a t ≤ A)
    (w wt wy wyy : ℝ → ℝ → ℝ)
    (hB : ∀ y ≥ 0, ∀ t > 0, w y t ≤ B)
    (cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Ici 0 ×ˢ Ioi 0))
    (cont_t : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) (Ici 0 ×ˢ Ioi 0))
    (cont_y : ContinuousOn (fun p : ℝ × ℝ => wy p.1 p.2) (Ici 0 ×ˢ Ioi 0))
    (cont_yy : ContinuousOn (fun p : ℝ × ℝ => wyy p.1 p.2) (Ici 0 ×ˢ Ioi 0))
    (hderiv_t : ∀ y ≥ 0, ∀ t > 0, HasDerivAt (fun τ => w y τ) (wt y t) t)
    (hderiv_y : ∀ y ≥ 0, ∀ t > 0, HasDerivWithinAt (fun r => w r t) (wy y t) (Ici 0) y)
    (hderiv_yy : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => wy r t) (wyy y t) y)
    (hneu : ∀ t > 0, wy 0 t = 0)
    (hineq : ∀ y > 0, ∀ t > 0, 0 < w y t →
      wt y t ≤ a t * (wyy y t + ((d : ℝ) - 1) / y * wy y t) + K * w y t)
    (hinit : ∀ R > 0,
      Tendsto (fun t => ∫ y in Icc (0:ℝ) R, max (w y t) 0) (𝓝[>] 0) (𝓝 0)) :
    ∀ y ≥ 0, ∀ t > 0, w y t ≤ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hcast : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  let S : Setup n :=
    { a := a, A := A, K := K, B := B, w := w, wt := wt, wy := wy, wyy := wyy, ha := ha, hB := hB,
      cont := cont, cont_t := cont_t, cont_y := cont_y, cont_yy := cont_yy,
      hderiv_t := hderiv_t, hderiv_y := hderiv_y, hderiv_yy := hderiv_yy, hneu := hneu,
      hineq := fun y hy t ht hw => by rw [← hcast]; exact hineq y hy t ht hw,
      hinit := hinit }
  exact S.nonpos

/-- **Initial traces give the `hinit` hypothesis.**  If `u` and `U` both have L¹_loc initial
traces (`HasInitialTrace`), are continuous on `[0, ∞) × (0, ∞)`, and `u(·, 0) ≤ U(·, 0)`, then
`∫₀^R (u - U)(·, t)⁺ → 0` as `t ↓ 0` for every `R > 0`. -/
theorem hinit_of_initialTrace {u U : ℝ → ℝ → ℝ} (hu : HasInitialTrace u) (hU : HasInitialTrace U)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Ici 0 ×ˢ Ioi 0))
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Ici 0 ×ˢ Ioi 0))
    (hle : ∀ y ≥ 0, u y 0 ≤ U y 0) :
    ∀ R > 0, Tendsto (fun t => ∫ y in Icc (0:ℝ) R, max (u y t - U y t) 0) (𝓝[>] 0) (𝓝 0) := by
  intro R hR
  obtain ⟨hu0, hut⟩ := hu R hR
  obtain ⟨hU0, hUt⟩ := hU R hR
  have hsum := hut.add hUt
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Eventually.of_forall fun t =>
      setIntegral_nonneg measurableSet_Icc (fun y _ => le_max_right _ _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hut_int : IntegrableOn (fun y => u y t) (Icc 0 R) :=
      ((slice hu_cont ht).mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
    have hUt_int : IntegrableOn (fun y => U y t) (Icc 0 R) :=
      ((slice hU_cont ht).mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
    have i1 : IntegrableOn (fun y => |u y t - u y 0|) (Icc 0 R) := (hut_int.sub hu0).abs
    have i2 : IntegrableOn (fun y => |U y t - U y 0|) (Icc 0 R) := (hUt_int.sub hU0).abs
    rw [← integral_add i1 i2]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => le_max_right _ _) (i1.add i2) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    have h0 := hle y hy.1
    have a1 := le_abs_self (u y t - u y 0)
    have a2 := neg_abs_le (U y t - U y 0)
    have a3 := abs_nonneg (u y t - u y 0)
    have a4 := abs_nonneg (U y t - U y 0)
    exact max_le (by linarith) (by linarith)

/-- A function of `t` alone that is right-continuous at `0` has an initial trace. -/
theorem hasInitialTrace_of_time {V : ℝ → ℝ} (hV : Tendsto V (𝓝[>] 0) (𝓝 (V 0))) :
    HasInitialTrace (fun _ t => V t) := by
  intro R _
  refine ⟨continuousOn_const.integrableOn_compact isCompact_Icc, ?_⟩
  simp only [setIntegral_const, smul_eq_mul]
  have h : Tendsto (fun t => |V t - V 0|) (𝓝[>] 0) (𝓝 0) := by
    have := (hV.sub_const (V 0)).abs
    simpa using this
  simpa using h.const_mul (volume.real (Icc (0:ℝ) R))

/-- A function jointly continuous on `[0, ∞) × [0, ∞)` (up to `t = 0`) has an initial trace. -/
theorem hasInitialTrace_of_continuousOn {U : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Ici 0 ×ˢ Ici 0)) : HasInitialTrace U := by
  intro R _
  have hK : IsCompact (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hKs : Icc (0:ℝ) R ×ˢ Icc (0:ℝ) 1 ⊆ Ici 0 ×ˢ Ici 0 :=
    prod_mono Icc_subset_Ici_self Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hU.mono hKs)
  have hslice : ∀ t ≥ 0, ContinuousOn (fun y => U y t) (Icc 0 R) := fun t ht =>
    hU.comp (continuousOn_id.prodMk continuousOn_const) (fun y hy => ⟨hy.1, ht⟩)
  have h0int : IntegrableOn (fun y => U y 0) (Icc 0 R) :=
    (hslice 0 le_rfl).integrableOn_compact isCompact_Icc
  refine ⟨h0int, ?_⟩
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Icc (0:ℝ) R)) (l := 𝓝[>] (0:ℝ))
    (F := fun t y => |U y t - U y 0|) (f := fun _ => 0) (fun _ => 2 * M) ?_ ?_ ?_ ?_
  · simpa using key
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ((((hslice t ht.le).integrableOn_compact isCompact_Icc).sub h0int).abs).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    have h1 := hM (y, t) ⟨hy, ⟨ht.1.le, ht.2.le⟩⟩
    have h2 := hM (y, 0) ⟨hy, ⟨le_rfl, zero_le_one⟩⟩
    simp only [Real.norm_eq_abs] at h1 h2 ⊢
    rw [abs_abs]
    calc |U y t - U y 0| ≤ |U y t| + |U y 0| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  · exact continuousOn_const.integrableOn_compact isCompact_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    have hc : ContinuousWithinAt (fun t => U y t) (Ici 0) 0 :=
      hU.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hy.1, ht⟩) 0 (Set.mem_Ici.mpr le_rfl)
    have h := hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simpa using (h.sub_const (U y 0)).abs

end GrowingHost
end

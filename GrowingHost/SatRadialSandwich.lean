/-
  GrowingHost/SatRadialSandwich.lean

  Multiplicative comparison sandwich between the growing-host radial Fisher–KPP solution û and
  a solution Z of the STATIC radial Fisher–KPP equation
      Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z²
  (a `FKPPSol` for the trivial growth law g ≡ 1, `expGrowth 0`), started at a time t₀ > 0:

      w(y, t) = A · E(t) · Z(g_∞ y, σ(t)),     σ(t) = g_∞² (s(t) - s(t₀)),
      E(t)    = exp((t - t₀) - g_∞² (s(t) - s(t₀)) - d (ln g(t) - ln g(t₀))).

  Direct computation gives
      w_t - g⁻²(w_yy + ((d-1)/y) w_y) - (1 - dγ) w = - g_∞² g⁻² A E Z²,
  so w is a sub-solution of the û-equation when A E ≤ 1 (≤ g_∞²/g²), and a super-solution when
  A E(t) ≥ g_∞²/g(t)².  This is rev4 Steps 1–2 (eq:d-sandwich, tex:1158-1169) in (y, t) variables,
  without the intermediate solutions W̲, W̄: the time change τ = g_∞² s(t), the integrating
  factor q_d and the frozen coefficients β_min, β_max are all absorbed into E(t).

  Results (zero `sorry`, zero `axiom`):
  * `sandwich_lower`: A ≤ 1, A Z(g_∞ ·, 0) ≤ û(·, t₀)  ⇒  A E(t) Z(g_∞ y, σ(t)) ≤ û(y, t), t > t₀.
  * `sandwich_upper`: A E(t) ≥ g_∞²/g(t)² (t > t₀), û(·, t₀) ≤ A Z(g_∞ ·, 0)
                      ⇒  û(y, t) ≤ A E(t) Z(g_∞ y, σ(t)), t > t₀.
  * `Ef_le_one`: E(t) ≤ 1 for t ≥ t₀.
  The static solution Z is assumed continuous up to σ = 0 (its datum Z(·, 0) = û(·/g_∞, t₀) is
  continuous for t₀ > 0).
-/
import GrowingHost.SpreadCompare
import GrowingHost.SatSpeed

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatRadial

open GrowingHost.Spread

/-- The trivial growth law g ≡ 1: an `FKPPSol L1 d` is a classical solution of the static radial
Fisher–KPP equation. -/
abbrev L1 : GrowthLaw := expGrowth 0 le_rfl

lemma L1_g (t : ℝ) : L1.g t = 1 := by simp [expGrowth]

lemma L1_gamma (t : ℝ) : L1.gamma t = 0 := expGrowth_gamma le_rfl t

/-- The PDE of a static solution in plain form. -/
lemma static_pde {d : ℕ} (Z : FKPPSol L1 d) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    Z.uHat_t r σ = Z.uHat_yy r σ + ((d : ℝ) - 1) / r * Z.uHat_y r σ + Z.uHat r σ -
      Z.uHat r σ ^ 2 := by
  have h := Z.pde r hr σ hσ
  rw [L1_g, L1_gamma] at h
  rw [h]; ring

variable (L : GrowthLaw) (d : ℕ) (gI t0 : ℝ)

/-- Rescaled static time σ(t) = g_∞² (s(t) - s(t₀)). -/
def sig (t : ℝ) : ℝ := gI ^ 2 * (L.s t - L.s t0)

/-- The exponent of the factor E(t). -/
def eE (t : ℝ) : ℝ :=
  (t - t0) - gI ^ 2 * (L.s t - L.s t0) - (d : ℝ) * (Real.log (L.g t) - Real.log (L.g t0))

/-- The multiplicative factor E(t). -/
def Ef (t : ℝ) : ℝ := Real.exp (eE L d gI t0 t)

section W

variable {d} (Z : FKPPSol L1 d) (A : ℝ)

/-- The comparison function w(y, t) = A E(t) Z(g_∞ y, σ(t)) and its derivatives. -/
def wF (y t : ℝ) : ℝ := A * Ef L d gI t0 t * Z.uHat (gI * y) (sig L gI t0 t)

def wT (y t : ℝ) : ℝ :=
  A * (Ef L d gI t0 t * (1 - gI ^ 2 * (L.g t)⁻¹ ^ 2 - (d : ℝ) * L.gamma t) *
      Z.uHat (gI * y) (sig L gI t0 t) +
    Ef L d gI t0 t * (gI ^ 2 * (L.g t)⁻¹ ^ 2) * Z.uHat_t (gI * y) (sig L gI t0 t))

def wY (y t : ℝ) : ℝ := A * Ef L d gI t0 t * (gI * Z.uHat_y (gI * y) (sig L gI t0 t))

def wYY (y t : ℝ) : ℝ := A * Ef L d gI t0 t * (gI ^ 2 * Z.uHat_yy (gI * y) (sig L gI t0 t))

end W

/-! ### Clock facts -/

section Clock

variable {L d gI t0}

lemma sig_self : sig L gI t0 t0 = 0 := by simp [sig]

lemma Ef_self : Ef L d gI t0 t0 = 1 := by simp [Ef, eE]

lemma sig_nonneg (ht0 : 0 ≤ t0) {t : ℝ} (ht : t0 ≤ t) : 0 ≤ sig L gI t0 t := by
  unfold sig
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (SatSpeed.s_mono L ht0 ht))

lemma sig_pos (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 ≤ t0) {t : ℝ} (ht : t0 < t) :
    0 < sig L gI t0 t := by
  have hgI : 1 ≤ gI := (L.one_le_g ht0).trans (SatSpeed.g_le_lim L hg ht0)
  have h := SatSpeed.s_sub_ge L hg ht0 ht.le
  have : 0 < (t - t0) * gI⁻¹ ^ 2 := mul_pos (by linarith) (by positivity)
  unfold sig
  exact mul_pos (by positivity) (by linarith)

lemma one_le_gIsq (hg : Tendsto L.g atTop (𝓝 gI)) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ gI ^ 2 * (L.g t)⁻¹ ^ 2 := by
  have hp := L.g_pos t ht
  have hle := SatSpeed.g_le_lim L hg ht
  rw [← mul_pow, ← div_eq_mul_inv]
  exact one_le_pow₀ ((one_le_div hp).2 hle)

lemma eE_nonpos (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 ≤ t0) {t : ℝ} (ht : t0 ≤ t) :
    eE L d gI t0 t ≤ 0 := by
  have hgI : 1 ≤ gI := (L.one_le_g ht0).trans (SatSpeed.g_le_lim L hg ht0)
  have h := SatSpeed.s_sub_ge L hg ht0 ht
  have h2 : (t - t0) * gI⁻¹ ^ 2 * gI ^ 2 = t - t0 := by
    field_simp
  have h3 : t - t0 ≤ gI ^ 2 * (L.s t - L.s t0) := by
    rw [← h2]; nlinarith [sq_nonneg gI]
  have hlog : Real.log (L.g t0) ≤ Real.log (L.g t) :=
    Real.log_le_log (L.g_pos t0 ht0) (L.g_monotoneOn ht0 (ht0.trans ht) ht)
  have : 0 ≤ (d : ℝ) * (Real.log (L.g t) - Real.log (L.g t0)) :=
    mul_nonneg (Nat.cast_nonneg d) (by linarith)
  unfold eE; linarith

lemma Ef_le_one (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 ≤ t0) {t : ℝ} (ht : t0 ≤ t) :
    Ef L d gI t0 t ≤ 1 :=
  Real.exp_le_one_iff.2 (eE_nonpos hg ht0 ht)

lemma Ef_pos (t : ℝ) : 0 < Ef L d gI t0 t := Real.exp_pos _

lemma sig_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sig L gI t0) (gI ^ 2 * (L.g t)⁻¹ ^ 2) t := by
  have h := ((L.hasDerivAt_s ht).sub_const (L.s t0)).const_mul (gI ^ 2)
  exact h

lemma Ef_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Ef L d gI t0)
      (Ef L d gI t0 t * (1 - gI ^ 2 * (L.g t)⁻¹ ^ 2 - (d : ℝ) * L.gamma t)) t := by
  have hlog : HasDerivAt (fun τ => Real.log (L.g τ)) (L.g' t / L.g t) t :=
    (L.hasDeriv t ht.le).log (L.g_pos t ht.le).ne'
  have he : HasDerivAt (eE L d gI t0)
      (1 - gI ^ 2 * (L.g t)⁻¹ ^ 2 - (d : ℝ) * L.gamma t) t := by
    have h1 := ((hasDerivAt_id t).sub_const t0).sub
      (((L.hasDerivAt_s ht).sub_const (L.s t0)).const_mul (gI ^ 2))
    have h2 := (hlog.sub_const (Real.log (L.g t0))).const_mul (d : ℝ)
    have h3 : HasDerivAt (fun τ => (τ - t0) - gI ^ 2 * (L.s τ - L.s t0) -
        (d : ℝ) * (Real.log (L.g τ) - Real.log (L.g t0)))
        (1 - gI ^ 2 * (L.g t)⁻¹ ^ 2 - (d : ℝ) * (L.g' t / L.g t)) t := h1.sub h2
    exact h3
  have := he.exp
  exact this.congr_deriv (by unfold Ef; ring)

lemma sig_contOn : ContinuousOn (sig L gI t0) (Ici 0) :=
  continuousOn_const.mul ((BernoulliComp.s_contOn L).sub continuousOn_const)

lemma Ef_contOn : ContinuousOn (Ef L d gI t0) (Ici 0) := by
  unfold Ef eE
  refine Real.continuous_exp.comp_continuousOn ?_
  refine ((continuousOn_id.sub continuousOn_const).sub
    (continuousOn_const.mul ((BernoulliComp.s_contOn L).sub continuousOn_const))).sub
    (continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const))
  exact L.g_continuousOn.log (fun t ht => (L.g_pos t ht).ne')

end Clock

/-! ### Regularity of w -/

section Reg

variable {L d gI t0} (Z : FKPPSol L1 d) (A : ℝ)

lemma mapsTo_w (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 < t0) (hgI : 0 ≤ gI) :
    MapsTo (fun p : ℝ × ℝ => (gI * p.1, sig L gI t0 p.2)) (Ici 0 ×ˢ Ioi t0) (Ici 0 ×ˢ Ioi 0) :=
  fun _ hp => ⟨mul_nonneg hgI hp.1, sig_pos hg ht0.le hp.2⟩

lemma mapsTo_w' (ht0 : 0 < t0) (hgI : 0 ≤ gI) :
    MapsTo (fun p : ℝ × ℝ => (gI * p.1, sig L gI t0 p.2)) (Ici 0 ×ˢ Ici t0) (Ici 0 ×ˢ Ici 0) :=
  fun _ hp => ⟨mul_nonneg hgI hp.1, sig_nonneg ht0.le hp.2⟩

lemma contOn_map (ht0 : 0 < t0) {S : Set ℝ} (hS : S ⊆ Ici t0) :
    ContinuousOn (fun p : ℝ × ℝ => (gI * p.1, sig L gI t0 p.2)) (Ici 0 ×ˢ S) :=
  (continuousOn_const.mul continuousOn_fst).prodMk
    ((sig_contOn (L := L) (gI := gI) (t0 := t0)).comp continuousOn_snd
      (fun _ hp => mem_Ici.2 (ht0.le.trans (hS hp.2))))

lemma contOn_t {f : ℝ → ℝ} (ht0 : 0 < t0) {S : Set ℝ} (hS : S ⊆ Ici t0)
    (hf : ContinuousOn f (Ici 0)) : ContinuousOn (fun p : ℝ × ℝ => f p.2) (Ici 0 ×ˢ S) :=
  hf.comp continuousOn_snd (fun _ hp => mem_Ici.2 (ht0.le.trans (hS hp.2)))

lemma w_contOn0 (ht0 : 0 < t0) (hgI : 0 ≤ gI)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => wF L gI t0 Z A p.1 p.2) (Ici 0 ×ˢ Ici t0) := by
  unfold wF
  exact (continuousOn_const.mul (contOn_t ht0 subset_rfl Ef_contOn)).mul
    (hZc.comp (contOn_map ht0 subset_rfl) (mapsTo_w' ht0 hgI))

lemma w_contOn (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 < t0) (hgI : 0 ≤ gI) :
    ContinuousOn (fun p : ℝ × ℝ => wF L gI t0 Z A p.1 p.2) (Ici 0 ×ˢ Ioi t0) := by
  unfold wF
  exact (continuousOn_const.mul (contOn_t ht0 Ioi_subset_Ici_self Ef_contOn)).mul
    (Z.cont.comp (contOn_map ht0 Ioi_subset_Ici_self) (mapsTo_w hg ht0 hgI))

lemma wT_contOn (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 < t0) (hgI : 0 ≤ gI) :
    ContinuousOn (fun p : ℝ × ℝ => wT L gI t0 Z A p.1 p.2) (Ici 0 ×ˢ Ioi t0) := by
  unfold wT
  have hE := contOn_t ht0 Ioi_subset_Ici_self (Ef_contOn (L := L) (d := d) (gI := gI) (t0 := t0))
  have hG := contOn_t ht0 Ioi_subset_Ici_self (BernoulliComp.diff_contOn L)
  have hγ := contOn_t ht0 Ioi_subset_Ici_self (BernoulliComp.gamma_contOn L)
  have hZ := Z.cont.comp (contOn_map ht0 Ioi_subset_Ici_self) (mapsTo_w hg ht0 hgI)
  have hZt := Z.cont_t.comp (contOn_map ht0 Ioi_subset_Ici_self) (mapsTo_w hg ht0 hgI)
  exact continuousOn_const.mul
    (((hE.mul ((continuousOn_const.sub (continuousOn_const.mul hG)).sub
      (continuousOn_const.mul hγ))).mul hZ).add ((hE.mul (continuousOn_const.mul hG)).mul hZt))

lemma wY_contOn (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 < t0) (hgI : 0 ≤ gI) :
    ContinuousOn (fun p : ℝ × ℝ => wY L gI t0 Z A p.1 p.2) (Ici 0 ×ˢ Ioi t0) := by
  unfold wY
  exact (continuousOn_const.mul (contOn_t ht0 Ioi_subset_Ici_self Ef_contOn)).mul
    (continuousOn_const.mul
      (Z.cont_y.comp (contOn_map ht0 Ioi_subset_Ici_self) (mapsTo_w hg ht0 hgI)))

lemma wYY_contOn (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 < t0) (hgI : 0 ≤ gI) :
    ContinuousOn (fun p : ℝ × ℝ => wYY L gI t0 Z A p.1 p.2) (Ici 0 ×ˢ Ioi t0) := by
  unfold wYY
  exact (continuousOn_const.mul (contOn_t ht0 Ioi_subset_Ici_self Ef_contOn)).mul
    (continuousOn_const.mul
      (Z.cont_yy.comp (contOn_map ht0 Ioi_subset_Ici_self) (mapsTo_w hg ht0 hgI)))

lemma w_hasDeriv_t (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 < t0) (hgI : 0 ≤ gI)
    {y : ℝ} (hy : 0 ≤ y) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (fun τ => wF L gI t0 Z A y τ) (wT L gI t0 Z A y t) t := by
  have htp : 0 < t := ht0.trans ht
  have hZ := (Z.hasDeriv_t (gI * y) (mul_nonneg hgI hy) (sig L gI t0 t)
    (sig_pos hg ht0.le ht)).comp t (sig_hasDerivAt (t0 := t0) htp)
  have hE := Ef_hasDerivAt (L := L) (d := d) (gI := gI) (t0 := t0) htp
  have hfun : (fun τ => wF L gI t0 Z A y τ) =
      fun τ => A * (Ef L d gI t0 τ * Z.uHat (gI * y) (sig L gI t0 τ)) := by
    funext τ; unfold wF; ring
  rw [hfun]
  refine ((hE.mul hZ).const_mul A).congr_deriv ?_
  unfold wT; simp only [Function.comp]; ring

lemma w_hasDeriv_y (hg : Tendsto L.g atTop (𝓝 gI)) (ht0 : 0 < t0) (hgI : 0 ≤ gI)
    {y : ℝ} (hy : 0 ≤ y) {t : ℝ} (ht : t0 < t) :
    HasDerivWithinAt (fun r => wF L gI t0 Z A r t) (wY L gI t0 Z A y t) (Ici 0) y := by
  have hZ := Z.hasDeriv_y (gI * y) (mul_nonneg hgI hy) (sig L gI t0 t) (sig_pos hg ht0.le ht)
  have hlin : HasDerivWithinAt (fun r : ℝ => gI * r) gI (Ici 0) y := by
    simpa using ((hasDerivAt_id y).const_mul gI).hasDerivWithinAt
  have hmaps : MapsTo (fun r : ℝ => gI * r) (Ici 0) (Ici 0) := fun r hr => mul_nonneg hgI hr
  have hfun : (fun r => wF L gI t0 Z A r t) =
      fun r => (A * Ef L d gI t0 t) * Z.uHat (gI * r) (sig L gI t0 t) := by
    funext r; unfold wF; ring
  rw [hfun]
  refine ((hZ.comp y hlin hmaps).const_mul (A * Ef L d gI t0 t)).congr_deriv ?_
  unfold wY; ring

lemma w_hasDeriv_yy {y : ℝ} (hgI : 0 < gI) (hy : 0 < y) {t : ℝ} (hσ : 0 < sig L gI t0 t) :
    HasDerivAt (fun r => wY L gI t0 Z A r t) (wYY L gI t0 Z A y t) y := by
  have hZ := Z.hasDeriv_yy (gI * y) (mul_pos hgI hy) (sig L gI t0 t) hσ
  have hlin : HasDerivAt (fun r : ℝ => gI * r) gI y := by
    simpa using (hasDerivAt_id y).const_mul gI
  have hfun : (fun r => wY L gI t0 Z A r t) =
      fun r => (A * Ef L d gI t0 t) * (gI * Z.uHat_y (gI * r) (sig L gI t0 t)) := by
    funext r; unfold wY; ring
  rw [hfun]
  refine (((hZ.comp y hlin).const_mul gI).const_mul (A * Ef L d gI t0 t)).congr_deriv ?_
  unfold wYY; ring

lemma w_neumann {t : ℝ} (hσ : 0 < sig L gI t0 t) : wY L gI t0 Z A 0 t = 0 := by
  unfold wY
  rw [mul_zero, Z.neumann _ hσ]; ring

/-- The residual identity: w_t - g⁻²(w_yy + ((d-1)/y) w_y) - (1 - dγ) w = - g_∞² g⁻² A E Z². -/
lemma w_resid (hgI : 0 < gI) {y : ℝ} (hy : 0 < y) {t : ℝ} (hσ : 0 < sig L gI t0 t) :
    wT L gI t0 Z A y t = (L.g t)⁻¹ ^ 2 * (wYY L gI t0 Z A y t + ((d : ℝ) - 1) / y * wY L gI t0 Z A y t) +
      (1 - (d : ℝ) * L.gamma t) * wF L gI t0 Z A y t -
      gI ^ 2 * (L.g t)⁻¹ ^ 2 * A * Ef L d gI t0 t * Z.uHat (gI * y) (sig L gI t0 t) ^ 2 := by
  unfold wT wYY wY wF
  rw [static_pde Z (mul_pos hgI hy) hσ]
  field_simp
  ring

end Reg

/-! ### The sandwich -/

/-- **Lower half of the sandwich.**  If 0 ≤ A ≤ 1 and A Z(g_∞ y, 0) ≤ û(y, t₀) (y ≥ 0), then
A E(t) Z(g_∞ y, σ(t)) ≤ û(y, t) for all y ≥ 0 and t > t₀. -/
theorem sandwich_lower (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    {gI : ℝ} (hg : Tendsto L.g atTop (𝓝 gI)) {t0 : ℝ} (ht0 : 0 < t0)
    {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hinit : ∀ y ≥ 0, A * Z.uHat (gI * y) 0 ≤ sol.uHat y t0) :
    ∀ y ≥ 0, ∀ t > t0, A * Ef L d gI t0 t * Z.uHat (gI * y) (sig L gI t0 t) ≤ sol.uHat y t := by
  have hgI1 : 1 ≤ gI := (L.one_le_g ht0.le).trans (SatSpeed.g_le_lim L hg ht0.le)
  have hgI : 0 < gI := by linarith
  obtain ⟨B, -, hB⟩ := Z.bdd
  intro y hy t ht
  have key := compare_general L d hd ht0.le (wF L gI t0 Z A) (wT L gI t0 Z A) (wY L gI t0 Z A) (wYY L gI t0 Z A)
    sol.uHat sol.uHat_t sol.uHat_y sol.uHat_yy
    (trace_shift_of_contOn (w_contOn0 Z A ht0 hgI.le hZc)) (trace_shift_sol sol ht0.le)
    (w_contOn Z A hg ht0 hgI.le) (wT_contOn Z A hg ht0 hgI.le) (wY_contOn Z A hg ht0 hgI.le)
    (wYY_contOn Z A hg ht0 hgI.le)
    (sol.cont.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (sol.cont_t.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (sol.cont_y.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (sol.cont_yy.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (fun y hy t ht => w_hasDeriv_t Z A hg ht0 hgI.le hy ht)
    (fun y hy t ht => w_hasDeriv_y Z A hg ht0 hgI.le hy ht)
    (fun y hy t ht => w_hasDeriv_yy Z A hgI hy (sig_pos hg ht0.le ht))
    (fun t ht => w_neumann Z A (sig_pos hg ht0.le ht))
    (fun y hy t ht => sol.hasDeriv_t y hy t (ht0.trans ht))
    (fun y hy t ht => sol.hasDeriv_y y hy t (ht0.trans ht))
    (fun y hy t ht => sol.hasDeriv_yy y hy t (ht0.trans ht))
    (fun t ht => sol.neumann t (ht0.trans ht))
    (B := A * 1 * B) ?_ (fun y hy t ht => sol.nonneg y hy t (ht0.trans ht).le) ?_ ?_ ?_
  · exact key y hy t ht
  · intro y hy t ht
    unfold wF
    have hZ0 := Z.nonneg (gI * y) (mul_nonneg hgI.le hy) _ (sig_nonneg (L := L) (gI := gI) ht0.le ht.le)
    have hZB := hB (gI * y) (mul_nonneg hgI.le hy) _ (sig_nonneg (L := L) (gI := gI) ht0.le ht.le)
    have hE1 := Ef_le_one (d := d) hg ht0.le ht.le
    have hE0 := Ef_pos (L := L) (d := d) (gI := gI) (t0 := t0) t
    have h1 : A * Ef L d gI t0 t ≤ A * 1 := mul_le_mul_of_nonneg_left hE1 hA0
    exact mul_le_mul h1 hZB hZ0 (by positivity)
  · intro y hy t ht hlt
    have hσ := sig_pos hg ht0.le ht
    rw [w_resid Z A hgI hy hσ]
    have hZ0 := Z.nonneg (gI * y) (mul_nonneg hgI.le hy.le) _ hσ.le
    have hE1 := Ef_le_one (d := d) hg ht0.le ht.le
    have hE0 := Ef_pos (L := L) (d := d) (gI := gI) (t0 := t0) t
    have hG := one_le_gIsq hg (ht0.trans ht).le
    set z := Z.uHat (gI * y) (sig L gI t0 t)
    set E := Ef L d gI t0 t
    set G := gI ^ 2 * (L.g t)⁻¹ ^ 2
    have hw : wF L gI t0 Z A y t = A * E * z := rfl
    rw [hw] at hlt ⊢
    -- need: -G A E z² ≤ -û A E z, i.e. A E z (û - G z) ≤ 0
    have hAE : A * E ≤ 1 := by nlinarith
    have hq := sol.nonneg y hy.le t (ht0.trans ht).le
    have h1 : sol.uHat y t * (A * E * z) ≤ (A * E * z) * (A * E * z) :=
      mul_le_mul_of_nonneg_right hlt.le (by positivity)
    have h2 : (A * E * z) * (A * E * z) ≤ G * A * E * z ^ 2 := by
      have : (A * E) * (A * E * z ^ 2) ≤ G * (A * E * z ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have hgG : G * A * E * z ^ 2 = gI ^ 2 * (L.g t)⁻¹ ^ 2 * A * E * z ^ 2 := rfl
    nlinarith
  · intro y hy t ht _
    rw [sol.pde y hy t (ht0.trans ht)]
  · intro y hy
    unfold wF
    rw [Ef_self, sig_self, mul_one]
    exact hinit y hy

/-- **Upper half of the sandwich.**  If A E(t) ≥ g_∞²/g(t)² for t > t₀ and
û(y, t₀) ≤ A Z(g_∞ y, 0) (y ≥ 0), then û(y, t) ≤ A E(t) Z(g_∞ y, σ(t)) for y ≥ 0, t > t₀. -/
theorem sandwich_upper (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    {gI : ℝ} (hg : Tendsto L.g atTop (𝓝 gI)) {t0 : ℝ} (ht0 : 0 < t0)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t > t0, gI ^ 2 * (L.g t)⁻¹ ^ 2 ≤ A * Ef L d gI t0 t)
    (hinit : ∀ y ≥ 0, sol.uHat y t0 ≤ A * Z.uHat (gI * y) 0) :
    ∀ y ≥ 0, ∀ t > t0, sol.uHat y t ≤ A * Ef L d gI t0 t * Z.uHat (gI * y) (sig L gI t0 t) := by
  have hgI1 : 1 ≤ gI := (L.one_le_g ht0.le).trans (SatSpeed.g_le_lim L hg ht0.le)
  have hgI : 0 < gI := by linarith
  obtain ⟨M, -, hM⟩ := sol.bdd
  intro y hy t ht
  have key := compare_general L d hd ht0.le
    sol.uHat sol.uHat_t sol.uHat_y sol.uHat_yy (wF L gI t0 Z A) (wT L gI t0 Z A) (wY L gI t0 Z A) (wYY L gI t0 Z A)
    (trace_shift_sol sol ht0.le) (trace_shift_of_contOn (w_contOn0 Z A ht0 hgI.le hZc))
    (sol.cont.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (sol.cont_t.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (sol.cont_y.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (sol.cont_yy.mono (prod_mono subset_rfl (Ioi_subset_Ioi ht0.le)))
    (w_contOn Z A hg ht0 hgI.le) (wT_contOn Z A hg ht0 hgI.le) (wY_contOn Z A hg ht0 hgI.le)
    (wYY_contOn Z A hg ht0 hgI.le)
    (fun y hy t ht => sol.hasDeriv_t y hy t (ht0.trans ht))
    (fun y hy t ht => sol.hasDeriv_y y hy t (ht0.trans ht))
    (fun y hy t ht => sol.hasDeriv_yy y hy t (ht0.trans ht))
    (fun t ht => sol.neumann t (ht0.trans ht))
    (fun y hy t ht => w_hasDeriv_t Z A hg ht0 hgI.le hy ht)
    (fun y hy t ht => w_hasDeriv_y Z A hg ht0 hgI.le hy ht)
    (fun y hy t ht => w_hasDeriv_yy Z A hgI hy (sig_pos hg ht0.le ht))
    (fun t ht => w_neumann Z A (sig_pos hg ht0.le ht))
    (B := M) (fun y hy t ht => hM y hy t (ht0.trans ht).le) ?_ ?_ ?_ ?_
  · exact key y hy t ht
  · intro y hy t ht
    unfold wF
    have hZ0 := Z.nonneg (gI * y) (mul_nonneg hgI.le hy) _ (sig_nonneg (L := L) (gI := gI) ht0.le ht.le)
    have hE0 := Ef_pos (L := L) (d := d) (gI := gI) (t0 := t0) t
    positivity
  · intro y hy t ht hlt
    rw [sol.pde y hy t (ht0.trans ht)]
    have hq := sol.nonneg y hy.le t (ht0.trans ht).le
    have : wF L gI t0 Z A y t * sol.uHat y t ≤ sol.uHat y t ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hlt.le hq
    linarith
  · intro y hy t ht _
    have hσ := sig_pos hg ht0.le ht
    rw [w_resid Z A hgI hy hσ]
    have hZ0 := Z.nonneg (gI * y) (mul_nonneg hgI.le hy.le) _ hσ.le
    have hE0 := Ef_pos (L := L) (d := d) (gI := gI) (t0 := t0) t
    have hAt := hA t ht
    set z := Z.uHat (gI * y) (sig L gI t0 t)
    set E := Ef L d gI t0 t
    set G := gI ^ 2 * (L.g t)⁻¹ ^ 2
    have hw : wF L gI t0 Z A y t = A * E * z := rfl
    rw [hw]
    have : G * (A * E * z ^ 2) ≤ (A * E) * (A * E * z ^ 2) :=
      mul_le_mul_of_nonneg_right hAt (by positivity)
    have hgG : gI ^ 2 * (L.g t)⁻¹ ^ 2 * A * E * z ^ 2 = G * (A * E * z ^ 2) := by ring
    nlinarith
  · intro y hy
    unfold wF
    rw [Ef_self, sig_self, mul_one]
    exact hinit y hy

end GrowingHost.SatRadial

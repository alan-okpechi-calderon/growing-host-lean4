/-
  GrowingHost/ColsonL2.lean

  Proof of `colson_weighted_L2_ceiling` (Deep.lean [5/15]; rev3 Theorem (colson-L2-d),
  eq:colson-L2-d, proof at tex:1343-1359):

    `colson_weighted_L2_ceiling_proof` — statement copied verbatim from `Deep.lean`:
      ∫_{y₀+r}^∞ N̂(y,t)² y^{d-1} dy ≤ ‖N̂₀‖²_{L²_rad} · exp(2 G_d(t) - r²/(2 s(t))).

  Method (the paper's truncated weighted energy argument, with a C¹ weight).  For y > 0 the
  tumour equation is in divergence form, yⁿ·[(1-M̂)(N̂_yy + (n/y) N̂_y) - M̂_y N̂_y]
  = (yⁿ (1-M̂) N̂_y)_y (n = d - 1, `flux_identity`).  Fix r > 0, t₁ > 0,
  λ = r/(2 s(t₁)), R ≥ y₀ + r + 1, and the weight ψ(y) = e^{2λ h(y)} χ_R(y)² where
    h(y) = ∫_{y₀}^{y} st(y₀ + r + 1 - τ) dτ   (st = `Real.smoothTransition`; 0 ≤ h' ≤ 1,
           h' = 1 on (-∞, y₀ + r], h' = 0 on [y₀ + r + 1, ∞), h ≤ 0 on [0, y₀], h ≥ r on
           [y₀ + r, ∞), h ≤ r + 1 on [y₀ + r + 1, ∞))  — a C¹ version of min(y - y₀, ·);
    χ_R(y) = st(2 - y/R)   (= 1 on [0, R], = 0 at 2R, |χ_R'| ≤ C/R).
  Since h'·χ_R' ≡ 0, ψ'² ≤ 4ψ(λ²ψ + e^{2λ(r+1)} χ_R'²) (`psiW'_sq_le`).  For
  E(t) = ∫₀^{2R} ψ N̂² yⁿ: differentiation under the integral (`hasDerivAt_En`), the PDE,
  one integration by parts on [0, 2R] (boundary terms vanish: ψ(2R) = 0, N̂_y(0,t) = 0;
  `integral_Df`), Young's inequality (`young_absorb`), 0 ≤ 1 - M̂ ≤ 1 and -N̂³ ≤ 0 give
      E' ≤ 2(g⁻²λ² + 1 - dγ) E + 2 e^{2λ(r+1)} C² R⁻² E_b    (`EnD_le`, g⁻² ≤ 1),
  with E_b the bound of `hE` on [0, t₁].  E(t) → E(0) as t ↓ 0 by the L¹_loc trace and
  boundedness of N̂ (`En_tendsto`), and E(0) ≤ ‖N̂₀‖² since ψ ≤ 1 on [0, y₀] and N̂₀ = 0 beyond
  y₀ (`En_zero_le`).  Grönwall with the factor e^{-2G_d - 2λ² s} (`gronwall_time`) and
  e^{2λr}∫_{y₀+r}^{R} N̂² yⁿ ≤ E(t₁) (`En_ge`), then R → ∞ (the cut-off term is O(R⁻²);
  `hL2` gives the limit of the left side), give
      ∫_{y₀+r}^∞ N̂(t₁)² yⁿ ≤ ‖N̂₀‖² e^{2G_d(t₁) + 2λ² s(t₁) - 2λr},
  and 2λ²s - 2λr = -r²/(2s) for λ = r/(2s).  The paper's K → ∞ step is not needed: the
  truncation level of h is r + 1.  Hypotheses `hκ`, `hN0` and the matrix model are not used.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MaxPrinciple
import GrowingHost.Bernoulli

open Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace GrowingHost

namespace ColsonL2

/-! ### The smooth transition function and its derivative -/

/-- st = Mathlib's `Real.smoothTransition` (C^∞, 0 on (-∞, 0], 1 on [1, ∞), values in [0, 1]). -/
def st (x : ℝ) : ℝ := Real.smoothTransition x
/-- Its derivative. -/
def st' (x : ℝ) : ℝ := deriv Real.smoothTransition x

lemma hasDerivAt_st (x : ℝ) : HasDerivAt st (st' x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt

lemma continuous_st : Continuous st := Real.smoothTransition.continuous

lemma continuous_st' : Continuous st' :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)

lemma st_nonneg (x : ℝ) : 0 ≤ st x := Real.smoothTransition.nonneg x
lemma st_le_one (x : ℝ) : st x ≤ 1 := Real.smoothTransition.le_one x
lemma st_of_one_le {x : ℝ} (hx : 1 ≤ x) : st x = 1 := Real.smoothTransition.one_of_one_le hx
lemma st_of_nonpos {x : ℝ} (hx : x ≤ 0) : st x = 0 := Real.smoothTransition.zero_of_nonpos hx

lemma st'_of_one_lt {x : ℝ} (hx : 1 < x) : st' x = 0 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  unfold st'
  rw [hev.deriv_eq]
  simp

lemma st'_of_neg {x : ℝ} (hx : x < 0) : st' x = 0 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  unfold st'
  rw [hev.deriv_eq]
  simp

lemma exists_st'_bound : ∃ C, 0 ≤ C ∧ ∀ x, |st' x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_st'.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · rw [st'_of_neg hx, abs_zero]; exact hC0
  rcases lt_or_ge 1 x with hx1 | hx1
  · rw [st'_of_one_lt hx1, abs_zero]; exact hC0
  exact hC x ⟨hx, hx1⟩

/-! ### The weight ψ(y) = e^{2λ h(y)} χ_R(y)² -/

/-- h(y) = ∫_{y₀}^{y} st(y₀ + r + 1 - τ) dτ: h' ∈ [0, 1], h' = 1 on (-∞, y₀ + r], h' = 0 on
[y₀ + r + 1, ∞); h ≤ 0 on (-∞, y₀], h ≥ r on [y₀ + r, ∞), h ≤ r + 1 on [y₀ + r + 1, ∞). -/
def hh (y0 r y : ℝ) : ℝ := ∫ τ in y0..y, st (y0 + r + 1 - τ)

/-- χ_R(y) = st(2 - y/R): 1 on (-∞, R], 0 at 2R. -/
def chi (R y : ℝ) : ℝ := st (2 - y / R)
/-- χ_R'(y). -/
def chi' (R y : ℝ) : ℝ := st' (2 - y / R) * (-(1 / R))

/-- ψ(y) = e^{2λ h(y)} χ_R(y)². -/
def psiW (y0 r lam R y : ℝ) : ℝ := exp (2 * lam * hh y0 r y) * chi R y ^ 2
/-- ψ'(y). -/
def psiW' (y0 r lam R y : ℝ) : ℝ :=
  exp (2 * lam * hh y0 r y) * (2 * lam * st (y0 + r + 1 - y)) * chi R y ^ 2 +
    exp (2 * lam * hh y0 r y) * (2 * chi R y * chi' R y)

lemma continuous_st_shift (y0 r : ℝ) : Continuous fun τ => st (y0 + r + 1 - τ) :=
  continuous_st.comp (continuous_const.sub continuous_id)

lemma hasDerivAt_hh (y0 r y : ℝ) : HasDerivAt (hh y0 r) (st (y0 + r + 1 - y)) y :=
  ((continuous_st_shift y0 r).integral_hasStrictDerivAt y0 y).hasDerivAt

lemma continuous_hh (y0 r : ℝ) : Continuous (hh y0 r) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_hh y0 r y).continuousAt

lemma hasDerivAt_chi (R y : ℝ) : HasDerivAt (chi R) (chi' R y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 2 - y / R) (-(1 / R)) y := by
    simpa using ((hasDerivAt_id y).div_const R).const_sub 2
  exact (hasDerivAt_st (2 - y / R)).comp y h1

lemma continuous_chi (R : ℝ) : Continuous (chi R) := by
  unfold chi; exact continuous_st.comp (by fun_prop)

lemma continuous_chi' (R : ℝ) : Continuous (chi' R) := by
  unfold chi'; exact (continuous_st'.comp (by fun_prop)).mul continuous_const

lemma hasDerivAt_psiW (y0 r lam R y : ℝ) :
    HasDerivAt (psiW y0 r lam R) (psiW' y0 r lam R y) y := by
  have e1 : HasDerivAt (fun y => exp (2 * lam * hh y0 r y))
      (exp (2 * lam * hh y0 r y) * (2 * lam * st (y0 + r + 1 - y))) y :=
    ((hasDerivAt_hh y0 r y).const_mul (2 * lam)).exp
  have e2 : HasDerivAt (fun y => chi R y ^ 2) (2 * chi R y * chi' R y) y := by
    have := (hasDerivAt_chi R y).pow 2
    refine this.congr_deriv ?_
    simp
  refine (e1.mul e2).congr_deriv ?_
  unfold psiW'; ring

lemma continuous_psiW (y0 r lam R : ℝ) : Continuous (psiW y0 r lam R) := by
  unfold psiW
  exact (continuous_exp.comp (continuous_const.mul (continuous_hh y0 r))).mul
    ((continuous_chi R).pow 2)

lemma continuous_psiW' (y0 r lam R : ℝ) : Continuous (psiW' y0 r lam R) := by
  unfold psiW'
  have he : Continuous fun y => exp (2 * lam * hh y0 r y) :=
    continuous_exp.comp (continuous_const.mul (continuous_hh y0 r))
  exact ((he.mul (continuous_const.mul (continuous_st_shift y0 r))).mul
    ((continuous_chi R).pow 2)).add
    (he.mul ((continuous_const.mul (continuous_chi R)).mul (continuous_chi' R)))

lemma psiW_nonneg (y0 r lam R y : ℝ) : 0 ≤ psiW y0 r lam R y :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

lemma chi_le_one (R y : ℝ) : chi R y ≤ 1 := st_le_one _
lemma chi_nonneg (R y : ℝ) : 0 ≤ chi R y := st_nonneg _

lemma chi_eq_one {R y : ℝ} (hR : 0 < R) (hy : y ≤ R) : chi R y = 1 := by
  unfold chi
  apply st_of_one_le
  have : y / R ≤ 1 := (div_le_one hR).mpr hy
  linarith

lemma chi'_eq_zero {R y : ℝ} (hR : 0 < R) (hy : y < R) : chi' R y = 0 := by
  unfold chi'
  rw [st'_of_one_lt, zero_mul]
  have : y / R < 1 := (div_lt_one hR).mpr hy
  linarith

lemma chi_two_mul {R : ℝ} (hR : 0 < R) : chi R (2 * R) = 0 := by
  unfold chi
  apply st_of_nonpos
  rw [mul_div_assoc, div_self hR.ne']; norm_num

lemma psiW_two_mul (y0 r lam : ℝ) {R : ℝ} (hR : 0 < R) : psiW y0 r lam R (2 * R) = 0 := by
  simp [psiW, chi_two_mul hR]

lemma hh_nonpos {y0 r y : ℝ} (hy : y ≤ y0) : hh y0 r y ≤ 0 := by
  unfold hh
  rw [intervalIntegral.integral_symm]
  have := intervalIntegral.integral_nonneg (μ := volume) hy (fun τ _ => st_nonneg (y0 + r + 1 - τ))
  linarith

lemma hh_ge {y0 r y : ℝ} (hr : 0 ≤ r) (hy : y0 + r ≤ y) : r ≤ hh y0 r y := by
  unfold hh
  have hc := continuous_st_shift y0 r
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y0 + r)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ τ in y0..y0 + r, st (y0 + r + 1 - τ) = r := by
    have : ∫ τ in y0..y0 + r, st (y0 + r + 1 - τ) = ∫ τ in y0..y0 + r, (1 : ℝ) := by
      refine intervalIntegral.integral_congr (fun τ hτ => ?_)
      rw [uIcc_of_le (by linarith)] at hτ
      exact st_of_one_le (by linarith [hτ.2])
    rw [this]; simp
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hy (fun τ _ => st_nonneg (y0 + r + 1 - τ))
  linarith

lemma hh_le {y0 r y : ℝ} (hr : 0 ≤ r) (hy : y0 + r + 1 ≤ y) : hh y0 r y ≤ r + 1 := by
  unfold hh
  have hc := continuous_st_shift y0 r
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y0 + r + 1)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ τ in y0..y0 + r + 1, st (y0 + r + 1 - τ) ≤ ∫ τ in y0..y0 + r + 1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      intervalIntegrable_const (fun τ _ => st_le_one _)
  have h2 : ∫ τ in y0 + r + 1..y, st (y0 + r + 1 - τ) = 0 := by
    have : ∫ τ in y0 + r + 1..y, st (y0 + r + 1 - τ) = ∫ τ in y0 + r + 1..y, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun τ hτ => ?_)
      rw [uIcc_of_le hy] at hτ
      exact st_of_nonpos (by linarith [hτ.1])
    rw [this]; simp
  rw [h2]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  linarith

lemma psiW_le_one {y0 r lam R y : ℝ} (hlam : 0 ≤ lam) (hy : y ≤ y0) : psiW y0 r lam R y ≤ 1 := by
  unfold psiW
  have h1 : exp (2 * lam * hh y0 r y) ≤ 1 := by
    rw [exp_le_one_iff]
    have := hh_nonpos (r := r) hy
    nlinarith
  have h2 : chi R y ^ 2 ≤ 1 := pow_le_one₀ (chi_nonneg R y) (chi_le_one R y)
  calc exp (2 * lam * hh y0 r y) * chi R y ^ 2 ≤ 1 * 1 :=
        mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
    _ = 1 := by ring

lemma psiW_ge {y0 r lam R y : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hR : 0 < R)
    (hy : y0 + r ≤ y) (hyR : y ≤ R) : exp (2 * lam * r) ≤ psiW y0 r lam R y := by
  unfold psiW
  rw [chi_eq_one hR hyR, one_pow, mul_one, exp_le_exp]
  have := hh_ge hr hy
  nlinarith

/-- The key weight inequality ψ'² ≤ 4ψ(λ²ψ + e^{2λ(r+1)} χ_R'²), valid when R ≥ y₀ + r + 1. -/
lemma psiW'_sq_le {y0 r lam R y : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hR : 0 < R)
    (hRY : y0 + r + 1 ≤ R) :
    psiW' y0 r lam R y ^ 2 ≤
      4 * psiW y0 r lam R y *
        (lam ^ 2 * psiW y0 r lam R y + exp (2 * lam * (r + 1)) * chi' R y ^ 2) := by
  set e := exp (2 * lam * hh y0 r y) with he
  have he0 : 0 < e := exp_pos _
  rcases lt_or_ge y R with hy | hy
  · have hc' := chi'_eq_zero hR hy
    have hq0 := st_nonneg (y0 + r + 1 - y)
    have hq1 := st_le_one (y0 + r + 1 - y)
    set q := st (y0 + r + 1 - y)
    set c := chi R y
    unfold psiW' psiW
    rw [hc', ← he]
    have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
    have h4 : 0 ≤ e ^ 2 * c ^ 4 * lam ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq2 h4]
  · have hq : st (y0 + r + 1 - y) = 0 := st_of_nonpos (by linarith)
    have hh1 := hh_le hr (show y0 + r + 1 ≤ y by linarith)
    have hE : e ≤ exp (2 * lam * (r + 1)) := by
      rw [he, exp_le_exp]; nlinarith
    set c := chi R y
    set c' := chi' R y
    unfold psiW' psiW
    rw [hq, ← he]
    have h5 : 0 ≤ e * c ^ 2 * c' ^ 2 := by positivity
    have h6 : 0 ≤ e * c ^ 2 * (lam ^ 2 * (e * c ^ 2)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hE h5]

/-! ### Algebraic lemmas -/

/-- Young's inequality in the form used to absorb the gradient cross-term:
if ψ ≥ 0, B ≥ 0 and ψ'² ≤ 4ψB, then -(ψ q² + ψ' N q) ≤ B N². -/
lemma young_absorb {ψ ψ' B N q : ℝ} (hψ : 0 ≤ ψ) (hB : 0 ≤ B) (h : ψ' ^ 2 ≤ 4 * ψ * B) :
    -(ψ * q ^ 2 + ψ' * N * q) ≤ B * N ^ 2 := by
  rcases hψ.lt_or_eq with hψ | hψ
  · have h1 : 0 ≤ (2 * ψ * q + ψ' * N) ^ 2 + (4 * ψ * B - ψ' ^ 2) * N ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    have h2 : 4 * ψ * (ψ * q ^ 2 + ψ' * N * q + B * N ^ 2) =
        (2 * ψ * q + ψ' * N) ^ 2 + (4 * ψ * B - ψ' ^ 2) * N ^ 2 := by ring
    have h3 : 4 * ψ * 0 ≤ 4 * ψ * (ψ * q ^ 2 + ψ' * N * q + B * N ^ 2) := by
      rw [h2]; simpa using h1
    have h4 := le_of_mul_le_mul_left h3 (by linarith)
    linarith
  · subst hψ
    have : ψ' ^ 2 ≤ 0 := by simpa using h
    have hψ' : ψ' = 0 := by nlinarith [sq_nonneg ψ']
    subst hψ'
    simp only [zero_mul, add_zero, neg_zero]
    exact mul_nonneg hB (sq_nonneg _)

/-- The pointwise energy inequality, in purely algebraic form. -/
lemma alg_pointwise {a c ψ ψ' X A lam N Nt Ny M p T Dv : ℝ} (ha : 0 ≤ a) (hψ : 0 ≤ ψ)
    (hX : 0 ≤ X) (hXA : X ≤ A) (hN : 0 ≤ N) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hp : 0 ≤ p)
    (hyoung : ψ' ^ 2 ≤ 4 * ψ * (lam ^ 2 * ψ + X))
    (hpde : Nt = a * T + c * N - N ^ 2) (hT : p * T = Dv) :
    ψ * (2 * N * Nt * p) ≤
      2 * a * ((ψ' * N + ψ * Ny) * (p * ((1 - M) * Ny)) + ψ * N * Dv) +
        2 * (a * lam ^ 2 + c) * (ψ * (N ^ 2 * p)) + 2 * a * A * (N ^ 2 * p) := by
  have hB : 0 ≤ lam ^ 2 * ψ + X := by positivity
  have hy := young_absorb (N := N) (q := Ny) hψ hB hyoung
  have h1 : 0 ≤ p * (1 - M) := mul_nonneg hp (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hy h1
  have h3 : p * (1 - M) * ((lam ^ 2 * ψ + X) * N ^ 2) ≤ p * ((lam ^ 2 * ψ + X) * N ^ 2) := by
    have : 0 ≤ p * M * ((lam ^ 2 * ψ + X) * N ^ 2) := by positivity
    nlinarith
  have h4 : X * (N ^ 2 * p) ≤ A * (N ^ 2 * p) :=
    mul_le_mul_of_nonneg_right hXA (by positivity)
  have h5 : 0 ≤ a * (p * (1 - M) * (ψ * Ny ^ 2 + ψ' * N * Ny) + lam ^ 2 * ψ * (N ^ 2 * p) +
      A * (N ^ 2 * p)) := by
    apply mul_nonneg ha
    nlinarith
  have h6 : 0 ≤ ψ * (N ^ 3 * p) := by positivity
  have key : 2 * a * ((ψ' * N + ψ * Ny) * (p * ((1 - M) * Ny)) + ψ * N * Dv) +
        2 * (a * lam ^ 2 + c) * (ψ * (N ^ 2 * p)) + 2 * a * A * (N ^ 2 * p) -
        ψ * (2 * N * Nt * p) =
      2 * (a * (p * (1 - M) * (ψ * Ny ^ 2 + ψ' * N * Ny) + lam ^ 2 * ψ * (N ^ 2 * p) +
        A * (N ^ 2 * p))) + 2 * (ψ * (N ^ 3 * p)) := by
    rw [hpde, ← hT]; ring
  linarith

/-- The radial divergence identity yⁿ (L N) = (yⁿ (1 - M) N_y)_y for y > 0. -/
lemma flux_identity (n : ℕ) {y M My Ny Nyy : ℝ} (hy : 0 < y) :
    y ^ n * ((1 - M) * (Nyy + (((n + 1 : ℕ) : ℝ) - 1) / y * Ny) - My * Ny) =
      (n : ℝ) * y ^ (n - 1) * ((1 - M) * Ny) + y ^ n * (-My * Ny + (1 - M) * Nyy) := by
  rcases n with _ | k
  · simp; ring
  · rw [show k + 1 - 1 = k by omega]
    push_cast
    field_simp
    ring

/-! ### The truncated weighted energy of a Colson solution -/

section Energy

variable {L : GrowthLaw} {n : ℕ} {κ : ℝ} {model : MatrixModel}
  (sol : ColsonSol L (n + 1) κ model) (y0 r lam R : ℝ)

/-- F(t, y) = ψ(y) N̂(y, t)² yⁿ. -/
def Fi (t y : ℝ) : ℝ := psiW y0 r lam R y * (sol.NHat y t ^ 2 * y ^ n)
/-- ∂_t F(t, y). -/
def Fi' (t y : ℝ) : ℝ := psiW y0 r lam R y * (2 * sol.NHat y t * sol.NHat_t y t * y ^ n)
/-- E(t) = ∫₀^{2R} ψ N̂² yⁿ dy. -/
def En (t : ℝ) : ℝ := ∫ y in (0:ℝ)..2 * R, Fi sol y0 r lam R t y
/-- ∫₀^{2R} ∂_t F. -/
def EnD (t : ℝ) : ℝ := ∫ y in (0:ℝ)..2 * R, Fi' sol y0 r lam R t y

/-- The flux G = ψ N̂ yⁿ (1 - M̂) N̂_y. -/
def Gf (t y : ℝ) : ℝ :=
  psiW y0 r lam R y * sol.NHat y t * (y ^ n * ((1 - sol.MHat y t) * sol.NHat_y y t))
/-- Its y-derivative (for y > 0). -/
def Df (t y : ℝ) : ℝ :=
  (psiW' y0 r lam R y * sol.NHat y t + psiW y0 r lam R y * sol.NHat_y y t) *
      (y ^ n * ((1 - sol.MHat y t) * sol.NHat_y y t)) +
    psiW y0 r lam R y * sol.NHat y t *
      ((n : ℝ) * y ^ (n - 1) * ((1 - sol.MHat y t) * sol.NHat_y y t) +
        y ^ n * (-sol.MHat_y y t * sol.NHat_y y t + (1 - sol.MHat y t) * sol.NHat_yy y t))

lemma contOn_Fi {t : ℝ} (ht : 0 < t) : ContinuousOn (fun y => Fi sol y0 r lam R t y) (Ici 0) := by
  have hN := MaxPrinciple.slice sol.N_cont ht
  exact (continuous_psiW y0 r lam R).continuousOn.mul ((hN.pow 2).mul (continuous_pow n).continuousOn)

lemma contOn_Fi' : ContinuousOn (fun p : ℝ × ℝ => Fi' sol y0 r lam R p.2 p.1) (Ici 0 ×ˢ Ioi 0) := by
  unfold Fi'
  refine ((continuous_psiW y0 r lam R).comp continuous_fst).continuousOn.mul ?_
  refine ((continuousOn_const.mul sol.N_cont).mul sol.cont_Nt).mul ?_
  exact (continuous_fst.pow n).continuousOn

lemma contOn_Df {t : ℝ} (ht : 0 < t) : ContinuousOn (fun y => Df sol y0 r lam R t y) (Ici 0) := by
  have hN := MaxPrinciple.slice sol.N_cont ht
  have hM := MaxPrinciple.slice sol.M_cont ht
  have hNy := MaxPrinciple.slice sol.cont_Ny ht
  have hNyy := MaxPrinciple.slice sol.cont_Nyy ht
  have hMy := MaxPrinciple.slice sol.cont_My ht
  have hp := (continuous_psiW y0 r lam R).continuousOn (s := Ici (0:ℝ))
  have hp' := (continuous_psiW' y0 r lam R).continuousOn (s := Ici (0:ℝ))
  have hpow := (continuous_pow n).continuousOn (s := Ici (0:ℝ))
  have hpow1 := (continuous_pow (n - 1)).continuousOn (s := Ici (0:ℝ))
  have hc : ContinuousOn (fun _ : ℝ => (n : ℝ)) (Ici 0) := continuousOn_const
  have h1M := (continuousOn_const (c := (1:ℝ))).sub hM
  unfold Df
  exact (((hp'.mul hN).add (hp.mul hNy)).mul (hpow.mul (h1M.mul hNy))).add
    ((hp.mul hN).mul (((hc.mul hpow1).mul (h1M.mul hNy)).add
      (hpow.mul ((hMy.neg.mul hNy).add (h1M.mul hNyy)))))

lemma contOn_Gf {t : ℝ} (ht : 0 < t) : ContinuousOn (fun y => Gf sol y0 r lam R t y) (Ici 0) := by
  have hN := MaxPrinciple.slice sol.N_cont ht
  have hM := MaxPrinciple.slice sol.M_cont ht
  have hNy := MaxPrinciple.slice sol.cont_Ny ht
  have hp := (continuous_psiW y0 r lam R).continuousOn (s := Ici (0:ℝ))
  have hpow := (continuous_pow n).continuousOn (s := Ici (0:ℝ))
  exact (hp.mul hN).mul (hpow.mul ((continuousOn_const.sub hM).mul hNy))

lemma hasDerivAt_Gf {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Gf sol y0 r lam R t y) (Df sol y0 r lam R t y) y := by
  have eN : HasDerivAt (fun r => sol.NHat r t) (sol.NHat_y y t) y :=
    (sol.hasDeriv_Ny y hy.le t ht).hasDerivAt (Ici_mem_nhds hy)
  have e1 := (hasDerivAt_psiW y0 r lam R y).mul eN
  have e3 := (hasDerivAt_pow n y).mul (((sol.hasDeriv_My y hy t ht).const_sub 1).mul
    (sol.hasDeriv_Nyy y hy t ht))
  exact e1.mul e3

lemma integral_Df (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    ∫ y in (0:ℝ)..2 * R, Df sol y0 r lam R t y = 0 := by
  have h2R : (0:ℝ) < 2 * R := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2R.le
    ((contOn_Gf sol y0 r lam R ht).mono Icc_subset_Ici_self)
    (fun y hy => hasDerivAt_Gf sol y0 r lam R ht hy.1)
    (((contOn_Df sol y0 r lam R ht).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc h2R.le)]
  simp [Gf, psiW_two_mul y0 r lam hR, sol.neumann t ht]

lemma hasDerivAt_En (hR : 0 < R) {t0 : ℝ} (ht0 : 0 < t0) :
    HasDerivAt (En sol y0 r lam R) (EnD sol y0 r lam R t0) t0 := by
  have h2R : (0:ℝ) < 2 * R := by linarith
  have hsub : Ι (0:ℝ) (2 * R) ⊆ Ici 0 := by
    rw [uIoc_of_le h2R.le]; exact fun y hy => le_of_lt hy.1
  have hsubc : uIcc (0:ℝ) (2 * R) ⊆ Ici 0 := by
    rw [uIcc_of_le h2R.le]; exact Icc_subset_Ici_self
  have hKs : Icc (0:ℝ) (2 * R) ×ˢ Icc (t0 / 2) (2 * t0) ⊆ Ici 0 ×ˢ Ioi 0 := by
    intro p hp
    exact ⟨hp.1.1, lt_of_lt_of_le (by linarith) hp.2.1⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((contOn_Fi' sol y0 r lam R).mono hKs)
  have hs : Ioo (t0 / 2) (2 * t0) ∈ 𝓝 t0 := Ioo_mem_nhds (by linarith) (by linarith)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * R) (bound := fun _ => M)
    (F := fun t y => Fi sol y0 r lam R t y)
    (F' := fun t y => Fi' sol y0 r lam R t y) hs ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [Ioi_mem_nhds ht0] with t ht
    exact ((contOn_Fi sol y0 r lam R ht).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact ((contOn_Fi sol y0 r lam R ht0).mono hsubc).intervalIntegrable
  · have hc : ContinuousOn (fun y => Fi' sol y0 r lam R t0 y) (Ici 0) :=
      MaxPrinciple.slice (f := fun y t => Fi' sol y0 r lam R t y) (contOn_Fi' sol y0 r lam R) ht0
    exact (hc.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun y hy t ht => ?_
    rw [uIoc_of_le h2R.le] at hy
    exact hM (y, t) ⟨Ioc_subset_Icc_self hy, Ioo_subset_Icc_self ht⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun y hy t ht => ?_
    rw [uIoc_of_le h2R.le] at hy
    have htpos : 0 < t := lt_trans (by linarith) ht.1
    have e := (((sol.hasDeriv_Nt y (le_of_lt hy.1) t htpos).pow 2).mul_const (y ^ n)).const_mul
      (psiW y0 r lam R y)
    unfold Fi Fi'
    refine e.congr_deriv ?_
    norm_num

/-- The pointwise energy inequality for the solution, at 0 < y, t > 0. -/
lemma pointwise {C : ℝ} (hC : ∀ x, |st' x| ≤ C) (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hR : 0 < R)
    (hRY : y0 + r + 1 ≤ R) {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    Fi' sol y0 r lam R t y ≤
      2 * (L.g t)⁻¹ ^ 2 * Df sol y0 r lam R t y +
        2 * ((L.g t)⁻¹ ^ 2 * lam ^ 2 + (1 - ((n + 1 : ℕ) : ℝ) * L.gamma t)) *
          Fi sol y0 r lam R t y +
        2 * (L.g t)⁻¹ ^ 2 * (exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2) *
          (sol.NHat y t ^ 2 * y ^ n) := by
  have hXA : exp (2 * lam * (r + 1)) * chi' R y ^ 2 ≤ exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2 := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have h1 : st' (2 - y / R) ^ 2 ≤ C ^ 2 := by
      have := hC (2 - y / R)
      have h0 : 0 ≤ C := (abs_nonneg _).trans this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : chi' R y ^ 2 = st' (2 - y / R) ^ 2 / R ^ 2 := by
      unfold chi'; field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  unfold Fi Fi' Df
  exact alg_pointwise (ha := by positivity) (psiW_nonneg y0 r lam R y)
    (by positivity) hXA (sol.N_nonneg y hy.le t ht.le) (sol.M_nonneg y hy.le t ht.le)
    (sol.M_le_one y hy.le t ht.le) (pow_nonneg hy.le n) (psiW'_sq_le hr hlam hR hRY)
    (sol.tumour_pde y hy t ht) (flux_identity n hy)

/-- The energy inequality E' ≤ 2(g⁻² λ² + 1 - dγ) E + 2 A E_b. -/
lemma EnD_le {C : ℝ} (hC : ∀ x, |st' x| ≤ C) (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hR : 0 < R)
    (hRY : y0 + r + 1 ≤ R) {t : ℝ} (ht : 0 < t) {Eb : ℝ}
    (hint : IntegrableOn (fun y => sol.NHat y t ^ 2 * y ^ n) (Ioi 0))
    (hEb : (∫ y in Ioi (0:ℝ), sol.NHat y t ^ 2 * y ^ n) ≤ Eb) :
    EnD sol y0 r lam R t ≤
      2 * ((L.g t)⁻¹ ^ 2 * lam ^ 2 + (1 - ((n + 1 : ℕ) : ℝ) * L.gamma t)) * En sol y0 r lam R t +
        2 * (exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2) * Eb := by
  have h2R : (0:ℝ) < 2 * R := by linarith
  set a := (L.g t)⁻¹ ^ 2 with ha
  set c := 1 - ((n + 1 : ℕ) : ℝ) * L.gamma t with hc
  set A := exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha]
    have h1 := L.one_le_g ht.le
    have : (L.g t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    exact pow_le_one₀ (by positivity) this
  have hsub : Icc (0:ℝ) (2 * R) ⊆ Ici 0 := Icc_subset_Ici_self
  have hN := MaxPrinciple.slice sol.N_cont ht
  have hcontQ : ContinuousOn (fun y => sol.NHat y t ^ 2 * y ^ n) (Ici 0) :=
    (hN.pow 2).mul (continuous_pow n).continuousOn
  have iF' : IntervalIntegrable (fun y => Fi' sol y0 r lam R t y) volume 0 (2 * R) :=
    ((MaxPrinciple.slice (f := fun y t => Fi' sol y0 r lam R t y) (contOn_Fi' sol y0 r lam R)
      ht).mono hsub).intervalIntegrable_of_Icc h2R.le
  have iD : IntervalIntegrable (fun y => Df sol y0 r lam R t y) volume 0 (2 * R) :=
    ((contOn_Df sol y0 r lam R ht).mono hsub).intervalIntegrable_of_Icc h2R.le
  have iF : IntervalIntegrable (fun y => Fi sol y0 r lam R t y) volume 0 (2 * R) :=
    ((contOn_Fi sol y0 r lam R ht).mono hsub).intervalIntegrable_of_Icc h2R.le
  have iQ : IntervalIntegrable (fun y => sol.NHat y t ^ 2 * y ^ n) volume 0 (2 * R) :=
    (hcontQ.mono hsub).intervalIntegrable_of_Icc h2R.le
  have hQle : (∫ y in (0:ℝ)..2 * R, sol.NHat y t ^ 2 * y ^ n) ≤ Eb := by
    refine le_trans ?_ hEb
    rw [intervalIntegral.integral_of_le h2R.le]
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hy) n)
  have hQ0 : 0 ≤ ∫ y in (0:ℝ)..2 * R, sol.NHat y t ^ 2 * y ^ n :=
    intervalIntegral.integral_nonneg h2R.le
      (fun y hy => mul_nonneg (sq_nonneg _) (pow_nonneg hy.1 n))
  unfold EnD En
  calc (∫ y in (0:ℝ)..2 * R, Fi' sol y0 r lam R t y)
      ≤ ∫ y in (0:ℝ)..2 * R, (2 * a * Df sol y0 r lam R t y +
          2 * (a * lam ^ 2 + c) * Fi sol y0 r lam R t y +
          2 * a * A * (sol.NHat y t ^ 2 * y ^ n)) :=
        intervalIntegral.integral_mono_on_of_le_Ioo h2R.le iF'
          (((iD.const_mul _).add (iF.const_mul _)).add (iQ.const_mul _))
          (fun y hy => pointwise sol y0 r lam R hC hr hlam hR hRY ht hy.1)
    _ = 2 * a * (∫ y in (0:ℝ)..2 * R, Df sol y0 r lam R t y) +
          2 * (a * lam ^ 2 + c) * (∫ y in (0:ℝ)..2 * R, Fi sol y0 r lam R t y) +
          2 * a * A * (∫ y in (0:ℝ)..2 * R, sol.NHat y t ^ 2 * y ^ n) := by
        rw [intervalIntegral.integral_add ((iD.const_mul _).add (iF.const_mul _)) (iQ.const_mul _),
          intervalIntegral.integral_add (iD.const_mul _) (iF.const_mul _)]
        simp only [intervalIntegral.integral_const_mul]
    _ ≤ _ := by
        rw [integral_Df sol y0 r lam R hR ht, mul_zero, zero_add]
        have h1 : a * (∫ y in (0:ℝ)..2 * R, sol.NHat y t ^ 2 * y ^ n) ≤ Eb := by
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * A)
        nlinarith

/-- E(t) → E(0) as t ↓ 0, from the L¹_loc initial trace and boundedness of N̂. -/
lemma En_tendsto (hR : 0 < R) :
    Tendsto (En sol y0 r lam R) (𝓝[>] 0) (𝓝 (En sol y0 r lam R 0)) := by
  have h2R : (0:ℝ) < 2 * R := by linarith
  obtain ⟨hint0, htr⟩ := sol.N_trace (2 * R) h2R
  obtain ⟨Mb, hMb, hNb⟩ := sol.N_bdd
  obtain ⟨Cψ, hCψ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2 * R)).exists_bound_of_continuousOn
    ((continuous_psiW y0 r lam R).mul (continuous_pow n)).continuousOn
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0 ⟨le_rfl, h2R.le⟩)
  have hconv : ∀ t, En sol y0 r lam R t = ∫ y in Icc (0:ℝ) (2 * R), Fi sol y0 r lam R t y := by
    intro t
    rw [En, intervalIntegral.integral_of_le h2R.le, integral_Icc_eq_integral_Ioc]
  -- integrability of F(0, ·) on [0, 2R]
  have hF0 : IntegrableOn (fun y => Fi sol y0 r lam R 0 y) (Icc 0 (2 * R)) := by
    refine Integrable.mono' (hint0.norm.const_mul (Cψ * Mb)) ?_ ?_
    · exact ((continuous_psiW y0 r lam R).aestronglyMeasurable).mul
        ((hint0.aestronglyMeasurable.pow 2).mul (continuous_pow n).aestronglyMeasurable)
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
      have h0 := sol.N_nonneg y hy.1 0 le_rfl
      have h1 := hNb y hy.1 0 le_rfl
      have hc := hCψ y hy
      rw [Real.norm_eq_abs] at hc ⊢
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      have e : Fi sol y0 r lam R 0 y = (psiW y0 r lam R y * y ^ n) * (sol.NHat y 0 * sol.NHat y 0) := by
        unfold Fi; ring
      rw [e, abs_mul, abs_of_nonneg (mul_nonneg h0 h0)]
      have h2 : sol.NHat y 0 * sol.NHat y 0 ≤ Mb * sol.NHat y 0 := mul_le_mul_of_nonneg_right h1 h0
      calc |psiW y0 r lam R y * y ^ n| * (sol.NHat y 0 * sol.NHat y 0)
          ≤ Cψ * (Mb * sol.NHat y 0) := mul_le_mul hc h2 (by positivity) hCψ0
        _ = Cψ * Mb * sol.NHat y 0 := by ring
  have hbound : ∀ t > 0, ‖En sol y0 r lam R t - En sol y0 r lam R 0‖ ≤
      Cψ * (2 * Mb) * ∫ y in Icc (0:ℝ) (2 * R), |sol.NHat y t - sol.NHat y 0| := by
    intro t ht
    have hNt : IntegrableOn (fun y => sol.NHat y t) (Icc 0 (2 * R)) :=
      ((MaxPrinciple.slice sol.N_cont ht).mono Icc_subset_Ici_self).integrableOn_compact
        isCompact_Icc
    have hFt : IntegrableOn (fun y => Fi sol y0 r lam R t y) (Icc 0 (2 * R)) :=
      ((contOn_Fi sol y0 r lam R ht).mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
    rw [hconv, hconv, ← integral_sub hFt hF0, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hNt.sub hint0).abs).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    have a0 := sol.N_nonneg y hy.1 0 le_rfl
    have a1 := hNb y hy.1 0 le_rfl
    have b0 := sol.N_nonneg y hy.1 t ht.le
    have b1 := hNb y hy.1 t ht.le
    have hc := hCψ y hy
    rw [Real.norm_eq_abs] at hc ⊢
    have e : Fi sol y0 r lam R t y - Fi sol y0 r lam R 0 y =
        (psiW y0 r lam R y * y ^ n) * (sol.NHat y t - sol.NHat y 0) *
          (sol.NHat y t + sol.NHat y 0) := by unfold Fi; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (add_nonneg b0 a0)]
    have h3 : sol.NHat y t + sol.NHat y 0 ≤ 2 * Mb := by linarith
    calc |psiW y0 r lam R y * y ^ n| * |sol.NHat y t - sol.NHat y 0| *
          (sol.NHat y t + sol.NHat y 0)
        ≤ Cψ * |sol.NHat y t - sol.NHat y 0| * (2 * Mb) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) h3 (add_nonneg b0 a0)
            (mul_nonneg hCψ0 (abs_nonneg _))
      _ = Cψ * (2 * Mb) * |sol.NHat y t - sol.NHat y 0| := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := htr.const_mul (Cψ * (2 * Mb))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht using hbound t ht

/-- E(0) ≤ ‖N̂₀‖²_{L²_rad}, since ψ ≤ 1 on [0, y₀] and N̂₀ = 0 beyond y₀. -/
lemma En_zero_le (hlam : 0 ≤ lam) (hR : 0 < R) (hsupp : ∀ y > y0, sol.NHat y 0 = 0)
    (hint : IntegrableOn (fun y => sol.NHat y 0 ^ 2 * y ^ n) (Ioi 0)) :
    En sol y0 r lam R 0 ≤ ∫ y in Ioi (0:ℝ), sol.NHat y 0 ^ 2 * y ^ n := by
  have h2R : (0:ℝ) < 2 * R := by linarith
  have hpt : ∀ y > 0, |Fi sol y0 r lam R 0 y| ≤ sol.NHat y 0 ^ 2 * y ^ n := by
    intro y hy
    have hq : 0 ≤ sol.NHat y 0 ^ 2 * y ^ n := mul_nonneg (sq_nonneg _) (pow_nonneg hy.le n)
    unfold Fi
    rw [abs_of_nonneg (mul_nonneg (psiW_nonneg y0 r lam R y) hq)]
    rcases le_or_gt y y0 with hyy | hyy
    · calc psiW y0 r lam R y * (sol.NHat y 0 ^ 2 * y ^ n) ≤ 1 * (sol.NHat y 0 ^ 2 * y ^ n) :=
            mul_le_mul_of_nonneg_right (psiW_le_one hlam hyy) hq
        _ = _ := one_mul _
    · rw [hsupp y hyy]; simp
  have hFi : IntegrableOn (fun y => Fi sol y0 r lam R 0 y) (Ioi 0) := by
    refine Integrable.mono' hint ?_ ?_
    · exact ((continuous_psiW y0 r lam R).aestronglyMeasurable).mul hint.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_eq_abs]; exact hpt y hy
  rw [En, intervalIntegral.integral_of_le h2R.le]
  calc (∫ y in Ioc (0:ℝ) (2 * R), Fi sol y0 r lam R 0 y)
      ≤ ∫ y in Ioc (0:ℝ) (2 * R), sol.NHat y 0 ^ 2 * y ^ n := by
        refine setIntegral_mono_on (hFi.mono_set Ioc_subset_Ioi_self)
          (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc (fun y hy => ?_)
        exact (le_abs_self _).trans (hpt y hy.1)
    _ ≤ _ := by
        refine setIntegral_mono_set hint ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
        exact mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hy) n)

/-- e^{2λr} ∫_{y₀+r}^{R} N̂² yⁿ ≤ E(t). -/
lemma En_ge (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hR : 0 < R) (hy0 : 0 ≤ y0) (hRr : y0 + r ≤ R)
    {t : ℝ} (ht : 0 < t) :
    exp (2 * lam * r) * ∫ y in (y0 + r)..R, sol.NHat y t ^ 2 * y ^ n ≤ En sol y0 r lam R t := by
  have h2R : (0:ℝ) < 2 * R := by linarith
  have hN := MaxPrinciple.slice sol.N_cont ht
  have hcontQ : ContinuousOn (fun y => sol.NHat y t ^ 2 * y ^ n) (Ici 0) :=
    (hN.pow 2).mul (continuous_pow n).continuousOn
  have hsub : Icc (y0 + r) R ⊆ Ici 0 := fun y hy => le_trans (by linarith) hy.1
  rw [← intervalIntegral.integral_const_mul]
  calc (∫ y in (y0 + r)..R, exp (2 * lam * r) * (sol.NHat y t ^ 2 * y ^ n))
      ≤ ∫ y in (y0 + r)..R, Fi sol y0 r lam R t y := by
        refine intervalIntegral.integral_mono_on hRr
          (((hcontQ.mono hsub).intervalIntegrable_of_Icc hRr).const_mul _)
          (((contOn_Fi sol y0 r lam R ht).mono hsub).intervalIntegrable_of_Icc hRr)
          (fun y hy => ?_)
        unfold Fi
        exact mul_le_mul_of_nonneg_right (psiW_ge hr hlam hR hy.1 hy.2)
          (mul_nonneg (sq_nonneg _) (pow_nonneg (le_trans (by linarith) hy.1) n))
    _ ≤ En sol y0 r lam R t := by
        unfold En
        refine intervalIntegral.integral_mono_interval (by linarith) hRr (by linarith) ?_
          (((contOn_Fi sol y0 r lam R ht).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
            h2R.le)
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_)
        exact mul_nonneg (psiW_nonneg _ _ _ _ _)
          (mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hy.1) n))

end Energy

/-! ### Grönwall with a time-dependent rate -/

/-- If E' ≤ Φ' E + δ on (0, t₁], e^{-Φ} ≤ B on (0, t₁], E(0⁺) = E₀, Φ(0⁺) = 0, then
e^{-Φ(t₁)} E(t₁) ≤ E₀ + δ B t₁. -/
lemma gronwall_time {E E' Φ Φ' : ℝ → ℝ} {t1 δ Bx E0 : ℝ} (ht1 : 0 < t1) (hδ : 0 ≤ δ)
    (hE : ∀ τ > 0, HasDerivAt E (E' τ) τ) (hΦ : ∀ τ > 0, HasDerivAt Φ (Φ' τ) τ)
    (hle : ∀ τ ∈ Ioc 0 t1, E' τ ≤ Φ' τ * E τ + δ)
    (hBx : ∀ τ ∈ Ioc 0 t1, exp (-Φ τ) ≤ Bx)
    (hE0 : Tendsto E (𝓝[>] 0) (𝓝 E0)) (hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 0)) :
    exp (-Φ t1) * E t1 ≤ E0 + δ * Bx * t1 := by
  set f : ℝ → ℝ := fun τ => exp (-Φ τ) * E τ - δ * Bx * τ with hf
  have hfd : ∀ τ > 0, HasDerivAt f
      (exp (-Φ τ) * (-Φ' τ) * E τ + exp (-Φ τ) * E' τ - δ * Bx) τ := by
    intro τ hτ
    have h1 := ((hΦ τ hτ).neg.exp.mul (hE τ hτ)).sub ((hasDerivAt_id τ).const_mul (δ * Bx))
    refine h1.congr_deriv ?_
    simp
  have hanti : AntitoneOn f (Ioc 0 t1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 t1)
    · exact fun τ hτ => (hfd τ hτ.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun τ hτ => (hfd τ hτ.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro τ hτ
      rw [(hfd τ hτ.1).deriv]
      have h1 := hle τ (Ioo_subset_Ioc_self hτ)
      have h2 := hBx τ (Ioo_subset_Ioc_self hτ)
      have h3 := exp_pos (-Φ τ)
      have h4 : exp (-Φ τ) * E' τ ≤ exp (-Φ τ) * (Φ' τ * E τ + δ) :=
        mul_le_mul_of_nonneg_left h1 h3.le
      have h5 : exp (-Φ τ) * δ ≤ Bx * δ := mul_le_mul_of_nonneg_right h2 hδ
      nlinarith
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (exp (-0) * E0 - δ * Bx * 0)) := by
    refine Tendsto.sub (Tendsto.mul ?_ hE0) ?_
    · exact (continuous_exp.tendsto _).comp hΦ0.neg
    · exact ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have hft : f t1 ≤ exp (-0) * E0 - δ * Bx * 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht1] with τ hτ
    exact hanti ⟨hτ.1, hτ.2.le⟩ ⟨ht1, le_rfl⟩ hτ.2.le
  simp only [neg_zero, exp_zero, one_mul, mul_zero, sub_zero, hf] at hft
  linarith


/-- The weighted L² ceiling in dimension d = n + 1 (exponent written as yⁿ). -/
theorem ceiling_n (L : GrowthLaw) (n : ℕ) (κ : ℝ) (model : MatrixModel)
    (sol : ColsonSol L (n + 1) κ model)
    {y0 N0L2sq : ℝ} (hy0 : 0 < y0)
    (hsupp : ∀ y > y0, sol.NHat y 0 = 0)
    (hL2 : ∀ t ≥ 0, IntegrableOn (fun y => (sol.NHat y t) ^ 2 * y ^ n) (Ioi 0))
    (hE : ∀ T ≥ 0, ∃ E : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ y in Ioi (0 : ℝ), (sol.NHat y t) ^ 2 * y ^ n) ≤ E)
    (hL2init : (∫ y in Ioi (0 : ℝ), (sol.NHat y 0) ^ 2 * y ^ n) = N0L2sq) :
    ∀ r > 0, ∀ t > 0,
      (∫ y in Ioi (y0 + r), (sol.NHat y t) ^ 2 * y ^ n) ≤
        N0L2sq * Real.exp (2 * L.Gd (n + 1) t - r ^ 2 / (2 * L.s t)) := by
  intro r hr t1 ht1
  obtain ⟨Eb0, hEb0⟩ := hE t1 ht1.le
  set Eb := max Eb0 0 with hEbdef
  have hEb : 0 ≤ Eb := le_max_right _ _
  obtain ⟨C, hC0, hC⟩ := exists_st'_bound
  have hs1 : 0 < L.s t1 := BernoulliComp.s_pos L ht1
  set lam := r / (2 * L.s t1) with hlamdef
  have hlam : 0 < lam := by positivity
  set Φ : ℝ → ℝ := fun τ => 2 * L.Gd (n + 1) τ + 2 * lam ^ 2 * L.s τ with hΦdef
  set Φ' : ℝ → ℝ := fun τ => 2 * ((L.g τ)⁻¹ ^ 2 * lam ^ 2 + (1 - ((n + 1 : ℕ) : ℝ) * L.gamma τ))
    with hΦ'def
  have hΦd : ∀ τ > 0, HasDerivAt Φ (Φ' τ) τ := by
    intro τ hτ
    have h := ((L.hasDerivAt_Gd (n + 1) hτ.le).const_mul 2).add
      ((L.hasDerivAt_s hτ).const_mul (2 * lam ^ 2))
    refine h.congr_deriv ?_
    simp only [hΦ'def]; ring
  have hΦcont : ContinuousOn Φ (Ici 0) :=
    (continuousOn_const.mul (BernoulliComp.Gd_contOn L (n + 1))).add
      (continuousOn_const.mul (BernoulliComp.s_contOn L))
  have hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    have h := (hΦcont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hz : Φ 0 = 0 := by simp [hΦdef, L.Gd_zero, L.s_zero]
    rwa [hz] at h
  obtain ⟨Bx, hBx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t1)).exists_bound_of_continuousOn
    ((continuous_exp.comp_continuousOn hΦcont.neg).mono Icc_subset_Ici_self)
  have hBx' : ∀ τ ∈ Ioc 0 t1, exp (-Φ τ) ≤ Bx := by
    intro τ hτ
    have h := hBx τ (Ioc_subset_Icc_self hτ)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hBx0 : 0 ≤ Bx := (norm_nonneg _).trans (hBx t1 ⟨ht1.le, le_rfl⟩)
  -- the bound for each large R
  have key : ∀ R, y0 + r + 1 ≤ R →
      exp (2 * lam * r) * ∫ y in (y0 + r)..R, sol.NHat y t1 ^ 2 * y ^ n ≤
        exp (Φ t1) * (N0L2sq + 2 * (exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2) * Eb * Bx * t1) := by
    intro R hRY
    have hR : 0 < R := by linarith
    have hA0 : 0 ≤ 2 * (exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2) * Eb := by positivity
    have hg := gronwall_time (E := En sol y0 r lam R) (E' := EnD sol y0 r lam R) (Φ := Φ)
      (Φ' := Φ') (Bx := Bx) ht1 hA0 (fun τ hτ => hasDerivAt_En sol y0 r lam R hR hτ) hΦd
      (fun τ hτ => by
        have h := EnD_le sol y0 r lam R hC hr.le hlam.le hR hRY hτ.1 (hL2 τ hτ.1.le)
          ((hEb0 τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left Eb0 0))
        simp only [hΦ'def]
        linarith)
      hBx' (En_tendsto sol y0 r lam R hR) hΦ0
    have h0 := En_zero_le sol y0 r lam R hlam.le hR hsupp (hL2 0 le_rfl)
    rw [hL2init] at h0
    have hge := En_ge sol y0 r lam R hr.le hlam.le hR hy0.le (by linarith) ht1
    have h1 : exp (-Φ t1) * En sol y0 r lam R t1 ≤
        N0L2sq + 2 * (exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2) * Eb * Bx * t1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (Φ t1)).le
    have h3 : exp (Φ t1) * (exp (-Φ t1) * En sol y0 r lam R t1) = En sol y0 r lam R t1 := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    linarith
  -- R → ∞
  have hintI : IntegrableOn (fun y => sol.NHat y t1 ^ 2 * y ^ n) (Ioi (y0 + r)) :=
    (hL2 t1 ht1.le).mono_set (Ioi_subset_Ioi (by linarith))
  have hlimL : Tendsto (fun R => exp (2 * lam * r) * ∫ y in (y0 + r)..R, sol.NHat y t1 ^ 2 * y ^ n)
      atTop (𝓝 (exp (2 * lam * r) * ∫ y in Ioi (y0 + r), sol.NHat y t1 ^ 2 * y ^ n)) :=
    (intervalIntegral_tendsto_integral_Ioi (y0 + r) hintI tendsto_id).const_mul _
  have hlimR : Tendsto (fun R : ℝ =>
      exp (Φ t1) * (N0L2sq + 2 * (exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2) * Eb * Bx * t1))
      atTop (𝓝 (exp (Φ t1) * (N0L2sq + 2 * 0 * Eb * Bx * t1))) := by
    have h : Tendsto (fun R : ℝ => exp (2 * lam * (r + 1)) * C ^ 2 / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    exact (((((h.const_mul 2).mul_const Eb).mul_const Bx).mul_const t1).const_add N0L2sq).const_mul _
  have hfin := le_of_tendsto_of_tendsto hlimL hlimR
    (eventually_atTop.mpr ⟨y0 + r + 1, fun R hR => key R hR⟩)
  simp only [mul_zero, zero_mul, add_zero] at hfin
  -- conclude
  set I := ∫ y in Ioi (y0 + r), sol.NHat y t1 ^ 2 * y ^ n
  have hexp : exp (Φ t1) * N0L2sq * exp (-(2 * lam * r)) =
      N0L2sq * exp (2 * L.Gd (n + 1) t1 - r ^ 2 / (2 * L.s t1)) := by
    rw [mul_comm (exp (Φ t1)) N0L2sq, mul_assoc, ← exp_add]
    congr 2
    simp only [hΦdef, hlamdef]
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_left hfin (exp_pos (-(2 * lam * r))).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h4
  calc I ≤ exp (-(2 * lam * r)) * (exp (Φ t1) * N0L2sq) := h4
    _ = N0L2sq * exp (2 * L.Gd (n + 1) t1 - r ^ 2 / (2 * L.s t1)) := by rw [← hexp]; ring

end ColsonL2

/-- **rev3 Theorem (colson-L2-d)** (statement copied verbatim from `Deep.lean`,
`colson_weighted_L2_ceiling`), proved by the truncated weighted energy method. -/
theorem colson_weighted_L2_ceiling_proof (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (κ : ℝ) (hκ : 0 ≤ κ)
    (model : MatrixModel) (sol : ColsonSol L d κ model)
    {y0 N0L2sq : ℝ} (hy0 : 0 < y0) (hN0 : 0 ≤ N0L2sq)
    (hsupp : ∀ y > y0, sol.NHat y 0 = 0)
    (hL2 : ∀ t ≥ 0, IntegrableOn (fun y => (sol.NHat y t) ^ 2 * y ^ (d - 1)) (Ioi 0))
    (hE : ∀ T ≥ 0, ∃ E : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ y in Ioi (0 : ℝ), (sol.NHat y t) ^ 2 * y ^ (d - 1)) ≤ E)
    (hL2init : (∫ y in Ioi (0 : ℝ), (sol.NHat y 0) ^ 2 * y ^ (d - 1)) = N0L2sq) :
    ∀ r > 0, ∀ t > 0,
      (∫ y in Ioi (y0 + r), (sol.NHat y t) ^ 2 * y ^ (d - 1)) ≤
        N0L2sq * Real.exp (2 * L.Gd d t - r ^ 2 / (2 * L.s t)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hL2 hE hL2init ⊢
  exact ColsonL2.ceiling_n L n κ model sol hy0 hsupp hL2 hE hL2init

end GrowingHost

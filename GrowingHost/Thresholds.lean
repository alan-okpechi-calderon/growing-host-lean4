/-
  GrowingHost/Thresholds.lean

  Exact algebraic threshold results (the spectral claim itself is not formalized, only the
  arithmetic of its closed-form eigenvalue list), proved completely sorry-free:
  - d-dimensional washout threshold γ_crit(d) = 1/d (rev3 Theorem (washout-dichotomy))
  - Arithmetic of the closed-form eigenvalue list {1 - (n+1)γ} and the count ⌈1/γ⌉ - 1 of its
    positive entries (rev3 Proposition (spectral)(b); the spectral claim itself is not formalized)
  - Static Colson linear-determinacy threshold m̄#(κ) = 52/(25κ + 52) and speed ceiling c#(κ)
  - Case M2 strict-inequality entry condition and exact crossing times for exponential,
    linear, logistic, and Gompertz growth (rev3 Theorem (case-m2))
  - Neonatal Year-1 whole-brain 1D vs 3D qualitative split (rev3 Case M2 crossing-time table)
  - Gaussian bottleneck dip condition and exact minimum time t_min (rev3 Theorem (hairtrigger)(b))
  - Strong Allee washout threshold (1 - θ)² / 4 and lower unstable root u_-(γ) (rev3 Proposition (allee))
-/
import GrowingHost.Clocks

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-! ### 1. d-dimensional washout threshold γ_crit = 1/d -/

/-- Critical washout strain rate γ_crit(d) = 1/d in d dimensions. -/
def gammaCrit (d : ℕ) : ℝ := 1 / (d : ℝ)

lemma washout_supercritical_iff {d : ℕ} (hd : 0 < d) (γ : ℝ) :
    1 < (d : ℝ) * γ ↔ gammaCrit d < γ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold gammaCrit
  rw [div_lt_iff₀ hd', mul_comm]

lemma washout_critical_iff {d : ℕ} (hd : 0 < d) (γ : ℝ) :
    (d : ℝ) * γ = 1 ↔ γ = gammaCrit d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold gammaCrit
  rw [eq_div_iff hd'.ne', mul_comm]

lemma washout_subcritical_iff {d : ℕ} (hd : 0 < d) (γ : ℝ) :
    (d : ℝ) * γ < 1 ↔ γ < gammaCrit d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold gammaCrit
  rw [lt_div_iff₀ hd', mul_comm]

/-- 3D washout occurs at one-third the 1D growth rate (rev3 Theorem (washout-dichotomy)). -/
lemma gammaCrit_three_eq_third_one : gammaCrit 3 = gammaCrit 1 / 3 := by
  norm_num [gammaCrit]

/-! ### 2. Arithmetic of the closed-form eigenvalue list {1 - (n+1)γ} (rev3 Proposition (spectral)(b))

The spectral claim itself (self-adjointness of the co-moving shear operator in L²(ℝ, μ) and that its
spectrum is exactly this list) is NOT formalized: `hermiteEig` is the closed-form formula, and the
lemmas below are facts about that formula and the ceiling function (audit finding GH-L10). -/

/-- Closed-form n-th eigenvalue λ_n(γ) = 1 - (n + 1) γ that rev3 Proposition (spectral)(b) asserts for
    the co-moving shear operator A_{γ,c,m̄} (the operator itself is not formalized). -/
def hermiteEig (γ : ℝ) (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1) * γ

lemma hermiteEig_pos_iff {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    0 < hermiteEig γ n ↔ (n : ℝ) + 1 < 1 / γ := by
  unfold hermiteEig
  rw [sub_pos, lt_div_iff₀ hγ]

lemma hermiteEig_zero_iff {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    hermiteEig γ n = 0 ↔ (n : ℝ) + 1 = 1 / γ := by
  unfold hermiteEig
  rw [sub_eq_zero, eq_div_iff hγ.ne', eq_comm]

lemma hermiteEig_at_one (n : ℕ) : hermiteEig 1 n = -(n : ℝ) := by
  unfold hermiteEig; ring

lemma hermiteEig_neg_of_gt_one {γ : ℝ} (hγ : 1 < γ) (n : ℕ) :
    hermiteEig γ n ≤ 1 - γ ∧ hermiteEig γ n < 0 := by
  unfold hermiteEig
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor <;> nlinarith

/-- **Arithmetic for rev3 Proposition (spectral)(b)** (the spectral claim itself is not formalized):
    for γ > 0, the indices n with 1 - (n+1)γ > 0 (the strictly unstable Hermite modes) are precisely
    n ∈ {0, 1, ..., ⌈1/γ⌉₊ - 2}, so there are exactly ⌈1/γ⌉₊ - 1 strictly unstable modes. -/
theorem hermite_unstable_modes {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    0 < hermiteEig γ n ↔ n ∈ Finset.range (Nat.ceil (1 / γ) - 1) := by
  rw [hermiteEig_pos_iff hγ, Finset.mem_range]
  have h1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1]
  constructor
  · intro hlt
    have hlt' : n + 1 < Nat.ceil (1 / γ) := by
      by_contra hge
      push Not at hge
      have hle : 1 / γ ≤ (Nat.ceil (1 / γ) : ℝ) := Nat.le_ceil (1 / γ)
      have hle2 : (Nat.ceil (1 / γ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hge
      linarith
    omega
  · intro hlt
    have hceil_pos : 1 ≤ Nat.ceil (1 / γ) := by
      have : (0 : ℝ) < 1 / γ := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
    have hlt' : n + 1 < Nat.ceil (1 / γ) := by omega
    exact (Nat.lt_ceil).mp hlt'

/-- Exact set and cardinality of strictly unstable Hermite modes:
    {n : ℕ | λ_n(γ) > 0} = {0, ..., ⌈1/γ⌉₊ - 2} has cardinality ⌈1/γ⌉₊ - 1. -/
theorem hermite_unstable_set {γ : ℝ} (hγ : 0 < γ) :
    {n : ℕ | 0 < hermiteEig γ n} = (Finset.range (Nat.ceil (1 / γ) - 1) : Set ℕ) := by
  ext n
  exact hermite_unstable_modes hγ n

theorem hermite_unstable_count {γ : ℝ} (hγ : 0 < γ) :
    Set.ncard {n : ℕ | 0 < hermiteEig γ n} = Nat.ceil (1 / γ) - 1 := by
  rw [hermite_unstable_set hγ, Set.ncard_coe_finset, Finset.card_range]

/-! ### 3. Static Colson thresholds m̄#(κ) and c#(κ) -/

/-- Static Colson proved linear-determinacy threshold m̄#(κ) = 52 / (25 κ + 52). -/
def mSharp (κ : ℝ) : ℝ := 52 / (25 * κ + 52)

/-- Static Colson pulled/pushed speed ceiling c#(κ) = 2 √(1 - m̄#(κ)). -/
def cSharp (κ : ℝ) : ℝ := 2 * Real.sqrt (1 - mSharp κ)

lemma mSharp_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < mSharp κ := by
  unfold mSharp; positivity

lemma mSharp_le_one {κ : ℝ} (hκ : 0 ≤ κ) : mSharp κ ≤ 1 := by
  unfold mSharp
  rw [div_le_one (by positivity)]
  linarith

lemma mSharp_lt_one {κ : ℝ} (hκ : 0 < κ) : mSharp κ < 1 := by
  unfold mSharp
  rw [div_lt_one (by positivity)]
  linarith

lemma mSharp_at_one : mSharp 1 = 52 / 77 := by
  norm_num [mSharp]

lemma one_sub_mSharp {κ : ℝ} (hκ : 0 ≤ κ) :
    1 - mSharp κ = 25 * κ / (25 * κ + 52) := by
  unfold mSharp
  have hd : 25 * κ + 52 ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- Exact closed form c#(κ) = 2 √(25 κ / (25 κ + 52)) (rev3, definition of c#). -/
lemma cSharp_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    cSharp κ = 2 * Real.sqrt (25 * κ / (25 * κ + 52)) := by
  rw [cSharp, one_sub_mSharp hκ]

lemma cSharp_pos {κ : ℝ} (hκ : 0 < κ) : 0 < cSharp κ := by
  rw [cSharp_eq hκ.le]
  positivity

lemma cSharp_lt_two {κ : ℝ} (hκ : 0 ≤ κ) : cSharp κ < 2 := by
  rw [cSharp]
  have h1 : 1 - mSharp κ < 1 := by linarith [mSharp_pos hκ]
  have h2 : Real.sqrt (1 - mSharp κ) < 1 := by
    have hlt := Real.sqrt_lt_sqrt (by linarith [mSharp_le_one hκ]) h1
    simpa using hlt
  linarith

/-! ### 4. Case M2 crossing ratio, strict-inequality condition, and closed-form crossing times -/

/-- Crossing ratio ℛ(κ, m̄) = m̄ / m̄#(κ) = m̄ (25 κ + 52) / 52. -/
def crossingRatio (κ mb : ℝ) : ℝ := mb / mSharp κ

lemma crossingRatio_eq {κ : ℝ} (hκ : 0 ≤ κ) (mb : ℝ) :
    crossingRatio κ mb = mb * (25 * κ + 52) / 52 := by
  unfold crossingRatio mSharp
  have hd : 25 * κ + 52 ≠ 0 := by positivity
  field_simp [hd]

/-- **rev3 Theorem (case-m2)(c) strict-inequality equivalence**:
    g∞^d > m̄ / m̄#(κ) ↔ m̄ / g∞^d < m̄#(κ). -/
lemma caseM2_strict_entry_iff {κ mb gInf : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hg : 0 < gInf) :
    crossingRatio κ mb < gInf ^ d ↔ mb / gInf ^ d < mSharp κ := by
  have hgd : 0 < gInf ^ d := pow_pos hg d
  have hm : 0 < mSharp κ := mSharp_pos hκ
  unfold crossingRatio
  rw [div_lt_iff₀ hm, div_lt_iff₀ hgd, mul_comm (gInf ^ d) (mSharp κ)]

/-- Case M2 crossing time for exponential growth g(t) = e^{γ t}: t#_exp = ln(ℛ) / (d γ). -/
def tSharpExp (κ mb γ : ℝ) (d : ℕ) : ℝ := Real.log (crossingRatio κ mb) / ((d : ℝ) * γ)

/-- Case M2 crossing time for linear growth g(t) = 1 + α t: t#_lin = (ℛ^{1/d} - 1) / α. -/
def tSharpLin (κ mb α : ℝ) (d : ℕ) : ℝ := ((crossingRatio κ mb) ^ ((1 : ℝ) / (d : ℝ)) - 1) / α

/-- Case M2 crossing time for logistic growth: t#_log = (1/r) ln((g∞ - 1) ℛ^{1/d} / (g∞ - ℛ^{1/d})). -/
def tSharpLog (κ mb gInf r : ℝ) (d : ℕ) : ℝ :=
  Real.log ((gInf - 1) * (crossingRatio κ mb) ^ ((1 : ℝ) / (d : ℝ)) /
    (gInf - (crossingRatio κ mb) ^ ((1 : ℝ) / (d : ℝ)))) / r

/-- Case M2 crossing time for Gompertz growth: t#_Gomp = -(1/r) ln(1 - ln(ℛ)/(d ln g∞)). -/
def tSharpGomp (κ mb gInf r : ℝ) (d : ℕ) : ℝ :=
  -Real.log (1 - Real.log (crossingRatio κ mb) / ((d : ℝ) * Real.log gInf)) / r

/-- Verification of exponential crossing time: g(t#_exp)^d = m̄ / m̄#(κ). -/
theorem tSharpExp_spec {κ mb γ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hmb : 0 < mb) (hγ : 0 < γ) (hd : 0 < d) :
    ((expGrowth γ hγ.le).g (tSharpExp κ mb γ d)) ^ d = crossingRatio κ mb := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR : 0 < crossingRatio κ mb := div_pos hmb (mSharp_pos hκ)
  simp only [expGrowth, tSharpExp, ← Real.exp_nat_mul]
  have harg : (d : ℝ) * (γ * (Real.log (crossingRatio κ mb) / ((d : ℝ) * γ))) =
      Real.log (crossingRatio κ mb) := by
    field_simp [hd'.ne', hγ.ne']
  rw [harg, Real.exp_log hR]

/-- For exponential growth, 3D crosses into the pulled regime 3× faster than 1D. -/
lemma tSharpExp_three_eq_third_one (κ mb γ : ℝ) :
    tSharpExp κ mb γ 3 = tSharpExp κ mb γ 1 / 3 := by
  unfold tSharpExp
  push_cast
  ring

/-- Verification of linear crossing time: g(t#_lin)^d = m̄ / m̄#(κ). -/
theorem tSharpLin_spec {κ mb α : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hmb : 0 < mb) (hα : 0 < α) (hd : 0 < d) :
    ((linGrowth α hα.le).g (tSharpLin κ mb α d)) ^ d = crossingRatio κ mb := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR : 0 < crossingRatio κ mb := div_pos hmb (mSharp_pos hκ)
  simp only [linGrowth, tSharpLin]
  have h1 : 1 + α * (((crossingRatio κ mb) ^ ((1 : ℝ) / (d : ℝ)) - 1) / α) =
      (crossingRatio κ mb) ^ ((1 : ℝ) / (d : ℝ)) := by
    field_simp [hα.ne']
    ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  have hexp : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd'.ne'
  rw [hexp, Real.rpow_one]

/-- Verification of logistic crossing time: g(t#_log)^d = m̄ / m̄#(κ) when 1 < ℛ < g∞^d. -/
theorem tSharpLog_spec {κ mb gInf r : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hmb : 0 < mb) (hg : 1 < gInf) (hr : 0 < r) (hd : 0 < d)
    (hR_lt : crossingRatio κ mb < gInf ^ d) :
    ((logisticGrowth gInf r hg.le hr.le).g (tSharpLog κ mb gInf r d)) ^ d = crossingRatio κ mb := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR : 0 < crossingRatio κ mb := div_pos hmb (mSharp_pos hκ)
  set q := (crossingRatio κ mb) ^ ((1 : ℝ) / (d : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hR _
  have hq_pow : q ^ d = crossingRatio κ mb := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, one_div_mul_cancel hd'.ne', Real.rpow_one]
  have hq_lt : q < gInf := by
    by_contra hge
    push Not at hge
    have hpow : gInf ^ d ≤ q ^ d := pow_le_pow_left₀ (by linarith) hge d
    linarith
  have harg_pos : 0 < (gInf - 1) * q / (gInf - q) :=
    div_pos (mul_pos (by linarith) hq_pos) (by linarith)
  simp only [logisticGrowth, tSharpLog]
  have hmul : -r * (Real.log ((gInf - 1) * q / (gInf - q)) / r) =
      -Real.log ((gInf - 1) * q / (gInf - q)) := by
    field_simp [hr.ne']
  rw [hmul, Real.exp_neg, Real.exp_log harg_pos]
  have hbase : gInf / (1 + (gInf - 1) * ((gInf - 1) * q / (gInf - q))⁻¹) = q := by
    have hg1 : gInf - 1 ≠ 0 := by linarith
    have hgq : gInf - q ≠ 0 := by linarith
    have hq0 : q ≠ 0 := hq_pos.ne'
    have hg0 : gInf ≠ 0 := by linarith
    field_simp [hg1, hgq, hq0, hg0]
    ring
  rw [hbase, hq_pow]

/-- **Neonatal Year-1 whole-brain qualitative split** (rev3, Case M2 crossing-time table):
    For V∞/V₀ = 2.01 (g∞³ = 201/100), m̄ = 0.99, κ = 1:
    1D (d = 1) NEVER crosses into the static linear-determinacy parameter range (g∞ < ℛ),
    whereas physical 3D (d = 3) DOES cross (g∞³ > ℛ).  This is a statement about the parameter
    range m̄/g^d ≤ m̄#(κ); it does not assert convergence of the nonlinear PDE to a pulled wave. -/
theorem neonatal_whole_brain_1D_vs_3D {gInf : ℝ} (hg3 : gInf ^ 3 = 201 / 100) :
    gInf < crossingRatio 1 (99 / 100) ∧ crossingRatio 1 (99 / 100) < gInf ^ 3 := by
  have hR : crossingRatio 1 (99 / 100) = 7623 / 5200 := by
    rw [crossingRatio_eq (by norm_num)]; norm_num
  rw [hR, hg3]
  constructor
  · by_contra hge
    push Not at hge
    have hcube : (7623 / 5200 : ℝ) ^ 3 ≤ gInf ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    rw [hg3] at hcube
    norm_num at hcube
  · norm_num

/-! ### 5. Gaussian transient bottleneck arithmetic (rev3 Theorem (hairtrigger)(b)) -/

/-- Exact dip condition σ₀² < d / (1 - d γ) ↔ (1 - d γ)(1 + γ σ₀²) < 1. -/
lemma gaussian_dip_cond_iff {d : ℕ} {γ σ₀ : ℝ}
    (hγ : 0 < γ) (hsub : (d : ℝ) * γ < 1) :
    σ₀ ^ 2 < (d : ℝ) / (1 - (d : ℝ) * γ) ↔ (1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2) < 1 := by
  have h1 : 0 < 1 - (d : ℝ) * γ := by linarith
  rw [lt_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- Exact global minimum time t_min = -ln((1 - d γ)(1 + γ σ₀²)) / (2 γ) for A_lin(t). -/
def gaussianTMin (d : ℕ) (γ σ₀ : ℝ) : ℝ :=
  -Real.log ((1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2)) / (2 * γ)

lemma gaussianTMin_pos {d : ℕ} {γ σ₀ : ℝ}
    (hγ : 0 < γ) (hsub : (d : ℝ) * γ < 1)
    (hdip : σ₀ ^ 2 < (d : ℝ) / (1 - (d : ℝ) * γ)) :
    0 < gaussianTMin d γ σ₀ := by
  unfold gaussianTMin
  have hlt1 : (1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2) < 1 :=
    (gaussian_dip_cond_iff hγ hsub).mp hdip
  have hpos : 0 < (1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2) := by
    have : 0 < 1 - (d : ℝ) * γ := by linarith
    have : 0 < 1 + γ * σ₀ ^ 2 := by nlinarith [sq_nonneg σ₀]
    positivity
  have hlog : Real.log ((1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2)) < 0 :=
    Real.log_neg hpos hlt1
  exact div_pos (neg_pos.mpr hlog) (by positivity)

/-- At t = t_min, the variance satisfies σ₀² + 2 s(t_min) = d (1 + γ σ₀²), where
    d/dt ln A_lin(t) = (1 - d γ) - d e^{-2γt} / (σ₀² + 2 s(t)) vanishes identically. -/
theorem gaussianTMin_variance_eq {d : ℕ} {γ σ₀ : ℝ}
    (hγ : 0 < γ) (hsub : (d : ℝ) * γ < 1) :
    σ₀ ^ 2 + 2 * (expGrowth γ hγ.le).s (gaussianTMin d γ σ₀) =
      (d : ℝ) * (1 + γ * σ₀ ^ 2) := by
  rw [expGrowth_s hγ]
  unfold gaussianTMin
  have hpos : 0 < (1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2) := by
    have : 0 < 1 - (d : ℝ) * γ := by linarith
    have : 0 < 1 + γ * σ₀ ^ 2 := by nlinarith [sq_nonneg σ₀]
    positivity
  have harg : -2 * γ * (-Real.log ((1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2)) / (2 * γ)) =
      Real.log ((1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2)) := by
    field_simp [hγ.ne']
  rw [harg, Real.exp_log hpos]
  field_simp [hγ.ne']
  ring

/-! ### 6. Strong Allee washout threshold and lower unstable root (rev3 Proposition (allee)) -/

/-- Strong Allee washout threshold: washout for d γ > (1 - θ)² / 4, where f(u) = u((u - θ)(1 - u) - d γ). -/
def alleeThreshold (θ : ℝ) : ℝ := (1 - θ) ^ 2 / 4

/-- Lower unstable root u_-(γ) = (1 + θ - √((1 - θ)² - 4 d γ)) / 2. -/
def alleeLowerRoot (θ : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  (1 + θ - Real.sqrt ((1 - θ) ^ 2 - 4 * (d : ℝ) * γ)) / 2

lemma allee_reaction_nonpos_above_threshold (θ : ℝ) (d : ℕ) (γ u : ℝ) :
    (u - θ) * (1 - u) - (d : ℝ) * γ ≤ alleeThreshold θ - (d : ℝ) * γ := by
  unfold alleeThreshold at *
  have hsq : 0 ≤ (u - (1 + θ) / 2) ^ 2 := sq_nonneg _
  nlinarith

lemma alleeLowerRoot_is_root {θ : ℝ} {d : ℕ} {γ : ℝ}
    (hsub : (d : ℝ) * γ ≤ alleeThreshold θ) :
    (alleeLowerRoot θ d γ - θ) * (1 - alleeLowerRoot θ d γ) - (d : ℝ) * γ = 0 := by
  unfold alleeLowerRoot alleeThreshold at *
  have hdisc : 0 ≤ (1 - θ) ^ 2 - 4 * (d : ℝ) * γ := by linarith
  have hsq : (Real.sqrt ((1 - θ) ^ 2 - 4 * (d : ℝ) * γ)) ^ 2 = (1 - θ) ^ 2 - 4 * (d : ℝ) * γ :=
    Real.sq_sqrt hdisc
  nlinarith

lemma alleeLowerRoot_mem {θ : ℝ} {d : ℕ} {γ : ℝ}
    (hθ : θ < 1) (hdγ_pos : 0 < (d : ℝ) * γ) (hsub : (d : ℝ) * γ < alleeThreshold θ) :
    θ < alleeLowerRoot θ d γ ∧ alleeLowerRoot θ d γ < (1 + θ) / 2 := by
  unfold alleeLowerRoot alleeThreshold at *
  have hdisc : 0 < (1 - θ) ^ 2 - 4 * (d : ℝ) * γ := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((1 - θ) ^ 2 - 4 * (d : ℝ) * γ) := Real.sqrt_pos.mpr hdisc
  have hsqrt_lt : Real.sqrt ((1 - θ) ^ 2 - 4 * (d : ℝ) * γ) < 1 - θ := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  constructor <;> linarith


/-- Verification of Gompertz crossing time: g(t#_Gomp)^d = m̄ / m̄#(κ) when 1 < ℛ < g∞^d. -/
theorem tSharpGomp_spec {κ mb gInf r : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hmb : 0 < mb) (hg : 1 < gInf) (hr : 0 < r) (hd : 0 < d)
    (hR_lt : crossingRatio κ mb < gInf ^ d) :
    ((gompertzGrowth gInf r hg.le hr.le).g (tSharpGomp κ mb gInf r d)) ^ d = crossingRatio κ mb := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR : 0 < crossingRatio κ mb := div_pos hmb (mSharp_pos hκ)
  have hlogg : 0 < Real.log gInf := Real.log_pos hg
  have hlogR_lt : Real.log (crossingRatio κ mb) < (d : ℝ) * Real.log gInf := by
    have h1 : Real.log (crossingRatio κ mb) < Real.log (gInf ^ d) :=
      Real.log_lt_log hR hR_lt
    rwa [Real.log_pow] at h1
  have harg_pos : 0 < 1 - Real.log (crossingRatio κ mb) / ((d : ℝ) * Real.log gInf) := by
    rw [sub_pos, div_lt_one (mul_pos hd' hlogg)]
    exact hlogR_lt
  simp only [gompertzGrowth, tSharpGomp, ← Real.exp_nat_mul]
  have hmul : -r * (-Real.log (1 - Real.log (crossingRatio κ mb) / ((d : ℝ) * Real.log gInf)) / r) =
      Real.log (1 - Real.log (crossingRatio κ mb) / ((d : ℝ) * Real.log gInf)) := by
    field_simp [hr.ne']
  rw [hmul, Real.exp_log harg_pos]
  have hexp_arg : (d : ℝ) * (Real.log gInf * (1 - (1 - Real.log (crossingRatio κ mb) /
      ((d : ℝ) * Real.log gInf)))) = Real.log (crossingRatio κ mb) := by
    field_simp [hd'.ne', hlogg.ne']
    ring
  rw [hexp_arg, Real.exp_log hR]

/-- Positivity of crossing times when initially above the static pulled threshold (m̄ > m̄#(κ)). -/
lemma tSharpExp_pos {κ mb γ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hmb : mSharp κ < mb) (hγ : 0 < γ) (hd : 0 < d) :
    0 < tSharpExp κ mb γ d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR : 1 < crossingRatio κ mb := (one_lt_div (mSharp_pos hκ)).mpr hmb
  exact div_pos (Real.log_pos hR) (mul_pos hd' hγ)

lemma tSharpLin_pos {κ mb α : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hmb : mSharp κ < mb) (hα : 0 < α) (hd : 0 < d) :
    0 < tSharpLin κ mb α d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR : 1 < crossingRatio κ mb := (one_lt_div (mSharp_pos hκ)).mpr hmb
  have hpow : 1 < (crossingRatio κ mb) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_lt_rpow hR (by positivity)
  exact div_pos (by linarith) hα

/-- Exact vanishing of d/dt ln A_lin(t) at t = t_min (rev3 Theorem (hairtrigger)(b)). -/
theorem gaussian_log_peak_deriv_zero {d : ℕ} {γ σ₀ : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hsub : (d : ℝ) * γ < 1) :
    (1 - (d : ℝ) * γ) -
      (d : ℝ) * Real.exp (-2 * γ * gaussianTMin d γ σ₀) /
        (σ₀ ^ 2 + 2 * (expGrowth γ hγ.le).s (gaussianTMin d γ σ₀)) = 0 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : 0 < 1 - (d : ℝ) * γ := by linarith
  have h2 : 0 < 1 + γ * σ₀ ^ 2 := by nlinarith [sq_nonneg σ₀]
  rw [gaussianTMin_variance_eq hγ hsub]
  unfold gaussianTMin
  have harg : -2 * γ * (-Real.log ((1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2)) / (2 * γ)) =
      Real.log ((1 - (d : ℝ) * γ) * (1 + γ * σ₀ ^ 2)) := by
    field_simp [hγ.ne']
  rw [harg, Real.exp_log (mul_pos h1 h2)]
  field_simp [hd'.ne', h2.ne']
  ring

end GrowingHost

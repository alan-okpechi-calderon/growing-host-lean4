/-
  GrowingHost/SatConvLimit.lean

  Convergence step of `StaticCore`, part 2: the compactness/Liouville argument of rev4 Step 4
  (tex:1191-1195), with its two analytic inputs stated as explicit propositions:

  * `StaticCompactness d Z` (parabolic compactness): along every sequence σ_n → ∞, a
    subsequence of the translates u_n(s, z) = Z(r₀(σ_n) + z, σ_n + s) converges locally uniformly
    on ℝ² to a classical entire solution U of the 1D Fisher–KPP equation U_s = U_zz + U - U²
    with bounded U_s, U_z (`EntireKPPB`).  For a bounded classical solution this follows from interior Schauder
    estimates (the curvature coefficient (d-1)/r → 0 on the windows) + Arzelà–Ascoli.
  * `KPPLiouville W` (the Liouville lemma, [HNRR 2013, Lemma 4.1], which rests on
    [Berestycki–Hamel 2007, Theorem 3.5]; proved in SatLiouMain): an entire solution 0 ≤ U ≤ 1
    with bounded U_s, U_z that tends to 1 behind
    and to 0 ahead of z = 2s uniformly in s, and satisfies
    k₋ y e^{-y} ≤ U(s, 2s + y) ≤ k₊ (1 + y) e^{-y} for y ≥ y₁, is a translate Φ₂(z - 2s - ξ).

  Proved here (zero `sorry`, zero `axiom`): compactness + Liouville + (0 ≤ Z ≤ 1, smallness
  ahead, saturation behind, two-sided exponential tail on growing windows ahead of r₀(σ))
  ⇒ window convergence (`window_of_limit`) ⇒ `StaticCore` (`staticCore_of_limit`).  All the
  bookkeeping (extraction of a bad sequence, r₀(σ_n + s) - r₀(σ_n) → 2s, passing the bounds to
  the limit, the final contradiction) is done here.
-/
import GrowingHost.SatConvReduce

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatConv

open GrowingHost.SatRadial

/-- Classical (C^{2,1}) entire solution on ℝ² of the 1D Fisher–KPP equation
U_s = U_zz + U - U². -/
def EntireKPP (U : ℝ → ℝ → ℝ) : Prop :=
  ∃ Us Uz Uzz : ℝ → ℝ → ℝ,
    Continuous (fun p : ℝ × ℝ => U p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => Us p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => Uz p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => Uzz p.1 p.2) ∧
    (∀ s z, HasDerivAt (fun τ => U τ z) (Us s z) s) ∧
    (∀ s z, HasDerivAt (fun x => U s x) (Uz s z) z) ∧
    (∀ s z, HasDerivAt (fun x => Uz s x) (Uzz s z) z) ∧
    ∀ s z, Us s z = Uzz s z + U s z - U s z ^ 2

/-- `EntireKPP` together with bounded U_s and U_z on all of ℝ² (the limits produced by
`compactness_of_interiorEst` inherit this bound from `StaticInteriorEst`). -/
def EntireKPPB (U : ℝ → ℝ → ℝ) : Prop :=
  ∃ Us Uz Uzz : ℝ → ℝ → ℝ, ∃ M : ℝ,
    Continuous (fun p : ℝ × ℝ => U p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => Us p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => Uz p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => Uzz p.1 p.2) ∧
    (∀ s z, HasDerivAt (fun τ => U τ z) (Us s z) s) ∧
    (∀ s z, HasDerivAt (fun x => U s x) (Uz s z) z) ∧
    (∀ s z, HasDerivAt (fun x => Uz s x) (Uzz s z) z) ∧
    (∀ s z, Us s z = Uzz s z + U s z - U s z ^ 2) ∧
    ∀ s z, |Us s z| ≤ M ∧ |Uz s z| ≤ M

lemma EntireKPPB.entireKPP {U : ℝ → ℝ → ℝ} (h : EntireKPPB U) : EntireKPP U := by
  obtain ⟨Us, Uz, Uzz, -, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨Us, Uz, Uzz, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Liouville lemma** [HNRR 2013, Lemma 4.1] (via [Berestycki–Hamel 2007, Thm 3.5]),
specialised to f(u) = u(1 - u), c* = 2, λ* = 1, for classical entire solutions with bounded
U_s, U_z (proved in `SatLiouMain.liouville`). -/
def KPPLiouville (W : CriticalKPPWave) : Prop :=
  ∀ U : ℝ → ℝ → ℝ, EntireKPPB U →
    (∀ s z, 0 ≤ U s z ∧ U s z ≤ 1) →
    (∀ ε > 0, ∃ K, ∀ s z, z - 2 * s ≤ -K → 1 - ε ≤ U s z) →
    (∀ ε > 0, ∃ K, ∀ s z, K ≤ z - 2 * s → U s z ≤ ε) →
    (∃ km > 0, ∃ kp y1 : ℝ, ∀ s, ∀ y ≥ y1,
      km * y * Real.exp (-y) ≤ U s (2 * s + y) ∧ U s (2 * s + y) ≤ kp * (1 + y) * Real.exp (-y)) →
    ∃ ξ : ℝ, ∀ s z, U s z = W.Phi2 (z - 2 * s - ξ)

/-- Translates of Z around the Bramson position: u(s, z) = Z(r₀(σ) + z, σ + s). -/
def transl {d : ℕ} (Z : FKPPSol L1 d) (σ : ℝ) (s z : ℝ) : ℝ := Z.uHat (r0 d σ + z) (σ + s)

/-- **Parabolic compactness** of the translates of Z (locally uniform convergence of a
subsequence to a classical entire 1D Fisher–KPP solution with bounded U_s, U_z). -/
def StaticCompactness (d : ℕ) (Z : FKPPSol L1 d) : Prop :=
  ∀ σ : ℕ → ℝ, Tendsto σ atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ℝ → ℝ → ℝ, EntireKPPB U ∧
      ∀ L > 0, TendstoUniformlyOn (fun n (p : ℝ × ℝ) => transl Z (σ (φ n)) p.1 p.2)
        (fun p => U p.1 p.2) atTop (Icc (-L) L ×ˢ Icc (-L) L)

/-- Two-sided exponential tail ahead of r₀(σ), on windows y₁ ≤ y ≤ ρ(σ) with ρ(σ) → ∞
(the form in which the Bramson barriers give it, cf. [HNRR 2013, Props 2.3 and 3.1]). -/
def StaticTail (d : ℕ) (Z : FKPPSol L1 d) : Prop :=
  ∃ km > 0, ∃ kp y1 : ℝ, ∃ ρ : ℝ → ℝ, Tendsto ρ atTop atTop ∧ ∀ᶠ σ in atTop, ∀ y, y1 ≤ y →
    y ≤ ρ σ → km * y * Real.exp (-y) ≤ Z.uHat (r0 d σ + y) σ ∧
      Z.uHat (r0 d σ + y) σ ≤ kp * (1 + y) * Real.exp (-y)

/-- r₀(σ + s) - r₀(σ) - 2s → 0 as σ → ∞. -/
lemma r0_shift (d : ℕ) (s : ℝ) :
    Tendsto (fun σ => r0 d (σ + s) - r0 d σ - 2 * s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun σ : ℝ => 1 + s / σ) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := s)).div_atTop (tendsto_id (α := ℝ) (x := atTop))).const_add 1
    simpa using this
  have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul
    (-(((d : ℝ) + 2) / 2))
  rw [Real.log_one, mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (|s|)] with σ hσ
  have hσ0 : 0 < σ := lt_of_le_of_lt (abs_nonneg s) hσ
  have hσs : 0 < σ + s := by linarith [neg_abs_le s]
  have e : 1 + s / σ = (σ + s) / σ := by field_simp
  simp only [Function.comp, e]
  rw [Real.log_div hσs.ne' hσ0.ne']
  unfold r0; ring

/-- **Compactness + Liouville ⇒ window convergence.** -/
theorem window_of_limit {d : ℕ} (W : CriticalKPPWave) (Z : FKPPSol L1 d)
    (hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1)
    (hahead : StaticAhead d Z) (hbehind : StaticBehind d Z) (htail : StaticTail d Z)
    (hcpt : StaticCompactness d Z) (hlio : KPPLiouville W) : StaticWindow d W Z := by
  intro ε hε L hL
  by_contra hcon
  rw [not_eventually] at hcon
  have hfr := Frequently.forall_exists_of_atTop hcon
  choose σ hσn hσbad using fun n : ℕ => hfr (n : ℝ)
  have hσt : Tendsto σ atTop atTop :=
    tendsto_atTop_mono hσn tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, U, hU, hconv⟩ := hcpt σ hσt
  have hσφ : Tendsto (fun n => σ (φ n)) atTop atTop := hσt.comp hφ.tendsto_atTop
  -- pointwise convergence
  have hpt : ∀ s z, Tendsto (fun n => transl Z (σ (φ n)) s z) atTop (𝓝 (U s z)) := by
    intro s z
    have hL' : 0 < |s| + |z| + 1 := by positivity
    have hu := (hconv _ hL').tendsto_at (show (s, z) ∈ _ from
      ⟨⟨by linarith [neg_abs_le s, abs_nonneg z], by linarith [le_abs_self s, abs_nonneg z]⟩,
       ⟨by linarith [neg_abs_le z, abs_nonneg s], by linarith [le_abs_self z, abs_nonneg s]⟩⟩)
    exact hu
  -- times and shifts along the subsequence
  have hτ : ∀ s, Tendsto (fun n => σ (φ n) + s) atTop atTop := fun s =>
    tendsto_atTop_add_const_right _ s hσφ
  have hoff : ∀ s, Tendsto (fun n => r0 d (σ (φ n) + s) - r0 d (σ (φ n)) - 2 * s) atTop (𝓝 0) :=
    fun s => (r0_shift d s).comp hσφ
  have hr0big : ∀ a : ℝ, ∀ᶠ n in atTop, a ≤ r0 d (σ (φ n)) := fun a =>
    hσφ.eventually ((r0_ge d).and (eventually_ge_atTop a) |>.mono fun t ht => ht.2.trans ht.1)
  have hoff1 : ∀ s, ∀ᶠ n in atTop, |r0 d (σ (φ n) + s) - r0 d (σ (φ n)) - 2 * s| ≤ 1 := fun s =>
    (hoff s).eventually (Metric.closedBall_mem_nhds 0 one_pos) |>.mono fun n hn => by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hn
  -- (a) 0 ≤ U ≤ 1
  have hU01 : ∀ s z, 0 ≤ U s z ∧ U s z ≤ 1 := by
    intro s z
    have hev : ∀ᶠ n in atTop, 0 ≤ transl Z (σ (φ n)) s z ∧ transl Z (σ (φ n)) s z ≤ 1 := by
      filter_upwards [hr0big (-z), (hτ s).eventually (eventually_ge_atTop 0)] with n h1 h2
      exact ⟨Z.nonneg _ (by linarith) _ h2, hZ1 _ (by linarith) _ h2⟩
    exact ⟨ge_of_tendsto (hpt s z) (hev.mono fun n h => h.1),
      le_of_tendsto (hpt s z) (hev.mono fun n h => h.2)⟩
  -- (b) behind
  have hUb : ∀ ε > 0, ∃ K, ∀ s z, z - 2 * s ≤ -K → 1 - ε ≤ U s z := by
    intro e he
    obtain ⟨K, hK⟩ := hbehind e he
    refine ⟨K + 1, fun s z hz => ge_of_tendsto (hpt s z) ?_⟩
    filter_upwards [hr0big (-z), (hτ s).eventually hK, (hτ s).eventually (eventually_ge_atTop 0),
      hoff1 s] with n h1 h2 h3 h4
    refine h2 _ (by linarith) ?_
    have := (abs_le.1 h4).1
    linarith
  -- (c) ahead
  have hUa : ∀ ε > 0, ∃ K, ∀ s z, K ≤ z - 2 * s → U s z ≤ ε := by
    intro e he
    obtain ⟨K, hK⟩ := hahead e he
    refine ⟨K + 1, fun s z hz => le_of_tendsto (hpt s z) ?_⟩
    filter_upwards [(hτ s).eventually hK, hoff1 s] with n h2 h4
    refine h2 _ ?_
    have := (abs_le.1 h4).2
    linarith
  -- (d) tail
  have hUt : ∃ km > 0, ∃ kp y1 : ℝ, ∀ s, ∀ y ≥ y1,
      km * y * Real.exp (-y) ≤ U s (2 * s + y) ∧
        U s (2 * s + y) ≤ kp * (1 + y) * Real.exp (-y) := by
    obtain ⟨km, hkm, kp, y1, ρ, hρ, hT⟩ := htail
    refine ⟨km, hkm, kp, y1 + 1, fun s y hy => ?_⟩
    set yn : ℕ → ℝ := fun n => y - (r0 d (σ (φ n) + s) - r0 d (σ (φ n)) - 2 * s) with hyn
    have hynt : Tendsto yn atTop (𝓝 y) := by simpa using (tendsto_const_nhds (x := y)).sub (hoff s)
    have hcont1 : Tendsto (fun n => km * yn n * Real.exp (-yn n)) atTop
        (𝓝 (km * y * Real.exp (-y))) :=
      (hynt.const_mul km).mul ((Real.continuous_exp.tendsto _).comp hynt.neg)
    have hcont2 : Tendsto (fun n => kp * (1 + yn n) * Real.exp (-yn n)) atTop
        (𝓝 (kp * (1 + y) * Real.exp (-y))) :=
      ((hynt.const_add 1).const_mul kp).mul ((Real.continuous_exp.tendsto _).comp hynt.neg)
    have hpt' := hpt s (2 * s + y)
    have hev : ∀ᶠ n in atTop, km * yn n * Real.exp (-yn n) ≤ transl Z (σ (φ n)) s (2 * s + y) ∧
        transl Z (σ (φ n)) s (2 * s + y) ≤ kp * (1 + yn n) * Real.exp (-yn n) := by
      filter_upwards [(hτ s).eventually hT, (hτ s).eventually (hρ.eventually
        (eventually_ge_atTop (y + 1))), hoff1 s] with n h1 h2 h3
      have e : transl Z (σ (φ n)) s (2 * s + y) = Z.uHat (r0 d (σ (φ n) + s) + yn n) (σ (φ n) + s) := by
        simp only [transl, hyn]; ring_nf
      rw [e]
      have := abs_le.1 h3
      exact h1 (yn n) (by simp only [hyn]; linarith) (by simp only [hyn]; linarith)
    exact ⟨le_of_tendsto_of_tendsto hcont1 hpt' (hev.mono fun n h => h.1),
      le_of_tendsto_of_tendsto hpt' hcont2 (hev.mono fun n h => h.2)⟩
  -- (e) Liouville
  obtain ⟨ξ, hξ⟩ := hlio U hU hU01 hUb hUa hUt
  -- (f) contradiction at s = 0
  have hu := Metric.tendstoUniformlyOn_iff.1 (hconv L hL) ε hε
  obtain ⟨n, hn⟩ := (hu.and (eventually_ge_atTop 0)).exists
  obtain ⟨z, hz, hbad⟩ := by
    have := hσbad (φ n)
    push Not at this
    exact this ξ
  have h1 := hn.1 (0, z) ⟨⟨by linarith, hL.le⟩, hz⟩
  simp only [transl, add_zero, hξ, mul_zero, sub_zero] at h1
  rw [Real.dist_eq, abs_sub_comm] at h1
  linarith

/-- **Compactness + Liouville + bounds ⇒ static core.**  The convergence step of rev4 Step 4,
with the two analytic inputs (`StaticCompactness`, `KPPLiouville`) as hypotheses. -/
theorem staticCore_of_limit {d : ℕ} (W : CriticalKPPWave) (Z : FKPPSol L1 d)
    (hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1)
    (hfront : StaticFrontBounds d Z) (hbehind : StaticBehind d Z) (htail : StaticTail d Z)
    (hcpt : StaticCompactness d Z) (hlio : KPPLiouville W) : StaticCore d W Z :=
  staticCore_of_front_window W Z hZ1 hfront hbehind
    (window_of_limit W Z hZ1 (ahead_of_front hfront) hbehind htail hcpt hlio)

end GrowingHost.SatConv

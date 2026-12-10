module

public import DifferentialGeometry.Analysis.Elliptic.Operator.SmoothDenseLp
public import DifferentialGeometry.Analysis.Parabolic.Moser.FixedMetric.BombieriGiusti.Crossover
public import DifferentialGeometry.Analysis.Parabolic.Moser.FixedMetric.BombieriGiusti.Reciprocal
public import DifferentialGeometry.Analysis.Parabolic.Moser.Spacetime.Supremum

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Moser

open DifferentialGeometry.Analysis.Elliptic.Regularity
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def moserSmallExponentLocalBoundFactor
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g) (p τ c d D lower upper : ℝ) : ℝ :=
  let alpha := p / 2
  let beta := 1 - alpha
  let theta : ℝ := 1 / 2
  ∑' k : ℕ, theta ^ k *
    (alpha *
      (moserLocalBoundFactor (I := I) (M := M) g hdim
          (bombieriGiustiReciprocalLocalizer rho lower upper k) 2
          (bombieriGiustiDescendingLevel τ c (k + 1))
          (bombieriGiustiLatePivot τ c k)
          (bombieriGiustiIncreasingLevel d D (k + 1)) *
        (beta / theta) ^ beta) ^ (1 / alpha))

theorem summable_moserSmallExponentLocalBoundCost
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g)
    {p τ c d D lower upper : ℝ}
    (hp : 0 < p) (hp_two : p < 2)
    (hτc : τ < c) (hcd : c ≤ d) (hdD : d < D)
    (hlowerUpper : lower < upper) :
    let alpha := p / 2
    let beta := 1 - alpha
    let theta : ℝ := 1 / 2
    Summable (fun k : ℕ ↦ theta ^ k *
      (alpha *
        (moserLocalBoundFactor (I := I) (M := M) g hdim
            (bombieriGiustiReciprocalLocalizer rho lower upper k) 2
            (bombieriGiustiDescendingLevel τ c (k + 1))
            (bombieriGiustiLatePivot τ c k)
            (bombieriGiustiIncreasingLevel d D (k + 1)) *
          (beta / theta) ^ beta) ^ (1 / alpha))) := by
  let n := Module.finrank ℝ E
  let alpha := p / 2
  let beta := 1 - alpha
  let theta : ℝ := 1 / 2
  let F : ℕ → ℝ := fun k ↦
    moserLocalBoundFactor (I := I) (M := M) g hdim
      (bombieriGiustiReciprocalLocalizer rho lower upper k) 2
      (bombieriGiustiDescendingLevel τ c (k + 1))
      (bombieriGiustiLatePivot τ c k)
      (bombieriGiustiIncreasingLevel d D (k + 1))
  let degree := 2 * (n + 2)
  have halpha : 0 < alpha := div_pos hp two_pos
  have hbeta : 0 < beta := by dsimp only [beta, alpha]; linarith only [hp_two]
  have htheta : 0 < theta := by norm_num [theta]
  rcases exists_polynomial_bound_canonicalLateBombieriGiustiReverseCost
      g hdim rho hτc hcd hdD hlowerUpper with ⟨C, hC, hcost⟩
  let R := (beta / theta) ^ beta
  let K := alpha * (C * R) ^ (1 / alpha)
  let s := (degree : ℝ) / alpha
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hbeta htheta) _
  have hK : 0 ≤ K := mul_nonneg halpha.le
    (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hC) hR.le) _)
  have hFone : ∀ k, 1 ≤ F k := fun k ↦
    one_le_moserLocalBoundFactor g hdim
      (bombieriGiustiReciprocalLocalizer rho lower upper k) two_pos _ _ _
  have hF : ∀ k, F k ≤ C * (k + 1 : ℝ) ^ degree := by
    intro k
    have hFsquare : F k ≤ (F k) ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (zero_le_one.trans (hFone k)) (hFone k)
    calc
      F k ≤ (F k) ^ 2 := hFsquare
      _ = canonicalLateBombieriGiustiReverseCost (I := I) (M := M)
          g hdim rho τ c d D lower upper k := by
        rw [canonicalLateBombieriGiustiReverseCost, Real.rpow_two]
      _ ≤ C * (k + 1 : ℝ) ^ degree := by
        simpa only [degree, n] using hcost k
  have hpoint : ∀ k, alpha * (F k * R) ^ (1 / alpha) ≤
      K * (k + 1 : ℝ) ^ s := by
    intro k
    let m : ℝ := k + 1
    have hm : 0 < m := by positivity
    have hFR : F k * R ≤ (C * m ^ degree) * R :=
      mul_le_mul_of_nonneg_right (by simpa only [m] using hF k) hR.le
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg (zero_le_one.trans (hFone k)) hR.le)
      hFR (div_pos one_pos halpha).le
    calc
      alpha * (F k * R) ^ (1 / alpha) ≤
          alpha * ((C * m ^ degree) * R) ^ (1 / alpha) :=
        mul_le_mul_of_nonneg_left hrpow halpha.le
      _ = K * m ^ s := by
        have hpower : ((C * m ^ degree) * R) ^ (1 / alpha) =
            (C * R) ^ (1 / alpha) * m ^ ((degree : ℝ) * (1 / alpha)) := by
          rw [show (C * m ^ degree) * R = (C * R) * m ^ degree by ring,
            Real.mul_rpow (mul_nonneg (zero_le_one.trans hC) hR.le)
              (pow_nonneg hm.le degree),
            ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
        have hexponent : (degree : ℝ) * (1 / alpha) = (degree : ℝ) / alpha := by
          rw [mul_one_div]
        rw [hpower, hexponent]
        dsimp only [K, s]
        rw [mul_assoc]
      _ = K * (k + 1 : ℝ) ^ s := by rfl
  have hmajor : Summable (fun k : ℕ ↦
      theta ^ k * (K * (k + 1 : ℝ) ^ s)) := by
    have hs := summable_geometric_mul_nat_add_rpow
      (r := theta) (by norm_num [theta]) (by norm_num [theta, Real.norm_eq_abs]) s
    refine (hs.mul_right K).congr ?_
    intro k
    rw [mul_assoc, mul_comm ((k + 1 : ℝ) ^ s) K]
  apply Summable.of_nonneg_of_le
  · intro k
    exact mul_nonneg (pow_nonneg htheta.le k)
      (mul_nonneg halpha.le (Real.rpow_nonneg
        (mul_nonneg (Real.exp_pos _).le hR.le) _))
  · intro k
    exact mul_le_mul_of_nonneg_left (hpoint k) (pow_nonneg htheta.le k)
  · simpa only [alpha, beta, theta, F, R] using hmajor

theorem moserSmallExponentLocalBoundFactor_nonneg
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g)
    {p τ c d D lower upper : ℝ} (hp : 0 < p) (hp_two : p < 2) :
    0 ≤ moserSmallExponentLocalBoundFactor (I := I) (M := M)
      g hdim rho p τ c d D lower upper := by
  let alpha := p / 2
  let beta := 1 - alpha
  let theta : ℝ := 1 / 2
  have halpha : 0 < alpha := div_pos hp two_pos
  have hbeta : 0 < beta := by dsimp only [beta, alpha]; linarith only [hp_two]
  unfold moserSmallExponentLocalBoundFactor
  apply tsum_nonneg
  intro k
  exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
    (mul_nonneg halpha.le (Real.rpow_nonneg
      (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (div_nonneg hbeta.le (by norm_num)) _)) _))

private theorem local_boundedness_of_subsolution_of_lt_two
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun z : ℝ × M ↦ u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p τ c d D outerLower outerUpper lower upper : ℝ}
    (hp : 0 < p) (hp_two : p < 2)
    (hτc : τ < c) (hcd : c ≤ d) (hdD : d < D)
    (houter : outerLower < outerUpper) (houterLower : outerUpper ≤ lower)
    (hlowerUpper : lower < upper)
    (hpde : ∀ t ∈ Icc τ D, ∀ x : M,
      deriv (fun s ↦ u s x) t ≤
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x) :
    ∀ t ∈ Icc c d, ∀ x : M,
      (bombieriGiustiSpatialCutoff rho lower upper 0).toFun x ≠ 0 →
      u t x ≤
        moserSmallExponentLocalBoundFactor (I := I) (M := M)
            g hdim rho p τ c d D lower upper *
          localizedSpacetimeRpowNorm (I := I) (M := M)
            (spatialCutoffBetween rho outerLower outerUpper) u p τ D := by
  let alpha := p / 2
  let beta := 1 - alpha
  let theta : ℝ := 1 / 2
  let cutoff : ℕ → SmoothScalar g := fun k ↦
    bombieriGiustiSpatialCutoff rho lower upper k
  let localizer : ℕ → SmoothScalar g := fun k ↦
    bombieriGiustiReciprocalLocalizer rho lower upper k
  let a : ℕ → ℝ := bombieriGiustiDescendingLevel τ c
  let b : ℕ → ℝ := bombieriGiustiIncreasingLevel d D
  let pivot : ℕ → ℝ := bombieriGiustiLatePivot τ c
  let F : ℕ → ℝ := fun k ↦
    moserLocalBoundFactor (I := I) (M := M) g hdim (localizer k) 2
      (a (k + 1)) (pivot k) (b (k + 1))
  let N := localizedSpacetimeRpowNorm (I := I) (M := M)
    (spatialCutoffBetween rho outerLower outerUpper) u p τ D
  let X : ℕ → ℝ := fun k ↦
    localizedSpacetimeSup (I := I) (cutoff k) u (a k) (b k)
  have halpha : 0 < alpha := div_pos hp two_pos
  have halpha_one : alpha < 1 := by dsimp only [alpha]; linarith only [hp_two]
  have hbeta : 0 < beta := sub_pos.mpr halpha_one
  have halphaBeta : alpha + beta = 1 := by dsimp only [beta]; ring
  have htheta : 0 < theta := by norm_num [theta]
  have htheta_one : theta < 1 := by norm_num [theta]
  have ha : ∀ k, τ ≤ a k := fun k ↦
    (bombieriGiustiDescendingLevel_gt hτc k).le
  have hb : ∀ k, b k ≤ D := fun k ↦
    (bombieriGiustiIncreasingLevel_lt hdD k).le
  have hab : ∀ k, a k ≤ b k := fun k ↦
    (bombieriGiustiDescendingLevel_le hτc k).trans
      (hcd.trans (bombieriGiustiIncreasingLevel_ge hdD k))
  have hN : 0 ≤ N := localizedSpacetimeRpowNorm_nonneg
    (I := I) (M := M) _ u (fun t x ↦ (hpos t x).le) p τ D
  intro t ht x hx
  have hcutoff : ∀ k, (cutoff k).toFun x ≠ 0 := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
        intro hzero
        have hmono := bombieriGiustiSpatialCutoff_mono
          rho hlowerUpper k x
        change (cutoff k).toFun x ^ 2 ≤ (cutoff (k + 1)).toFun x ^ 2 at hmono
        rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hmono
        have hsquare : (cutoff k).toFun x ^ 2 = 0 :=
          le_antisymm hmono (sq_nonneg _)
        exact ih (sq_eq_zero_iff.mp hsquare)
  have hXpos : ∀ k, 0 < X k := by
    intro k
    exact localizedSpacetimeSup_pos (I := I) (M := M)
      (cutoff k) u hu.continuous hpos (hab k) ⟨x, hcutoff k⟩
  have hXbdd : BddAbove (Set.range X) := by
    apply bddAbove_range_localizedSpacetimeSup
      (I := I) (M := M) cutoff u hu.continuous ha hb hab
    intro k
    exact ⟨x, hcutoff k⟩
  have hFnonneg : ∀ k, 0 ≤ F k := fun k ↦ (Real.exp_pos _).le
  have hcoefficient_nonneg : ∀ k, 0 ≤ F k * N ^ alpha := fun k ↦
    mul_nonneg (hFnonneg k) (Real.rpow_nonneg hN _)
  have hstep : ∀ k, X k ≤
      (F k * N ^ alpha) * X (k + 1) ^ beta := by
    intro k
    have haOuterInner : a (k + 1) < a k := by
      exact bombieriGiustiDescendingLevel_strictAnti hτc (Nat.lt_succ_self k)
    have hbInnerOuter : b k < b (k + 1) := by
      exact bombieriGiustiIncreasingLevel_strictMono hdD (Nat.lt_succ_self k)
    have haOuterPivot : a (k + 1) < pivot k := by
      dsimp only [a, pivot, bombieriGiustiLatePivot]
      linarith only [haOuterInner]
    have hpivotInner : pivot k < a k := by
      dsimp only [a, pivot, bombieriGiustiLatePivot]
      linarith only [haOuterInner]
    have hpivotOuter : pivot k ≤ b (k + 1) :=
      hpivotInner.le.trans ((hab k).trans hbInnerOuter.le)
    have hpdeOuter : ∀ s ∈ Icc (a (k + 1)) (b (k + 1)), ∀ y : M,
        deriv (fun q ↦ u q y) s ≤
          ΔG (I := I) g (smoothScalarSlice (I := I) g u hu s).toContMDiffMap y := by
      intro s hs y
      exact hpde s ⟨(ha (k + 1)).trans hs.1, hs.2.trans (hb (k + 1))⟩ y
    have hnormBound : ∀ s ∈ Icc (a (k + 1)) (b (k + 1)), ∀ y,
        (spatialMoserCutoff (localizer k) 0).toFun y ≠ 0 →
          u s y ≤ X (k + 1) := by
      intro s hs y hy
      apply le_localizedSpacetimeSup (I := I) (M := M)
        (cutoff (k + 1)) u hu.continuous hs
      intro hzero
      have hmono := reciprocalLocalizer_le_bombieriGiustiSpatialCutoff_succ
        rho hlowerUpper k y
      change (spatialMoserCutoff (localizer k) 0).toFun y ^ 2 ≤
        (cutoff (k + 1)).toFun y ^ 2 at hmono
      rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hmono
      exact hy (sq_eq_zero_iff.mp (le_antisymm hmono (sq_nonneg _)))
    have hinterpolation := localizedSpacetimeRpowNorm_le_of_bound_on_cutoff
      (I := I) (M := M) (spatialMoserCutoff (localizer k) 0) u
      hu.continuous hpos hp (by linarith only [hp_two] : p ≤ 2)
      (hXpos (k + 1)) hnormBound
    have hnormMono : localizedSpacetimeRpowNorm (I := I) (M := M)
        (spatialMoserCutoff (localizer k) 0) u p (a (k + 1)) (b (k + 1)) ≤ N := by
      apply localizedSpacetimeRpowNorm_mono_measure
        (I := I) (M := M) u hu.continuous hpos hp (ha (k + 1)) (hb (k + 1))
      intro y
      exact (reciprocalLocalizer_le_bombieriGiustiSpatialCutoff_succ
        rho hlowerUpper k y).trans
        (bombieriGiustiSpatialCutoff_le_outer rho houter houterLower
          hlowerUpper (k + 1) y)
    have hnormPower : localizedSpacetimeRpowNorm (I := I) (M := M)
        (spatialMoserCutoff (localizer k) 0) u p (a (k + 1)) (b (k + 1)) ^ alpha ≤
        N ^ alpha := by
      exact Real.rpow_le_rpow
        (localizedSpacetimeRpowNorm_nonneg (I := I) (M := M) _ u
          (fun s y ↦ (hpos s y).le) p (a (k + 1)) (b (k + 1)))
        hnormMono halpha.le
    have hnormTwo : localizedSpacetimeRpowNorm (I := I) (M := M)
        (spatialMoserCutoff (localizer k) 0) u 2 (a (k + 1)) (b (k + 1)) ≤
        N ^ alpha * X (k + 1) ^ beta := by
      calc
        _ ≤ localizedSpacetimeRpowNorm (I := I) (M := M)
              (spatialMoserCutoff (localizer k) 0) u p
                (a (k + 1)) (b (k + 1)) ^ (p / 2) *
            X (k + 1) ^ (1 - p / 2) := hinterpolation
        _ ≤ N ^ alpha * X (k + 1) ^ beta := by
          exact mul_le_mul_of_nonneg_right
            (by simpa only [alpha] using hnormPower)
            (Real.rpow_nonneg (hXpos (k + 1)).le _)
    apply localizedSpacetimeSup_le (I := I) (M := M)
      (cutoff k) u (hab k) ⟨x, hcutoff k⟩
    intro s hs y hy
    have hsLocal : s ∈ Ioo (pivot k) (b (k + 1)) :=
      ⟨hpivotInner.trans_le hs.1, hs.2.trans_lt hbInnerOuter⟩
    have hyLocal : 1 < (localizer k).toFun y := by
      exact one_lt_bombieriGiustiReciprocalLocalizer_of_ne_zero
        rho hlowerUpper k y hy
    have hlocal := local_boundedness_of_subsolution
      (I := I) (M := M) g hdim (localizer k) u hu hpos
        (p₀ := 2) le_rfl haOuterPivot hpivotOuter hpdeOuter
        s hsLocal y hyLocal
    have hlocal' : u s y ≤ F k *
        localizedSpacetimeRpowNorm (I := I) (M := M)
          (spatialMoserCutoff (localizer k) 0) u 2
            (a (k + 1)) (b (k + 1)) := by
      rw [moserLocalBound] at hlocal
      rwa [moserNormalizedMass_zero_eq_localizedSpacetimeRpowNorm
        (I := I) (M := M) (Module.finrank ℝ E) (localizer k) u hu hpos
          (hab (k + 1))] at hlocal
    calc
      u s y ≤ F k * localizedSpacetimeRpowNorm (I := I) (M := M)
          (spatialMoserCutoff (localizer k) 0) u 2
            (a (k + 1)) (b (k + 1)) := hlocal'
      _ ≤ F k * (N ^ alpha * X (k + 1) ^ beta) :=
        mul_le_mul_of_nonneg_left hnormTwo (hFnonneg k)
      _ = (F k * N ^ alpha) * X (k + 1) ^ beta := by rw [mul_assoc]
  have hstructural := summable_moserSmallExponentLocalBoundCost
    (I := I) (M := M) g hdim rho hp hp_two hτc hcd hdD hlowerUpper
  have hstructural' : Summable (fun k : ℕ ↦ theta ^ k *
      (alpha * (F k * (beta / theta) ^ beta) ^ (1 / alpha))) := by
    simpa only [alpha, beta, theta, F, localizer, a, b, pivot] using hstructural
  have hterm : ∀ k, theta ^ k *
      (alpha * (((F k * N ^ alpha) * (beta / theta) ^ beta) ^ (1 / alpha))) =
    (theta ^ k *
      (alpha * (F k * (beta / theta) ^ beta) ^ (1 / alpha))) * N := by
    intro k
    have hFbeta : 0 ≤ F k * (beta / theta) ^ beta :=
      mul_nonneg (hFnonneg k)
        (Real.rpow_nonneg (div_nonneg hbeta.le htheta.le) _)
    have hNalpha : 0 ≤ N ^ alpha := Real.rpow_nonneg hN _
    rw [show (F k * N ^ alpha) * (beta / theta) ^ beta =
        (F k * (beta / theta) ^ beta) * N ^ alpha by ring,
      Real.mul_rpow hFbeta hNalpha, ← Real.rpow_mul hN]
    have hcancel : alpha * (1 / alpha) = 1 := by field_simp [halpha.ne']
    rw [hcancel, Real.rpow_one]
    ring
  have hsummable : Summable (fun k : ℕ ↦ theta ^ k *
      (alpha * (((F k * N ^ alpha) * (beta / theta) ^ beta) ^ (1 / alpha)))) := by
    refine (hstructural'.mul_right N).congr ?_
    intro k
    exact (hterm k).symm
  have hhole := DifferentialGeometry.Analysis.weighted_summable_hole_filling
    hXbdd (fun k ↦ (hXpos k).le) hcoefficient_nonneg halpha hbeta
      halphaBeta htheta htheta_one hsummable hstep
  have hfactor : (∑' k : ℕ, theta ^ k *
      (alpha * (((F k * N ^ alpha) * (beta / theta) ^ beta) ^ (1 / alpha)))) =
      moserSmallExponentLocalBoundFactor (I := I) (M := M)
          g hdim rho p τ c d D lower upper * N := by
    rw [tsum_congr hterm, tsum_mul_right]
    rfl
  calc
    u t x ≤ X 0 := le_localizedSpacetimeSup
      (I := I) (M := M) (cutoff 0) u hu.continuous
        (by simpa only [a, b, bombieriGiustiDescendingLevel_zero,
          bombieriGiustiIncreasingLevel_zero] using ht) hx
    _ ≤ ∑' k : ℕ, theta ^ k *
        (alpha * (((F k * N ^ alpha) * (beta / theta) ^ beta) ^ (1 / alpha))) := hhole
    _ = moserSmallExponentLocalBoundFactor (I := I) (M := M)
          g hdim rho p τ c d D lower upper * N := hfactor

private theorem local_boundedness_of_subsolution_of_two_le
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun z : ℝ × M ↦ u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p τ c d D outerLower outerUpper lower upper : ℝ}
    (hp : 2 ≤ p) (hτc : τ < c) (hcd : c ≤ d) (hdD : d < D)
    (houter : outerLower < outerUpper) (houterLower : outerUpper ≤ lower)
    (hlowerUpper : lower < upper)
    (hpde : ∀ t ∈ Icc τ D, ∀ x : M,
      deriv (fun s ↦ u s x) t ≤
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x) :
    ∀ t ∈ Icc c d, ∀ x : M,
      (bombieriGiustiSpatialCutoff rho lower upper 0).toFun x ≠ 0 →
      u t x ≤
        moserLocalBoundFactor (I := I) (M := M) g hdim
            (bombieriGiustiReciprocalLocalizer rho lower upper 0) p
            (bombieriGiustiDescendingLevel τ c 1)
            (bombieriGiustiLatePivot τ c 0)
            (bombieriGiustiIncreasingLevel d D 1) *
          localizedSpacetimeRpowNorm (I := I) (M := M)
            (spatialCutoffBetween rho outerLower outerUpper) u p τ D := by
  let aOuter := bombieriGiustiDescendingLevel τ c 1
  let pivot := bombieriGiustiLatePivot τ c 0
  let bOuter := bombieriGiustiIncreasingLevel d D 1
  let localizer := bombieriGiustiReciprocalLocalizer rho lower upper 0
  have haOuterPivot : aOuter < pivot := by
    dsimp only [aOuter, pivot, bombieriGiustiLatePivot]
    have hdesc := bombieriGiustiDescendingLevel_strictAnti hτc (by decide : 0 < 1)
    linarith only [hdesc]
  have hpivotc : pivot < c := by
    dsimp only [pivot, bombieriGiustiLatePivot]
    rw [bombieriGiustiDescendingLevel_zero]
    have hdesc := bombieriGiustiDescendingLevel_strictAnti hτc (by decide : 0 < 1)
    have hdesc' : bombieriGiustiDescendingLevel τ c 1 < c := by
      simpa only [bombieriGiustiDescendingLevel_zero] using hdesc
    linarith
  have hdbOuter : d < bOuter := by
    dsimp only [bOuter]
    simpa only [bombieriGiustiIncreasingLevel_zero] using
      bombieriGiustiIncreasingLevel_strictMono hdD (by decide : 0 < 1)
  have hτaOuter : τ < aOuter := by
    exact bombieriGiustiDescendingLevel_gt hτc 1
  have hbOuterD : bOuter < D := by
    exact bombieriGiustiIncreasingLevel_lt hdD 1
  have haOuterbOuter : aOuter ≤ bOuter := by
    exact (bombieriGiustiDescendingLevel_le hτc 1).trans
      (hcd.trans hdbOuter.le)
  have hpivotbOuter : pivot ≤ bOuter :=
    hpivotc.le.trans (hcd.trans hdbOuter.le)
  have hpdeOuter : ∀ t ∈ Icc aOuter bOuter, ∀ x : M,
      deriv (fun s ↦ u s x) t ≤
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x := by
    intro t ht x
    exact hpde t ⟨hτaOuter.le.trans ht.1, ht.2.trans hbOuterD.le⟩ x
  intro t ht x hx
  have htLocal : t ∈ Ioo pivot bOuter :=
    ⟨hpivotc.trans_le ht.1, ht.2.trans_lt hdbOuter⟩
  have hxLocal : 1 < localizer.toFun x := by
    exact one_lt_bombieriGiustiReciprocalLocalizer_of_ne_zero
      rho hlowerUpper 0 x hx
  have hlocal := local_boundedness_of_subsolution
    (I := I) (M := M) g hdim localizer u hu hpos hp haOuterPivot
      hpivotbOuter hpdeOuter t htLocal x hxLocal
  have hlocal' : u t x ≤
      moserLocalBoundFactor (I := I) (M := M) g hdim
          localizer p aOuter pivot bOuter *
        localizedSpacetimeRpowNorm (I := I) (M := M)
          (spatialMoserCutoff localizer 0) u p aOuter bOuter := by
    rw [moserLocalBound] at hlocal
    rwa [moserNormalizedMass_zero_eq_localizedSpacetimeRpowNorm
      (I := I) (M := M) (Module.finrank ℝ E) localizer u hu hpos
        haOuterbOuter] at hlocal
  have hmono : localizedSpacetimeRpowNorm (I := I) (M := M)
      (spatialMoserCutoff localizer 0) u p aOuter bOuter ≤
    localizedSpacetimeRpowNorm (I := I) (M := M)
      (spatialCutoffBetween rho outerLower outerUpper) u p τ D := by
    apply localizedSpacetimeRpowNorm_mono_measure
      (I := I) (M := M) u hu.continuous hpos (lt_of_lt_of_le two_pos hp)
      hτaOuter.le hbOuterD.le
    intro y
    exact (reciprocalLocalizer_le_bombieriGiustiSpatialCutoff_succ
      rho hlowerUpper 0 y).trans
      (bombieriGiustiSpatialCutoff_le_outer rho houter houterLower
        hlowerUpper 1 y)
  exact hlocal'.trans (mul_le_mul_of_nonneg_left hmono
    (Real.exp_pos _).le)

def moserPositiveExponentLocalBoundFactor
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g) (p τ c d D lower upper : ℝ) : ℝ :=
  if p < 2 then
    moserSmallExponentLocalBoundFactor (I := I) (M := M)
      g hdim rho p τ c d D lower upper
  else
    moserLocalBoundFactor (I := I) (M := M) g hdim
      (bombieriGiustiReciprocalLocalizer rho lower upper 0) p
      (bombieriGiustiDescendingLevel τ c 1)
      (bombieriGiustiLatePivot τ c 0)
      (bombieriGiustiIncreasingLevel d D 1)

theorem moserPositiveExponentLocalBoundFactor_nonneg
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g)
    {p τ c d D lower upper : ℝ} (hp : 0 < p) :
    0 ≤ moserPositiveExponentLocalBoundFactor (I := I) (M := M)
      g hdim rho p τ c d D lower upper := by
  by_cases hp_two : p < 2
  · rw [moserPositiveExponentLocalBoundFactor, ite_eq_left hp_two]
    exact moserSmallExponentLocalBoundFactor_nonneg
      g hdim rho hp hp_two
  · rw [moserPositiveExponentLocalBoundFactor, ite_eq_right hp_two]
    exact (Real.exp_pos _).le

theorem local_boundedness_of_subsolution_rpow
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho : SmoothScalar g)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun z : ℝ × M ↦ u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p τ c d D outerLower outerUpper lower upper : ℝ}
    (hp : 0 < p) (hτc : τ < c) (hcd : c ≤ d) (hdD : d < D)
    (houter : outerLower < outerUpper) (houterLower : outerUpper ≤ lower)
    (hlowerUpper : lower < upper)
    (hpde : ∀ t ∈ Icc τ D, ∀ x : M,
      deriv (fun s ↦ u s x) t ≤
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x) :
    ∀ t ∈ Icc c d, ∀ x : M,
      (bombieriGiustiSpatialCutoff rho lower upper 0).toFun x ≠ 0 →
      u t x ≤
        moserPositiveExponentLocalBoundFactor (I := I) (M := M)
            g hdim rho p τ c d D lower upper *
          localizedSpacetimeRpowNorm (I := I) (M := M)
            (spatialCutoffBetween rho outerLower outerUpper) u p τ D := by
  by_cases hp_two : p < 2
  · simpa only [moserPositiveExponentLocalBoundFactor, ite_eq_left hp_two] using
      (local_boundedness_of_subsolution_of_lt_two
        (I := I) (M := M) g hdim rho u hu hpos hp hp_two hτc hcd hdD
          houter houterLower hlowerUpper hpde)
  · have hpTwo : 2 ≤ p := le_of_not_gt hp_two
    simpa only [moserPositiveExponentLocalBoundFactor, ite_eq_right hp_two] using
      (local_boundedness_of_subsolution_of_two_le
        (I := I) (M := M) g hdim rho u hu hpos hpTwo hτc hcd hdD
          houter houterLower hlowerUpper hpde)

end DifferentialGeometry.Analysis.Parabolic.Moser

end

end

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Moser

open DifferentialGeometry.Analysis.Elliptic.Regularity
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def separatedCylinderHarnackFactor
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho averagingCutoff : SmoothScalar g)
    (C p A earlyLower earlyUpper b τ c lateLower lateUpper d D B
      lower upper innerLower innerUpper : ℝ) : ℝ :=
  moserPositiveExponentLocalBoundFactor (I := I) (M := M)
      g hdim rho p A earlyLower earlyUpper b innerLower innerUpper *
    moserPositiveExponentLocalBoundFactor (I := I) (M := M)
      g hdim rho p c lateLower lateUpper d innerLower innerUpper *
    canonicalBombieriGiustiCrossoverBound (I := I) (M := M)
      g hdim rho averagingCutoff C p A b τ c d D B lower upper

theorem separatedCylinderHarnackFactor_nonneg
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho averagingCutoff : SmoothScalar g)
    {C p A earlyLower earlyUpper b τ c lateLower lateUpper d D B
      lower upper innerLower innerUpper : ℝ} (hp : 0 < p) :
    0 ≤ separatedCylinderHarnackFactor (I := I) (M := M)
      g hdim rho averagingCutoff C p A earlyLower earlyUpper b τ c
        lateLower lateUpper d D B lower upper innerLower innerUpper := by
  unfold separatedCylinderHarnackFactor
  exact mul_nonneg
    (mul_nonneg
      (moserPositiveExponentLocalBoundFactor_nonneg
        g hdim rho hp)
      (moserPositiveExponentLocalBoundFactor_nonneg
        g hdim rho hp))
    (by unfold canonicalBombieriGiustiCrossoverBound; positivity)

theorem harnack_on_separated_cylinders
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho outer averagingCutoff : SmoothScalar g)
    (C : ℝ) (hC : 0 < C)
    (hP : HasLocalizedPoincareAtAverage (I := I) (M := M) g
      outer averagingCutoff C)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : ℝ × M ↦ u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p A earlyLower earlyUpper b τ c lateLower lateUpper d D B
      lower upper innerLower innerUpper : ℝ}
    (hp : 0 < p) (hp_one : p < 1)
    (hAearly : A < earlyLower) (hearly : earlyLower ≤ earlyUpper)
    (hearlyb : earlyUpper < b) (hbτ : b < τ)
    (hτc : τ < c) (hclate : c < lateLower)
    (hlate : lateLower ≤ lateUpper) (hlated : lateUpper < d)
    (hdD : d < D) (hB : 0 ≤ B)
    (hlowerUpper : lower < upper) (hupperInner : upper ≤ innerLower)
    (hinner : innerLower < innerUpper)
    (hrho : ∀ x : M,
      g.inner x
          (gradFun (I := I) g rho.toFun x)
          (gradFun (I := I) g rho.toFun x) ≤ B)
    (hearlyMeasure : ∀ k,
      localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k) A
          (bombieriGiustiIncreasingLevel b τ k) ≠ 0)
    (hearlyMeasure_le_one : ∀ k,
      (localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k) A
          (bombieriGiustiIncreasingLevel b τ k)).real Set.univ ≤ 1)
    (hlateMeasure : ∀ k,
      localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k)
          (bombieriGiustiDescendingLevel τ c k)
          (bombieriGiustiIncreasingLevel d D k) ≠ 0)
    (hlateMeasure_le_one : ∀ k,
      (localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k)
          (bombieriGiustiDescendingLevel τ c k)
          (bombieriGiustiIncreasingLevel d D k)).real Set.univ ≤ 1)
    (houter : ∀ k x,
      (bombieriGiustiSpatialCutoff rho lower upper k).toFun x ^ 2 ≤
        outer.toFun x ^ 2)
    (hmass : 0 < cutoffMass (I := I) (M := M) averagingCutoff)
    (hpde : ∀ t ∈ Icc A D, ∀ x : M,
      deriv (fun q ↦ u q x) t =
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x) :
    ∀ t ∈ Icc earlyLower earlyUpper, ∀ x : M,
      (bombieriGiustiSpatialCutoff rho innerLower innerUpper 0).toFun x ≠ 0 →
      ∀ q ∈ Icc lateLower lateUpper, ∀ y : M,
        (bombieriGiustiSpatialCutoff rho innerLower innerUpper 0).toFun y ≠ 0 →
        u t x ≤
          separatedCylinderHarnackFactor (I := I) (M := M)
              g hdim rho averagingCutoff C p A earlyLower earlyUpper b τ c
                lateLower lateUpper d D B lower upper innerLower innerUpper *
            u q y := by
  let v : ℝ → M → ℝ := fun t x ↦ (u t x)⁻¹
  let earlyNorm := localizedSpacetimeRpowNorm (I := I) (M := M)
    (bombieriGiustiSpatialCutoff rho lower upper 0) u p A b
  let lateNorm := localizedSpacetimeRpowNorm (I := I) (M := M)
    (bombieriGiustiSpatialCutoff rho lower upper 0) v p c d
  let earlyFactor := moserPositiveExponentLocalBoundFactor (I := I) (M := M)
    g hdim rho p A earlyLower earlyUpper b innerLower innerUpper
  let lateFactor := moserPositiveExponentLocalBoundFactor (I := I) (M := M)
    g hdim rho p c lateLower lateUpper d innerLower innerUpper
  let crossoverBound := canonicalBombieriGiustiCrossoverBound (I := I) (M := M)
    g hdim rho averagingCutoff C p A b τ c d D B lower upper
  have houterSpatial :
      bombieriGiustiDescendingLevel lower upper 1 < upper := by
    simpa only [bombieriGiustiDescendingLevel_zero] using
      bombieriGiustiDescendingLevel_strictAnti hlowerUpper
        (Nat.zero_lt_succ 0)
  have hbD : b ≤ D :=
    hbτ.le.trans (hτc.le.trans (hclate.le.trans
      (hlate.trans (hlated.le.trans hdD.le))))
  have hAc : A ≤ c :=
    hAearly.le.trans (hearly.trans (hearlyb.le.trans (hbτ.le.trans hτc.le)))
  have hv : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : ℝ × M ↦ v z.1 z.2) := by
    simpa only [v, Real.rpow_neg_one] using
      contMDiff_rpow_of_pos hu hpos (-1 : ℝ)
  have hvpos : ∀ t x, 0 < v t x := fun t x ↦ inv_pos.mpr (hpos t x)
  have hvpde : ∀ t ∈ Icc c d, ∀ x : M,
      deriv (fun s ↦ v s x) t ≤
        ΔG (I := I) g (smoothScalarSlice (I := I) g v hv t).toContMDiffMap x := by
    intro t ht x
    have h := rpow_subsolution_of_supersolution
      (I := I) (M := M) g u (fun _ _ ↦ 0) hu hpos
      (q := -1) (by norm_num) (t := t) (x := x)
      (by simpa only [add_zero] using
        (hpde t ⟨hAc.trans ht.1, ht.2.trans hdD.le⟩ x).ge)
    simpa only [v, Real.rpow_neg_one, rpowSource, mul_zero, add_zero] using h
  have hnorm : earlyNorm * lateNorm ≤ crossoverBound := by
    simpa only [earlyNorm, lateNorm, v, crossoverBound] using
      localizedSpacetimeRpowNorm_mul_inv_le_canonicalBombieriGiustiCrossover_of_supersolution
        (I := I) (M := M) g hdim rho outer averagingCutoff C hC hP
          u hu hpos hp hp_one (hAearly.le.trans (hearly.trans hearlyb.le)) hbτ
          hτc (hclate.le.trans (hlate.trans hlated.le)) hdD hB hlowerUpper
          hrho hearlyMeasure hearlyMeasure_le_one hlateMeasure
          hlateMeasure_le_one houter hmass
          (fun t ht x ↦ (hpde t ht x).ge)
  have hearlyFactor : 0 ≤ earlyFactor := by
    exact moserPositiveExponentLocalBoundFactor_nonneg g hdim rho hp
  have hlateFactor : 0 ≤ lateFactor := by
    exact moserPositiveExponentLocalBoundFactor_nonneg g hdim rho hp
  have hearlyNorm : 0 ≤ earlyNorm := by
    exact localizedSpacetimeRpowNorm_nonneg _ u (fun t x ↦ (hpos t x).le) p A b
  intro t ht x hx q hq y hy
  have hlocalEarly : u t x ≤ earlyFactor * earlyNorm := by
    simpa only [earlyFactor, earlyNorm, bombieriGiustiSpatialCutoff,
      Nat.mul_zero, Nat.zero_add, bombieriGiustiDescendingLevel_zero] using
      local_boundedness_of_subsolution_rpow
        (I := I) (M := M) g hdim rho u hu hpos hp hAearly hearly hearlyb
          houterSpatial hupperInner hinner
          (fun s hs z ↦ (hpde s ⟨hs.1, hs.2.trans hbD⟩ z).le)
          t ht x hx
  have hlocalLate : (u q y)⁻¹ ≤ lateFactor * lateNorm := by
    simpa only [lateFactor, lateNorm, v, bombieriGiustiSpatialCutoff,
      Nat.mul_zero, Nat.zero_add, bombieriGiustiDescendingLevel_zero] using
      local_boundedness_of_subsolution_rpow
        (I := I) (M := M) g hdim rho v hv hvpos hp hclate hlate hlated
          houterSpatial hupperInner hinner hvpde q hq y hy
  have hpointProduct : u t x * (u q y)⁻¹ ≤
      (earlyFactor * earlyNorm) * (lateFactor * lateNorm) :=
    mul_le_mul hlocalEarly hlocalLate (inv_pos.mpr (hpos q y)).le
      (mul_nonneg hearlyFactor hearlyNorm)
  have hbound : u t x * (u q y)⁻¹ ≤
      earlyFactor * lateFactor * crossoverBound := by
    calc
      u t x * (u q y)⁻¹ ≤
          (earlyFactor * earlyNorm) * (lateFactor * lateNorm) := hpointProduct
      _ = (earlyFactor * lateFactor) * (earlyNorm * lateNorm) := by ring
      _ ≤ (earlyFactor * lateFactor) * crossoverBound :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg hearlyFactor hlateFactor)
  calc
    u t x = (u t x * (u q y)⁻¹) * u q y := by
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt (hpos q y)), mul_one]
    _ ≤ (earlyFactor * lateFactor * crossoverBound) * u q y :=
      mul_le_mul_of_nonneg_right hbound (hpos q y).le
    _ = separatedCylinderHarnackFactor (I := I) (M := M)
          g hdim rho averagingCutoff C p A earlyLower earlyUpper b τ c
            lateLower lateUpper d D B lower upper innerLower innerUpper *
          u q y := by
      rfl

theorem harnack_on_separated_cylinders_of_global_volume_normalization
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho outer averagingCutoff : SmoothScalar g)
    (C : ℝ) (hC : 0 < C)
    (hP : HasLocalizedPoincareAtAverage (I := I) (M := M) g
      outer averagingCutoff C)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : ℝ × M ↦ u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {A α β b c γ δ d D : ℝ}
    (hAα : A < α) (hαβ : α < β) (hβb : β < b) (hbc : b < c)
    (hcγ : c < γ) (hγδ : γ < δ) (hδd : δ < d) (hdD : d < D)
    {p lower upper innerLower innerUpper B : ℝ}
    (hp : 0 < p) (hp_one : p < 1)
    (hlowerUpper : lower < upper) (hupperInner : upper ≤ innerLower)
    (hinner : innerLower < innerUpper)
    (hrhoLevels : ∀ x : M, innerUpper ≤ rho.toFun x)
    (hrho : ∀ x : M,
      g.inner x
          (gradFun (I := I) g rho.toFun x)
          (gradFun (I := I) g rho.toFun x) ≤ B)
    (hB : 0 ≤ B)
    (houter : ∀ x : M, 1 ≤ outer.toFun x)
    (hmass : 0 < cutoffMass (I := I) (M := M) averagingCutoff)
    (hcyl : 0 < (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
      (I := I) (M := M) g).real Set.univ ∧
      (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
        (M := M) g).real Set.univ ≤ 1)
    (hpde : ∀ t ∈ Icc A D, ∀ x : M,
      deriv (fun q ↦ u q x) t =
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x) :
    ∀ t ∈ Icc α β, ∀ x : M, ∀ q ∈ Icc γ δ, ∀ y : M,
      u t x ≤
        separatedCylinderHarnackFactor (I := I) (M := M)
            g hdim rho averagingCutoff C p A α β b ((b + c) / 2) c γ δ d D B
              lower upper innerLower innerUpper *
          u q y := by
  classical
  let τ : ℝ := (b + c) / 2
  have hτb : b < τ := by
    dsimp [τ]
    linarith only [hbc]
  have hτc : τ < c := by
    dsimp [τ]
    linarith only [hbc]
  have hvol_pos : 0 < (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
    (M := M) g).real Set.univ := by
    have hDA : 0 < D - A := by
      linarith only [hAα, hαβ, hβb, hbc, hcγ, hγδ, hδd, hdD]
    exact pos_of_mul_pos_right hcyl.1 (le_of_lt hDA)
  have hvol_nonneg : 0 ≤ (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
    (M := M) g).real Set.univ :=
    le_of_lt hvol_pos
  have hcutoff_one : ∀ (k : ℕ) (x : M),
      (bombieriGiustiSpatialCutoff rho lower upper k).toFun x = 1 := by
    intro k x
    unfold bombieriGiustiSpatialCutoff
    exact spatialCutoffBetween_eq_one_of_outer_le
      (bombieriGiustiDescendingLevel_strictAnti hlowerUpper (by omega)) (by
        calc
          bombieriGiustiDescendingLevel lower upper (2 * k) ≤ upper :=
            bombieriGiustiDescendingLevel_le hlowerUpper _
          _ ≤ innerLower := hupperInner
          _ ≤ rho.toFun x := le_trans (le_of_lt hinner) (hrhoLevels x))
  have hcutoffMass : ∀ (k : ℕ),
      cutoffMass (I := I) (M := M) (bombieriGiustiSpatialCutoff rho lower upper k) =
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
          (M := M) g).real Set.univ := by
    intro k
    unfold cutoffMass
    have hfun : (fun x : M => (bombieriGiustiSpatialCutoff rho lower upper k).toFun x ^ 2) =
        (fun _ : M => (1 : ℝ)) := by
      funext x
      rw [hcutoff_one k x]
      norm_num
    rw [hfun]
    simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one]
  have hcutoffMass_ne : ∀ (k : ℕ),
      cutoffMass (I := I) (M := M) (bombieriGiustiSpatialCutoff rho lower upper k) ≠ 0 := by
    intro k
    rw [hcutoffMass k]
    exact ne_of_gt hvol_pos
  have houter_engine : ∀ (k : ℕ) (x : M),
      (bombieriGiustiSpatialCutoff rho lower upper k).toFun x ^ 2 ≤ outer.toFun x ^ 2 := by
    intro k x
    rw [hcutoff_one k x]
    simpa only [pow_two] using mul_le_mul (houter x) (houter x) zero_le_one
      (le_trans zero_le_one (houter x))
  have hA_increasing : ∀ (k : ℕ),
      A < bombieriGiustiIncreasingLevel b τ k := by
    intro k
    have hinc_ge : b ≤ bombieriGiustiIncreasingLevel b τ k :=
      bombieriGiustiIncreasingLevel_ge hτb k
    linarith only [hinc_ge, hAα, hαβ, hβb]
  have hinc_lt_D : ∀ (k : ℕ), bombieriGiustiIncreasingLevel b τ k < D := by
    intro k
    have hinc : bombieriGiustiIncreasingLevel b τ k < τ :=
      bombieriGiustiIncreasingLevel_lt hτb k
    linarith only [hinc, hτc, hcγ, hγδ, hδd, hdD]
  have hearlyMeasure : ∀ (k : ℕ),
      localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k) A
          (bombieriGiustiIncreasingLevel b τ k) ≠ 0 := by
    intro k
    exact localizedSpacetimeMeasure_ne_zero_of
      (bombieriGiustiSpatialCutoff rho lower upper k) (hA_increasing k) (hcutoffMass_ne k)
  have hearlyMeasure_le_one : ∀ (k : ℕ),
      (localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k) A
          (bombieriGiustiIncreasingLevel b τ k)).real Set.univ ≤ 1 := by
    intro k
    apply localizedSpacetimeMeasure_le_one_of
    · exact le_of_lt (hA_increasing k)
    · have hinc_le_D : bombieriGiustiIncreasingLevel b τ k ≤ D := le_of_lt (hinc_lt_D k)
      have hmul_le : (bombieriGiustiIncreasingLevel b τ k - A) *
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
              (M := M) g).real Set.univ ≤
          (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
            (M := M) g).real Set.univ := by
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right hinc_le_D A) hvol_nonneg
      rw [hcutoffMass k]
      exact le_trans hmul_le hcyl.2
  have hdesc_gt_A : ∀ (k : ℕ), A < bombieriGiustiDescendingLevel τ c k := by
    intro k
    have hdesc_gt : τ < bombieriGiustiDescendingLevel τ c k :=
      bombieriGiustiDescendingLevel_gt hτc k
    linarith only [hdesc_gt, hAα, hαβ, hβb, hτb]
  have hdesc_lt_inc : ∀ (k : ℕ),
      bombieriGiustiDescendingLevel τ c k < bombieriGiustiIncreasingLevel d D k := by
    intro k
    have hdesc_le_c : bombieriGiustiDescendingLevel τ c k ≤ c :=
      bombieriGiustiDescendingLevel_le hτc k
    have hinc_ge_d : d ≤ bombieriGiustiIncreasingLevel d D k :=
      bombieriGiustiIncreasingLevel_ge hdD k
    linarith only [hdesc_le_c, hinc_ge_d, hcγ, hγδ, hδd]
  have hinc_d_lt_D : ∀ (k : ℕ), bombieriGiustiIncreasingLevel d D k < D := by
    intro k
    exact bombieriGiustiIncreasingLevel_lt hdD k
  have hlateMeasure : ∀ (k : ℕ),
      localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k)
          (bombieriGiustiDescendingLevel τ c k)
          (bombieriGiustiIncreasingLevel d D k) ≠ 0 := by
    intro k
    exact localizedSpacetimeMeasure_ne_zero_of
      (bombieriGiustiSpatialCutoff rho lower upper k) (hdesc_lt_inc k) (hcutoffMass_ne k)
  have hlateMeasure_le_one : ∀ (k : ℕ),
      (localizedSpacetimeMeasure (I := I) (M := M)
        (bombieriGiustiSpatialCutoff rho lower upper k)
          (bombieriGiustiDescendingLevel τ c k)
          (bombieriGiustiIncreasingLevel d D k)).real Set.univ ≤ 1 := by
    intro k
    apply localizedSpacetimeMeasure_le_one_of
    · exact le_of_lt (hdesc_lt_inc k)
    · have hlen : bombieriGiustiIncreasingLevel d D k -
      bombieriGiustiDescendingLevel τ c k ≤ D - A := by
        linarith only [hinc_d_lt_D k, hdesc_gt_A k]
      have hmul_le : (bombieriGiustiIncreasingLevel d D k - bombieriGiustiDescendingLevel τ c k) *
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
              (M := M) g).real Set.univ ≤
          (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
            (M := M) g).real Set.univ := by
        exact mul_le_mul_of_nonneg_right hlen hvol_nonneg
      rw [hcutoffMass k]
      exact le_trans hmul_le hcyl.2
  have hcutoff_target_one : ∀ (x : M),
      (bombieriGiustiSpatialCutoff rho innerLower innerUpper 0).toFun x = 1 := by
    intro x
    unfold bombieriGiustiSpatialCutoff
    exact spatialCutoffBetween_eq_one_of_outer_le
      (bombieriGiustiDescendingLevel_strictAnti hinner (by norm_num)) (by
        calc
          bombieriGiustiDescendingLevel innerLower innerUpper 0 ≤ innerUpper := by simp
          _ ≤ rho.toFun x := hrhoLevels x)
  intro t ht x q hq y
  have h := harnack_on_separated_cylinders (I := I) (M := M) g hdim rho outer averagingCutoff
    C hC hP u hu hpos hp hp_one hAα (le_of_lt hαβ) hβb hτb hτc hcγ (le_of_lt hγδ)
    hδd hdD hB hlowerUpper hupperInner hinner hrho hearlyMeasure hearlyMeasure_le_one
    hlateMeasure hlateMeasure_le_one houter_engine hmass (fun t ht x => hpde t ht x)
  exact h t ht x (by rw [hcutoff_target_one x]; norm_num) q hq y
    (by rw [hcutoff_target_one y]; norm_num)

theorem harnack_on_standard_separated_cylinders_of_global_volume_normalization
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (rho outer averagingCutoff : SmoothScalar g)
    (C : ℝ) (hC : 0 < C)
    (hP : HasLocalizedPoincareAtAverage (I := I) (M := M) g
      outer averagingCutoff C)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : ℝ × M ↦ u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {A D : ℝ} (hAD : A < D)
    {B : ℝ} (hB : 0 ≤ B)
    (hrho : ∀ x : M, 1 ≤ rho.toFun x)
    (hrhoGrad : ∀ x : M,
      g.inner x
          (gradFun (I := I) g rho.toFun x)
          (gradFun (I := I) g rho.toFun x) ≤ B)
    (houter : ∀ x : M, 1 ≤ outer.toFun x)
    (hmass : 0 < cutoffMass (I := I) (M := M) averagingCutoff)
    (hcyl : 0 < (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
      (I := I) (M := M) g).real Set.univ ∧
      (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
        (M := M) g).real Set.univ ≤ 1)
    (hpde : ∀ t ∈ Icc A D, ∀ x : M,
      deriv (fun q ↦ u q x) t =
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x) :
    ∀ t ∈ Icc (A + (D - A) / 8) (A + (D - A) / 4), ∀ x : M,
      ∀ q ∈ Icc (A + 3 * (D - A) / 4) (A + 7 * (D - A) / 8), ∀ y : M,
        u t x ≤
          separatedCylinderHarnackFactor (I := I) (M := M)
              g hdim rho averagingCutoff C (1 / 2)
                A (A + (D - A) / 8) (A + (D - A) / 4) (A + 3 * (D - A) / 8)
                ((A + 3 * (D - A) / 8 + (A + 5 * (D - A) / 8)) / 2)
                (A + 5 * (D - A) / 8) (A + 3 * (D - A) / 4) (A + 7 * (D - A) / 8)
                (A + 15 * (D - A) / 16) D B 0 (1 / 4) (1 / 2) 1 *
            u q y := by
  classical
  let α : ℝ := A + (D - A) / 8
  let β : ℝ := A + (D - A) / 4
  let b : ℝ := A + 3 * (D - A) / 8
  let c : ℝ := A + 5 * (D - A) / 8
  let γ : ℝ := A + 3 * (D - A) / 4
  let δ : ℝ := A + 7 * (D - A) / 8
  let d : ℝ := A + 15 * (D - A) / 16
  have hAα : A < α := by
    dsimp [α]
    linarith only [hAD]
  have hαβ : α < β := by
    dsimp [α, β]
    linarith only [hAD]
  have hβb : β < b := by
    dsimp [β, b]
    linarith only [hAD]
  have hbc : b < c := by
    dsimp [b, c]
    linarith only [hAD]
  have hcγ : c < γ := by
    dsimp [c, γ]
    linarith only [hAD]
  have hγδ : γ < δ := by
    dsimp [γ, δ]
    linarith only [hAD]
  have hδd : δ < d := by
    dsimp [δ, d]
    linarith only [hAD]
  have hdD : d < D := by
    dsimp [d]
    linarith only [hAD]
  simpa only [α, β, b, c, γ, δ, d] using
    harnack_on_separated_cylinders_of_global_volume_normalization
      (I := I) (M := M) g hdim rho outer averagingCutoff C hC hP u hu hpos
      (A := A) (α := α) (β := β) (b := b) (c := c) (γ := γ) (δ := δ) (d := d) (D := D)
      (p := (1 / 2 : ℝ)) (lower := (0 : ℝ)) (upper := (1 / 4 : ℝ))
      (innerLower := (1 / 2 : ℝ)) (innerUpper := (1 : ℝ)) (B := B)
      hAα hαβ hβb hbc hcγ hγδ hδd hdD
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < (1 / 4 : ℝ))
      (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
      hrho hrhoGrad hB houter hmass hcyl hpde

theorem harnack_on_standard_separated_cylinders_of_poincare_inequality
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank ℝ E : ℝ))
    (C : ℝ) (hC : 0 < C)
    (hP : HasLocalizedPoincareAtAverage (I := I) (M := M) g
      (SmoothScalar.one g) (SmoothScalar.one g) C)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : ℝ × M ↦ u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {A D : ℝ} (hAD : A < D)
    (hvol : 0 < (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
      (I := I) (M := M) g).real Set.univ ∧
      (D - A) * (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
        (M := M) g).real Set.univ ≤ 1)
    (hpde : ∀ t ∈ Icc A D, ∀ x : M,
      deriv (fun q ↦ u q x) t =
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x) :
    ∀ t ∈ Icc (A + (D - A) / 8) (A + (D - A) / 4), ∀ x : M,
      ∀ q ∈ Icc (A + 3 * (D - A) / 4) (A + 7 * (D - A) / 8), ∀ y : M,
        u t x ≤
          separatedCylinderHarnackFactor (I := I) (M := M)
              g hdim (SmoothScalar.one g) (SmoothScalar.one g) C (1 / 2)
                A (A + (D - A) / 8) (A + (D - A) / 4) (A + 3 * (D - A) / 8)
                ((A + 3 * (D - A) / 8 + (A + 5 * (D - A) / 8)) / 2)
                (A + 5 * (D - A) / 8) (A + 3 * (D - A) / 4) (A + 7 * (D - A) / 8)
                (A + 15 * (D - A) / 16) D 0 0 (1 / 4) (1 / 2) 1 *
            u q y := by
  classical
  have hgrad_one : ∀ x : M, gradFun (I := I) g (SmoothScalar.one g).toFun x = 0 := by
    intro x
    rw [SmoothScalar.one_toFun]
    apply gradFun_eq_zero_of_mfderiv_eq_zero
    exact mfderiv_const
  have hrhoGrad : ∀ x : M,
      g.inner x (gradFun (I := I) g (SmoothScalar.one g).toFun x)
        (gradFun (I := I) g (SmoothScalar.one g).toFun x) ≤ 0 := by
    intro x
    rw [hgrad_one x]
    simp
  have hcutoffMass_one : cutoffMass (I := I) (M := M) (SmoothScalar.one g) =
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I)
        (M := M) g).real Set.univ := by
    simp [cutoffMass, SmoothScalar.one]
  have hmass : 0 < cutoffMass (I := I) (M := M) (SmoothScalar.one g) := by
    rw [hcutoffMass_one]
    have hDA : 0 < D - A := sub_pos.mpr hAD
    exact pos_of_mul_pos_right hvol.1 (le_of_lt hDA)
  exact
    harnack_on_standard_separated_cylinders_of_global_volume_normalization
      (I := I) (M := M) g hdim (SmoothScalar.one g) (SmoothScalar.one g) (SmoothScalar.one g)
      C hC hP u hu hpos (B := (0 : ℝ)) hAD
      (by norm_num : 0 ≤ (0 : ℝ))
      (by intro x; simp) hrhoGrad (by intro x; simp) hmass hvol hpde

end DifferentialGeometry.Analysis.Parabolic.Moser

end

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeSlimComparison
public import DifferentialGeometry.Geometry.Metric.DirectionalComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRawAlignment
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimZeroComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeZeroComparison
public import DifferentialGeometry.Analysis.Order.MonotoneBound
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointProductLifts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open scoped InnerProductSpace
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

local notation "E1" => EuclideanSpace ℝ (Fin 1)

local instance instMetricSpaceNBoundaryPortEdgeZeroComparison {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceNBoundaryPortEdgeZeroComparison {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceCBoundaryPortEdgeZeroComparison {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem zero_meeting_radius_and_scale_bounds
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) {Λz' : ℝ} (hΛz : 20 * Λz' ≤ T) (i : X) {k : X}
    (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty) :
    ∀ x ∈ ball i (20 * Δ * ρ i), (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
      dist k x ≤ 10 * (P.zero.zero k hk).radius ∧ Λz' ≤ (P.zero.zero k hk).radius / ρ x := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hT0 : 0 < T := by linarith only [hΔ, hT]
  have hsmall : 2 * (20 * Δ / T) + 2 * (20 * Δ * Λ) ≤ 1 / 40 := by
    have hq : 20 * Δ / T ≤ 1 / 80000000 := by
      rw [div_le_iff₀ hT0]
      linarith only [hT]
    have hΛ1 : 20 * Δ * Λ ≤ 1 / 5000000000 := by linarith only [hLΛ]
    linarith only [hq, hΛ1]
  exact zero_meeting_shell_inputs P hΛ he hT0 i (by positivity) hsmall hΛz hk hmeet

theorem raw_alignment_zero {Δ ν E : ℝ} (hΔ : 1 ≤ Δ) (hν : 0 < ν) (hν1 : ν < 1 / 1000000)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        ∀ i ∈ P.edgeB.centres, ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (600 * Δ * ρ i),
            |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeRawCoord P.toLocalChartFamilyWithEdgeFamilyOn i x| < E := by
  set H : ℝ := 600 * Δ with hH
  set τz : ℝ := min (E / 100) (1 / (2 * (H + 1))) with hτz
  obtain ⟨hτ0, hτ1, ha0, ha, ha2, hτE, hHτ⟩ :=
    zero_alignment_parameters (by rw [hH]; linarith only [hΔ]) hE hτz
  obtain ⟨σ, η, hσ, hσ1, hη, hsupp⟩ :=
    exists_coisometry_of_no_splitting (k := 1) le_rfl (by norm_num) hτ0 hτ1 hν (by linarith only [hν1]) ha0 ha ha2
  have hH1 : 0 < 1 / (2 * (H + 1)) := by positivity
  refine ⟨σ⁻¹, min η (min (σ / 3) (min (1 / (2 * (H + 1))) (1 / 10000000))), inv_pos.mpr hσ,
    lt_min hη (lt_min (by positivity) (lt_min hH1 (by norm_num))), ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P
    hb hs hβ1 hLc hΛ hLΛ he hT i hi k hk hmeet
  have hri := hρ i
  have hbσ : 3 * b ≤ σ := by
    have := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have hbH0 : b ≤ 1 / (2 * (H + 1)) :=
    hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbH : b * (2 * (H + 1)) ≤ 1 := by
    rw [le_div_iff₀ (by linarith only [hH, hΔ])] at hbH0
    exact hbH0
  have hb6 : b < 1 / 1000000 := by
    have := hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [this]
  have hβη : β 1 ≤ η := hβ1.trans (min_le_left _ _)
  have hii : i ∈ ball i (20 * Δ * ρ i) := mem_ball_self (by have := hρ i; positivity)
  obtain ⟨h1, h2, -⟩ := zero_meeting_radius_and_scale_bounds P hΛ hΔ hLΛ he hT
    (Λz' := 0) (by linarith only [hΔ, hT]) i hk hmeet i hii
  have hno : ¬ @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i 2 ν :=
    @DifferentialGeometry.Geometry.Metric.Approximation.not_hasEuclideanSplitting_two_of_isEdgePoint.{0, 0, 0} X
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i Δ b s ν (P.edgeB.strong i hi) hb6 hs hν1
  obtain ⟨Y, mY, q, f, hf⟩ := exists_edgeRawCoord P.toLocalChartFamilyWithEdgeFamilyOn hi
  let ψ := @KleinerLottApprox.mapTargetIsometryAt X (WithLp 2 (ℝ × Y)) (WithLp 2 (E1 × Y))
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ i (WithLp.toLp 2 ((0 : ℝ), q)) b f
    (realProdIso Y) (WithLp.toLp 2 ((0 : E1), q)) (realProdIso_zero q)
  obtain ⟨A₀, hA₀, hal⟩ := hsupp X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hLc hβη i k
    (P.toLocalChartFamilyWithEdgeFamilyOn.edgeB_centre_mem_U₁ (by linarith only [hΔ]) hi) hk h1 h2 hno Y q hbσ ψ
  obtain ⟨a₀, ha₀, hlin⟩ := coisometry_fin_one A₀ hA₀
  refine ⟨a₀, ha₀, fun x hx => ?_⟩
  have hxR : (ρ i)⁻¹ * dist x i < H := by
    rw [inv_mul_lt_iff₀ hri]
    have : dist x i < 600 * Δ * ρ i := hx
    rw [hH]
    linarith only [this]
  have hui := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.abs_fst_le_of_rescale hri f (by rw [hH]; linarith only [hΔ]) hbH hxR
  rw [hf x] at hui
  have hψx : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ b
      ψ x).fst = realFinOneIso (edgeRawCoord P.toLocalChartFamilyWithEdgeFamilyOn i x) := by
    rw [← hf x]
    rfl
  have hnorm : ‖(@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ b
      ψ x).fst‖ ≤ H + 1 := by
    rw [hψx, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    exact hui
  have hmain := hal x (hxR.trans hHτ) hnorm
  rw [hψx, hlin, toLp_const_eq_realFinOneIso, ← map_sub, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs] at hmain
  exact hmain.trans_lt hτE

theorem edgeRaw_eq_egpRaw {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) (j x : X) :
    edgeGraphCoordinate L.edgeB j x = edgeRawCoord L j x := by
  by_cases hj : j ∈ L.edgeB.centres
  · rw [edgeGraphCoordinate_eq_edgeGraphChartCoordinate L.edgeB hj]
    unfold edgeRawCoord
    rw [dite_eq_left hj]
    rfl
  · unfold edgeGraphCoordinate edgeRawCoord
    rw [dite_eq_right hj, dite_eq_right hj]
    rfl

theorem exists_signed_radial_alignment {Δ ν E : ℝ} (hΔ : 1 ≤ Δ) (hν : 0 < ν)
    (hν1 : ν < 1 / 1000000) (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        ∀ i ∈ P.edgeB.centres, ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (600 * Δ * ρ i),
            |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x| < E := by
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ := raw_alignment_zero hΔ hν hν1 hE
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P
    hb hs hβ1 hLmax hΛ hLΛ he hT i hi k hk hmeet
  obtain ⟨a₀, ha₀, hal⟩ := h X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs hβ1 hLmax hΛ hLΛ he hT i hi k hk hmeet
  refine ⟨a₀, ha₀, fun x hx => ?_⟩
  rw [edgeRaw_eq_egpRaw]
  exact hal x hx

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

private theorem rescale_unit_factor (r d : ℝ) (hr : r ≠ 0) (hd : d ≠ 0) :
    r⁻¹ ^ 2 * ((r / d) ^ 2 * d ^ 2) = 1 := by
  field_simp [hr, hd]

private theorem rescale_length_inverse (r d : ℝ) (hr : r ≠ 0) (hd : d ≠ 0) :
    r / d = (r⁻¹ * d)⁻¹ := by
  field_simp [hr, hd]

private theorem rescale_radius_factor (R r d z : ℝ) (hr : r ≠ 0) (hd : d ≠ 0) :
    R / r * (r / d * z) = R / d * z := by
  field_simp [hr, hd]

private theorem radial_alignment_increment (c a dx dy di ux uy : ℝ) :
    c * (dy - dx) - a * (uy - ux) =
      (c * (dy - di) - a * uy) - (c * (dx - di) - a * ux) := by
  ring

private theorem rescale_unit_product (r d : ℝ) (hr : r ≠ 0) (hd : d ≠ 0) :
    r / d * (r⁻¹ * d) = 1 := by
  field_simp [hr, hd]

private theorem rescale_radius_cancel (R r c z : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) :
    R / r * (c * R⁻¹ * z) = c * (r⁻¹ * z) := by
  field_simp [hR, hr]

private theorem rescale_radial_increment (R r dy dx uy ux : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) :
    R / r * (dy - dx) - r⁻¹ * (uy - ux) =
      R / r * ((dy - R⁻¹ * uy) - (dx - R⁻¹ * ux)) := by
  field_simp [hR, hr]; ring

private theorem rescale_error_factor (R r c z : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) :
    c * (r⁻¹ * z) = R / r * (c * (R⁻¹ * z)) := by
  field_simp [hR, hr]

theorem EdgeFamilyOn.test_phys (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {j : X} (hj : j ∈ F.centres) {x y : X} (hx : x ∈ ball j (100 * Δ * ρ j))
    (hy : y ∈ ball j (1000 * Δ * ρ j)) (hxy : 100 * Δ * ρ j < dist x y)
    {v : TangentSpace 𝓘(ℝ, E3) x} (hvv : g.inner x v v = dist x y ^ 2)
    (hgeo : let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : CompleteSpace X :=
        (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      ∀ c t : ℝ, c * t = 1 → intrinsicGeodesic gR hnR x (c • v) t = y) :
    |mvfderiv 𝓘(ℝ, E3) (F.coord j) x v - (edgeGraphCoordinate F j y - edgeGraphCoordinate F j x)| <
      σc * ((ρ j)⁻¹ * dist x y) := by
  have hr := hρ j
  have hd : 0 < dist x y := (pos_of_mem_ball hx).trans hxy
  set r := (ρ j)⁻¹ * dist x y with hrdef
  have hrpos : 0 < r := by
    rw [hrdef]
    exact mul_pos (inv_pos.mpr hr) hd
  have hct : ρ j / dist x y * r = 1 := by
    rw [hrdef]
    exact rescale_unit_product _ _ hr.ne' hd.ne'
  have hcr : ρ j / dist x y = r⁻¹ := by
    rw [hrdef]
    exact rescale_length_inverse _ _ hr.ne' hd.ne'
  have hw1 : (ρ j)⁻¹ ^ 2 * g.inner x ((ρ j / dist x y) • v) ((ρ j / dist x y) • v) = 1 := by
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv]
    exact rescale_unit_factor _ _ hr.ne' hd.ne'
  have hsm : mvfderiv 𝓘(ℝ, E3) (F.coord j) x ((ρ j / dist x y) • v) =
      r⁻¹ * mvfderiv 𝓘(ℝ, E3) (F.coord j) x v := by
    rw [(mvfderiv 𝓘(ℝ, E3) (F.coord j) x).map_smul, smul_eq_mul, hcr]
  have hmain := F.test_at_scale hj (hρ j) hx hy hxy ((ρ j / dist x y) • v) hw1
    (hgeo _ _ hct)
  have hmain' : |mvfderiv 𝓘(ℝ, E3) (F.coord j) x ((ρ j / dist x y) • v) -
      (edgeGraphCoordinate F j y - edgeGraphCoordinate F j x) / r| < σc := by
    simpa only [div_self hr.ne', one_mul, ← hrdef] using hmain
  rw [hsm] at hmain'
  exact DifferentialGeometry.Analysis.Order.abs_sub_lt_of_inv_mul_sub_div_lt hrpos hmain'

theorem zero_edge_saturation_of_meeting_ball
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {E a₀ : ℝ} (hΔ : 1 ≤ Δ) (hζ0 : 0 < ζ) (hζL : ζ ≤ 1 / (1000 * (1000000 * Δ)))
    (hbL : b ≤ 1 / (1000 * (1000000 * Δ))) {i : X} (hi : i ∈ P.edgeB.centres)
    {k : X} (hk : k ∈ P.zero.centres) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    (hal : ∀ x ∈ ball i (600 * Δ * ρ i),
      |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x| < E)
    {x : X} (hx : x ∈ ball i (20 * Δ * ρ i))
    (h1 : (P.zero.zero k hk).radius / 10 ≤ dist k x)
    (h2 : dist k x ≤ 10 * (P.zero.zero k hk).radius)
    (hΛz : Λz ≤ (P.zero.zero k hk).radius / ρ x)
    (hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x)
    (hρx1 : 99 / 100 * ρ i < ρ x) (hρx2 : ρ x < 101 / 100 * ρ i) :
    0 < b ∧ 0 ≤ E ∧ 0 < σc ∧ ∃ v : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x v v = 1 ∧
      1 - (ζ + (3 * (7 * b / 4) + 2 * E) / (400 * Δ - 4 * b)) ≤
        (P.zero.zero k hk).radius / ρ i * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x v ∧
      1 - (σc + (3 * (7 * b / 4) + 2 * E) / (400 * Δ - 4 * b)) ≤
        a₀ * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x v := by
  let D₀ := mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x
  let Dᵢ := mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hri := hρ i
  have hrx := hρ x
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hal i (mem_ball_self (by positivity))).le
  obtain ⟨_hZlip, hZtest⟩ := P.zero_adapted_phys hk h1 h2 hΛz hdiff
  obtain ⟨Bi, mBi, qi, ψ, hψx⟩ := exists_kleinerLottApprox_edgeGraphCoordinate P.edgeB hi
  have hb0 : 0 < b := @KleinerLottApprox.error_pos X (WithLp 2 (ℝ × Bi))
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ b ψ
  have hbinv : 1000 * (1000000 * Δ) ≤ b⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb0]
    simpa only [one_div] using hbL
  have hbΔ : b * (1000 * (1000000 * Δ)) ≤ 1 := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 1000)
      (mul_pos (by norm_num : (0 : ℝ) < 1000000) hΔ0))] at hbL
    exact hbL
  have hbb : b ≤ b * Δ := le_mul_of_one_le_right hb0.le hΔ
  have hb1 : 5 * b ≤ Δ := by linarith only [hbΔ, hbb, hΔ]
  have hxiR : (ρ i)⁻¹ * dist x i < 20 * Δ := inv_mul_dist_lt_of_mem_ball hri hx
  have habs : |a₀| = 1 := by rcases ha₀ with rfl | rfl <;> simp
  have h400 : |400 * Δ * a₀| = 400 * Δ := by
    rw [abs_mul, habs, mul_one, abs_of_pos (by positivity)]
  obtain ⟨y, hyR, hyu, hyd⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_offset_lift X Bi
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) mBi i qi b ψ x (400 * Δ * a₀) (by
      change |400 * Δ * a₀| + 2 * ((ρ i)⁻¹ * dist x i) + 5 * b < b⁻¹
      rw [h400]
      linarith only [hbinv, hxiR, hb1, hΔ0])
  change (ρ i)⁻¹ * dist y i < |400 * Δ * a₀| + 2 * ((ρ i)⁻¹ * dist x i) + 5 * b at hyR
  change abs ((ρ i)⁻¹ * dist x y - |400 * Δ * a₀|) < 3 * b at hyd
  rw [hψx, hψx] at hyu
  rw [h400] at hyR hyd
  obtain ⟨d, hd⟩ : ∃ d, d = dist x y := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (ρ i)⁻¹ * d := ⟨_, rfl⟩
  have hr1 : 400 * Δ - 3 * b < r := by rw [hr, hd]; linarith only [(abs_lt.mp hyd).1]
  have hr2 : r < 400 * Δ + 3 * b := by rw [hr, hd]; linarith only [(abs_lt.mp hyd).2]
  have hdeq : d = ρ i * r := by
    rw [hr, ← mul_assoc, mul_inv_cancel₀ hri.ne', one_mul]
  have hA : 400 * Δ - 2 * b < a₀ * (edgeGraphCoordinate P.edgeB i y - edgeGraphCoordinate P.edgeB i x) := by
    have h := abs_lt.mp hyu
    rcases ha₀ with rfl | rfl
    · linarith only [h.1]
    · linarith only [h.2]
  obtain ⟨hD, hD1, hD2, hV⟩ := zero_lift_arith hb0 hb1 hr1 hr2 hA
  have hyiR : (ρ i)⁻¹ * dist y i < 441 * Δ := by linarith only [hyR, hxiR, hb1]
  have hyi : dist y i < 441 * Δ * ρ i := by
    rw [inv_mul_lt_iff₀ hri] at hyiR
    linarith only [hyiR]
  have hΔρi : 0 < Δ * ρ i := mul_pos hΔ0 hri
  have hxi : dist x i < 20 * Δ * ρ i := hx
  have hx100 : x ∈ ball i (100 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  have hx600 : x ∈ ball i (600 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  have hy1000 : y ∈ ball i (1000 * Δ * ρ i) := mem_ball.mpr (by linarith only [hyi, hΔρi])
  have hy600 : y ∈ ball i (600 * Δ * ρ i) := mem_ball.mpr (by linarith only [hyi, hΔρi])
  have hrd : 399 * Δ < r := by linarith only [hr1, hb1, hΔ0]
  have hρΔ : ρ i ≤ Δ * ρ i := le_mul_of_one_le_left hri.le hΔ
  have hd399 : 399 * Δ * ρ i < d := by
    rw [hdeq]
    have h := mul_lt_mul_of_pos_left hrd hri
    linarith only [h]
  have hsep : 100 * Δ * ρ i < dist x y := by rw [← hd]; linarith only [hd399, hΔρi]
  obtain ⟨v, hvv, hgeo⟩ := exists_rescaled_minimizing_geodesic g hmetric x y
  have Ti := P.edgeB.test_phys hi hx100 hy1000 hsep hvv (hgeo (ρ i) hri)
  rw [← hd, ← hr] at Ti
  have hσc0 : 0 < σc := by
    have h0 := (abs_nonneg _).trans_lt Ti
    have hr0 : 0 < r := by linarith only [hrd, hΔ0]
    exact pos_of_mul_pos_left h0 hr0.le
  have hρd : ρ x < dist x y := by
    rw [← hd]
    linarith only [hρx2, hd399, hρΔ, hri]
  have hζinv : 1000 * (1000000 * Δ) ≤ ζ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hζ0]
    simpa only [one_div] using hζL
  have hdζ : dist x y < ζ⁻¹ * ρ x := by
    rw [← hd, hdeq]
    have h1' : ρ i * r < ρ i * (401 * Δ) := mul_lt_mul_of_pos_left (by linarith only [hr2, hb1, hΔ0]) hri
    have h2' : (1000 * (1000000 * Δ)) * (99 / 100 * ρ i) ≤ ζ⁻¹ * ρ x :=
      mul_le_mul hζinv hρx1.le (by positivity) (by positivity)
    linarith only [h1', h2', hΔρi]
  have Tz := hZtest y hρd hdζ v hvv hgeo
  rw [← hd] at Tz
  clear hZtest hgeo
  have hinc : |(ρ i)⁻¹ * (dist k y - dist k x) -
      a₀ * (edgeGraphCoordinate P.edgeB i y - edgeGraphCoordinate P.edgeB i x)| < 2 * E := by
    have he : (ρ i)⁻¹ * (dist k y - dist k x) - a₀ * (edgeGraphCoordinate P.edgeB i y - edgeGraphCoordinate P.edgeB i x) =
        ((ρ i)⁻¹ * (dist k y - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i y) -
          ((ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x) :=
      radial_alignment_increment _ _ _ _ _ _ _
    rw [he]
    calc _ ≤ |(ρ i)⁻¹ * (dist k y - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i y| +
          |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x| := abs_sub _ _
      _ < E + E := add_lt_add (hal y hy600) (hal x hx600)
      _ = 2 * E := by ring
  have hl0 := lower_zero hri hD hD1 hD2 hdeq Tz hinc hV
  have hli := lower_i ha₀ hD hD1 hD2 hE0 Ti hV
  have hd0 : 0 < d := by linarith only [hd399, hΔρi]
  refine ⟨hb0, hE0, hσc0, (ρ i / d) • v, ?_, ?_, ?_⟩
  · rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv, ← hd]
    exact rescale_unit_factor _ _ hri.ne' hd0.ne'
  · rw [(D₀).map_smul, smul_eq_mul]
    have he : (P.zero.zero k hk).radius / ρ i *
        (ρ i / d * D₀ v) =
        (P.zero.zero k hk).radius / d * D₀ v := by
      exact rescale_radius_factor _ _ _ _ hri.ne' hd0.ne'
    rw [he]
    exact hl0
  · rw [(Dᵢ).map_smul, smul_eq_mul]
    have hcr : ρ i / d = r⁻¹ := by
      rw [hr]
      exact rescale_length_inverse _ _ hri.ne' hd0.ne'
    rw [hcr]
    exact hli

theorem zero_edge_derivative_close_of_meeting_ball
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {θ E a₀ : ℝ} (hΔ : 1 ≤ Δ) (hθ : 0 < θ) (hθ1 : θ < 1) (hE : E ≤ θ ^ 2 / 10 ^ 8)
    (hσc : σc ≤ θ ^ 2 / 10 ^ 8) (hζ0 : 0 < ζ) (hζθ : ζ ≤ θ ^ 2 / 10 ^ 8)
    (hζL : ζ ≤ 1 / (1000 * (1000000 * Δ))) (hbθ : b ≤ θ ^ 2 / 10 ^ 8)
    (hbL : b ≤ 1 / (1000 * (1000000 * Δ))) {i : X} (hi : i ∈ P.edgeB.centres)
    {k : X} (hk : k ∈ P.zero.centres) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    (hal : ∀ x ∈ ball i (600 * Δ * ρ i),
      |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x| < E)
    {x : X} (hx : x ∈ ball i (20 * Δ * ρ i))
    (h1 : (P.zero.zero k hk).radius / 10 ≤ dist k x)
    (h2 : dist k x ≤ 10 * (P.zero.zero k hk).radius)
    (hΛz : Λz ≤ (P.zero.zero k hk).radius / ρ x)
    (hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x)
    (hρx1 : 99 / 100 * ρ i < ρ x) (hρx2 : ρ x < 101 / 100 * ρ i) :
    ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
      |(P.zero.zero k hk).radius / ρ i * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
        a₀ * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| < θ := by
  intro w hw
  obtain ⟨hb0, hE0, hσc0, v, hv, hf, hh⟩ :=
    zero_edge_saturation_of_meeting_ball P hΔ hζ0 hζL hbL hi hk ha₀ hal hx h1 h2 hΛz hdiff hρx1 hρx2
  have hri := hρ i
  have hrx := hρ x
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hbΔ : b * (1000 * (1000000 * Δ)) ≤ 1 := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 1000)
      (mul_pos (by norm_num : (0 : ℝ) < 1000000) hΔ0))] at hbL
    exact hbL
  have hb5 : 5 * b ≤ Δ := by
    have hbb : b ≤ b * Δ := le_mul_of_one_le_right hb0.le hΔ
    linarith only [hbΔ, hbb, hΔ]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = (3 * (7 * b / 4) + 2 * E) / (400 * Δ - 4 * b) := ⟨_, rfl⟩
  rw [← hFdef] at hf hh
  have hF0 : 0 ≤ F := by
    rw [hFdef]
    exact div_nonneg (by linarith only [hb0, hE0]) (by linarith only [hΔ, hb5])
  have hFθ : F ≤ 9 * (θ ^ 2 / 10 ^ 8) := by
    rw [hFdef]
    exact zero_frac_budget hΔ hb5 hb0.le hbθ hE
  obtain ⟨εs, hεs⟩ : ∃ e : ℝ, e = σc + ζ + F := ⟨_, rfl⟩
  have hεs0 : 0 ≤ εs := by rw [hεs]; linarith only [hσc0, hζ0, hF0]
  have hεθ : εs < θ ^ 2 / 10 ^ 6 := by
    rw [hεs]
    exact slim_eps_budget hθ hσc hζθ hFθ
  have hxi : dist x i < 20 * Δ * ρ i := hx
  have hΔρi : 0 < Δ * ρ i := mul_pos hΔ0 hri
  have hx100 : x ∈ ball i (100 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  obtain ⟨hZlip, -⟩ := P.zero_adapted_phys hk h1 h2 hΛz hdiff
  have hR0 : 0 < (P.zero.zero k hk).radius := (P.zero.zero k hk).radius_pos
  have hs0 : 0 < (P.zero.zero k hk).radius / ρ i := div_pos hR0 hri
  have hD0 : ∀ z : TangentSpace 𝓘(ℝ, E3) x,
      |(((P.zero.zero k hk).radius / ρ i) • mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x) z| ≤
        (1 + εs) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x z z) := by
    intro z
    have hlip' : ∀ a ∈ ball x (ρ x), ∀ b ∈ ball x (ρ x),
        |(P.zero.zero k hk).radial a - (P.zero.zero k hk).radial b| ≤
          (1 + ζ) * (P.zero.zero k hk).radius⁻¹ * dist a b := hZlip
    have hb := Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric isOpen_ball (mem_ball_self hrx)
      hdiff hlip' z
    have hg0 := Real.sqrt_nonneg (g.inner x z z)
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs0, DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul hri]
    have hk' : (P.zero.zero k hk).radius / ρ i *
        ((1 + ζ) * (P.zero.zero k hk).radius⁻¹ * Real.sqrt (g.inner x z z)) =
        (1 + ζ) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) :=
      rescale_radius_cancel _ _ _ _ hR0.ne' hri.ne'
    calc (P.zero.zero k hk).radius / ρ i *
          |mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x z|
        ≤ (P.zero.zero k hk).radius / ρ i *
          ((1 + ζ) * (P.zero.zero k hk).radius⁻¹ * Real.sqrt (g.inner x z z)) :=
          mul_le_mul_of_nonneg_left hb hs0.le
      _ = (1 + ζ) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) := hk'
      _ ≤ (1 + εs) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hεs, hσc0, hF0])
            (mul_nonneg (inv_pos.mpr hri).le (Real.sqrt_nonneg _))
  have hDi : ∀ z : TangentSpace 𝓘(ℝ, E3) x,
      |(a₀ • mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x) z| ≤
        (1 + εs) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x z z) := by
    intro z
    have habs : |a₀| = 1 := by rcases ha₀ with rfl | rfl <;> simp
    rw [smul_apply, smul_eq_mul, abs_mul, habs, one_mul]
    have h := P.edgeB.abs_deriv_le (i := i) (by linarith only [hσc0]) hi hx100 z
    rw [div_self hri.ne', one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hεs, hζ0, hF0])
      (Real.sqrt_nonneg _))
  have hsat := DifferentialGeometry.Geometry.Metric.abs_sub_le_of_common_unit_metric g x (c := (ρ i)⁻¹ ^ 2)
    (pow_pos (inv_pos.mpr hri) 2)
    (((P.zero.zero k hk).radius / ρ i) • mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x)
    (a₀ • mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x) hεs0 hD0 hDi v hv
    (by rw [smul_apply, smul_eq_mul]; linarith only [hf, hεs, hσc0])
    (by rw [smul_apply, smul_eq_mul]; linarith only [hh, hεs, hζ0]) w hw
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hsat
  exact hsat.trans_lt (riesz_budget hεs0 hθ hθ1 hεθ)

theorem zero_edge_value_close_of_meeting_ball
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.edgeB.centres) {k : X} (hk : k ∈ P.zero.centres) {a₀ E : ℝ}
    (ha₀ : a₀ = 1 ∨ a₀ = -1)
    (hal : ∀ x ∈ ball i (600 * Δ * ρ i),
      |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x| < E)
    (hΔ : 0 < Δ) {x : X} (hx : x ∈ ball i (20 * Δ * ρ i)) :
    |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
        (a₀ * P.edgeB.coord i x +
          (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| <
      εr * ((ρ i)⁻¹ * dist x i) + E + μ * Δ := by
  have hri := hρ i
  have hR := (P.zero.zero k hk).radius_pos
  obtain ⟨-, -, -, -, hdl, -⟩ := (P.zero.zero k hk).radial_spec
  have hd1 := hdl x i
  rw [@Metric.infDist_singleton X (mX.rescale (P.zero.zero k hk).radius⁻¹
      (inv_pos.mpr (P.zero.zero k hk).radius_pos)).toPseudoMetricSpace x,
    @Metric.infDist_singleton X (mX.rescale (P.zero.zero k hk).radius⁻¹
      (inv_pos.mpr (P.zero.zero k hk).radius_pos)).toPseudoMetricSpace i] at hd1
  have hd2 : |((P.zero.zero k hk).radial x -
      (P.zero.zero k hk).radius⁻¹ * dist x (P.zero.zero k hk).center) -
      ((P.zero.zero k hk).radial i -
      (P.zero.zero k hk).radius⁻¹ * dist i (P.zero.zero k hk).center)| ≤
      εr * ((P.zero.zero k hk).radius⁻¹ * dist x i) := hd1
  rw [P.zero.zero_center k hk, dist_comm x k, dist_comm i k] at hd2
  have hxi : dist x i < 20 * Δ * ρ i := hx
  have hΔρi : 0 < Δ * ρ i := mul_pos hΔ hri
  have hx600 : x ∈ ball i (600 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  have hx100 : x ∈ ball i (100 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  have h2 := hal x hx600
  have h3 := P.edgeB.value hi hx100
  have haabs : |a₀| = 1 := by rcases ha₀ with rfl | rfl <;> norm_num
  obtain ⟨R, hRe⟩ : ∃ R, (P.zero.zero k hk).radius = R := ⟨_, rfl⟩
  obtain ⟨η, hηe⟩ : ∃ η, (P.zero.zero k hk).radial = η := ⟨_, rfl⟩
  rw [hRe, hηe] at hd2 ⊢
  rw [hRe] at hR
  have hA : |R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i)| ≤
      εr * ((ρ i)⁻¹ * dist x i) := by
    have he : R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i) =
        R / ρ i * ((η x - R⁻¹ * dist k x) - (η i - R⁻¹ * dist k i)) :=
      rescale_radial_increment _ _ _ _ _ _ hR.ne' hri.ne'
    have he2 : εr * ((ρ i)⁻¹ * dist x i) = R / ρ i * (εr * (R⁻¹ * dist x i)) :=
      rescale_error_factor _ _ _ _ hR.ne' hri.ne'
    rw [he, he2, abs_mul, abs_of_pos (div_pos hR hri)]
    exact mul_le_mul_of_nonneg_left hd2 (div_pos hR hri).le
  have hC : |a₀ * edgeGraphCoordinate P.edgeB i x - a₀ * P.edgeB.coord i x| < μ * Δ := by
    rw [← mul_sub, abs_mul, haabs, one_mul, abs_sub_comm]
    exact h3
  have he : R / ρ i * η x - (a₀ * P.edgeB.coord i x + R / ρ i * η i) =
      (R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i)) +
        ((ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x) +
        (a₀ * edgeGraphCoordinate P.edgeB i x - a₀ * P.edgeB.coord i x) := by ring
  rw [he]
  calc _ ≤ |R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i)| +
        |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x| +
        |a₀ * edgeGraphCoordinate P.edgeB i x - a₀ * P.edgeB.coord i x| := abs_add_three _ _ _
    _ < εr * ((ρ i)⁻¹ * dist x i) + E + μ * Δ := by
        have := add_lt_add_of_le_of_lt hA h2
        linarith only [this, hC]

section Row

theorem zero_block_comparison {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        σc ≤ θ ^ 2 / 10 ^ 8 → μ * Δ < θ / 100 → 0 < ζ → ζ ≤ θ ^ 2 / 10 ^ 8 →
        ζ ≤ 1 / (1000 * (1000000 * Δ)) → εr < θ / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edgeB.centres, ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
            |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
                (a₀ * P.edgeB.coord i x +
                  (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                |(P.zero.zero k hk).radius / ρ i *
                    mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
                  a₀ * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| < θ := by
  have hE : (0 : ℝ) < θ ^ 2 / 10 ^ 8 := by positivity
  obtain ⟨Lc, η₃, hLc, hη₃, h3⟩ := exists_signed_radial_alignment hΔ hβ₂ hβ₂1 hE
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  refine ⟨Lc, min η₃ (min (θ ^ 2 / 10 ^ 8) (1 / (1000 * (1000000 * Δ)))), hLc,
    lt_min hη₃ (lt_min hE (by positivity)), ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs
    hβ1 hLmax hΛ hLΛ he hT hTz hσc hμΔ hζ0 hζθ hζL hεr i hi k hk hmeet
  obtain ⟨a₀, ha₀, hal⟩ := h3 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P (hb.trans (min_le_left _ _)) hs (hβ1.trans (min_le_left _ _)) hLmax hΛ hLΛ he hT i hi
    k hk hmeet
  have hbθ : b ≤ θ ^ 2 / 10 ^ 8 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbL : b ≤ 1 / (1000 * (1000000 * Δ)) :=
    hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hri := hρ i
  have hT0 : 0 < T :=
    lt_of_lt_of_le (show (0 : ℝ) < 1600 * (1000000 * Δ) by positivity) hT
  have hsmall : 2 * (20 * Δ / T) + 2 * (20 * Δ * Λ) ≤ 1 / 40 := by
    have h1 : 20 * Δ / T ≤ 1 / 80000 := by
      rw [div_le_iff₀ hT0]
      linarith only [hT, hΔ]
    have h2 : 20 * Δ * Λ ≤ 1 / 5000000 := by linarith only [hLΛ]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))).trans (by norm_num)
  obtain ⟨-, hcl⟩ := zero_centres_unique_and_shell_of_meeting_ball P hΛ he hT0 i
    (mul_pos (by norm_num : (0 : ℝ) < 20) hΔ0) hsmall
  obtain ⟨hball, O, hO, hDO, hsmooth⟩ := hcl k hk hmeet
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := P.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  refine ⟨a₀, ha₀, fun x hx => ⟨?_, ?_⟩⟩
  · have hv := zero_edge_value_close_of_meeting_ball P hi hk ha₀ hal hΔ0 hx
    have hxi : dist x i < 20 * Δ * ρ i := hx
    have ht0 : 0 ≤ (ρ i)⁻¹ * dist x i := mul_nonneg (inv_pos.mpr hri).le dist_nonneg
    have ht : (ρ i)⁻¹ * dist x i < 1000000 * Δ :=
      (inv_mul_dist_lt_of_mem_ball hri hx).trans
        (mul_lt_mul_of_pos_right (by norm_num : (20 : ℝ) < 1000000) hΔ0)
    have hEθ : θ ^ 2 / 10 ^ 8 < θ / 100 := by
      have hsq : θ ^ 2 < θ := by
        have h := mul_lt_mul_of_pos_left hθ1 hθ
        rw [mul_one] at h
        rw [pow_two]
        exact h
      linarith only [hsq, hθ]
    exact hv.trans (zero_budget hθ (by positivity) ht0 ht hεr hEθ hμΔ)
  · obtain ⟨h31, h32, h33, h34, h35⟩ := hball x hx
    have hΛz : Λz ≤ (P.zero.zero k hk).radius / ρ x :=
      (show Λz ≤ T / 20 by linarith only [hTz]).trans h35
    have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x :=
      ((hsmooth.contMDiffAt (hO.mem_nhds (hDO hx))).mdifferentiableAt (by simp))
    have hlip : |ρ x - ρ i| ≤ Λ * dist x i := by
      have h := hρL.dist_le_mul x i
      rw [Real.dist_eq, hc] at h
      exact h
    have hxi : dist x i < 95 / 100 * (1000000 * Δ) * ρ i := by
      have : dist x i < 20 * Δ * ρ i := hx
      have hΔρi : 0 < Δ * ρ i := mul_pos hΔ0 hri
      linarith only [this, hΔρi]
    obtain ⟨hρx1, hρx2⟩ := rho_ratio hri hΛ hlip hxi hLΛ
    exact zero_edge_derivative_close_of_meeting_ball P hΔ hθ hθ1 le_rfl hσc hζ0 hζθ hζL hbθ hbL hi hk ha₀ hal hx
      h33 h34 hΛz hdiff hρx1 hρx2

end Row

theorem raw_alignment {Δ β₂ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → ∀ i ∈ P.edgeB.centres,
          (∀ j ∈ edgeComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * edgeGraphCoordinate P.edgeB j x - a * edgeGraphCoordinate P.edgeB i x -
                ρ j / ρ i * edgeGraphCoordinate P.edgeB j i| < E) ∧
          (∀ j ∈ slimComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * slimRaw P.slim j x - a * edgeGraphCoordinate P.edgeB i x -
                ρ j / ρ i * slimRaw P.slim j i| < E) ∧
          ∀ k (hk : k ∈ P.zero.centres),
            (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
              ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
            ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (600 * Δ * ρ i),
              |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeGraphCoordinate P.edgeB i x| < E := by
  obtain ⟨L₁, η₁, hL₁, hη₁, h1⟩ := raw_alignment_edge hΔ hβ₂ hβ₂1 hE
  obtain ⟨L₂, η₂, hL₂, hη₂, h2⟩ := exists_signed_radial_alignment hΔ hβ₂ hβ₂1 hE
  refine ⟨max L₁ L₂, min η₁ η₂, lt_max_of_lt_left hL₁, lt_min hη₁ hη₂, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs
    hβ1 hLmax hΛ hLΛ hμ hτ he hT i hi
  obtain ⟨he', hsl⟩ := h1 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂
    P.toLocalChartFamilyWithEdgeFamilyOn (hb.trans (min_le_left _ _)) hs (hβ1.trans (min_le_left _ _))
    ((le_max_left _ _).trans hLmax) hΛ hLΛ hμ hτ i hi
  exact ⟨he', hsl, h2 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P
    (hb.trans (min_le_right _ _)) hs (hβ1.trans (min_le_right _ _))
    ((le_max_right _ _).trans hLmax) hΛ hLΛ he hT i hi⟩

theorem block_comparison {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → σc ≤ θ ^ 2 / 10 ^ 8 →
        μ * Δ < θ / 100 → 0 < σs → σs ≤ θ ^ 2 / 10 ^ 8 → vs < θ / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ → ζ ≤ θ ^ 2 / 10 ^ 8 →
        ζ ≤ 1 / (1000 * (1000000 * Δ)) → εr < θ / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edgeB.centres,
          (∀ j ∈ edgeComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (20 * Δ * ρ i),
              |ρ j / ρ i * P.edgeB.coord j x -
                  (a * P.edgeB.coord i x + ρ j / ρ i * edgeGraphCoordinate P.edgeB j i)| < θ ∧
                ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                  |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x w -
                    a * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| < θ) ∧
          (∀ j (hj : j ∈ P.slim.centres),
            (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
            ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
              |ρ j / ρ i * (P.slim.centre j hj).coord x -
                  (a * P.edgeB.coord i x + ρ j / ρ i * slimRaw P.slim j i)| < θ ∧
                ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                  |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w -
                    a * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| < θ) ∧
          ∀ k (hk : k ∈ P.zero.centres),
            (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
              ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
            ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
              |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
                  (a₀ * P.edgeB.coord i x +
                    (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ ∧
                ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                  |(P.zero.zero k hk).radius / ρ i *
                      mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
                    a₀ * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| < θ := by
  obtain ⟨L₁, η₁, hL₁, hη₁, h1⟩ := exists_signed_edge_slim_comparison hΔ hβ₂ hβ₂1 hθ hθ1
  obtain ⟨L₂, η₂, hL₂, hη₂, h2⟩ := zero_block_comparison hΔ hβ₂ hβ₂1 hθ hθ1
  refine ⟨max L₁ L₂, min η₁ η₂, lt_max_of_lt_left hL₁, lt_min hη₁ hη₂, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨he', hsl⟩ := h1 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂
    P (hb.trans (min_le_left _ _)) hs (hβ1.trans (min_le_left _ _))
    ((le_max_left _ _).trans hLmax) hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs i hi
  exact ⟨he', hsl, h2 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂
    P (hb.trans (min_le_right _ _)) hs (hβ1.trans (min_le_right _ _))
    ((le_max_right _ _).trans hLmax) hΛ hLΛ he hT hTz hσc hμΔ hζ0 hζθ hζL hεr i hi⟩

end DifferentialGeometry.Geometry.Collapse

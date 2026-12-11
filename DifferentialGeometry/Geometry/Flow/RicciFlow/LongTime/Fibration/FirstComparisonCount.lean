module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCollarScaleTolerances
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.Fibration.FirstComparisonList
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.LocalChartFamilyCollarRatioParameters

open DifferentialGeometry.Geometry.Collapse

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local instance instMetricSpaceNWeakEdgeDensity {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (L : LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
      e T V vs ζ Λz) (a : X) : MetricSpace (L.N a) :=
  L.instMetricN a

local instance instChartedSpaceNWeakEdgeDensity {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (L : LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
      e T V vs ζ Λz) (a : X) : ChartedSpace E3 (L.N a) :=
  L.instChartedN a

local instance instMetricSpaceCWeakEdgeDensity {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (L : LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
      e T V vs ζ Λz) (a : X) : MetricSpace (L.C a) :=
  L.instMetricC a

attribute [local instance] instMetricSpaceNWeakEdgeDensity

attribute [local instance] instChartedSpaceNWeakEdgeDensity

attribute [local instance] instMetricSpaceCWeakEdgeDensity

theorem exists_circle_centres_overlap_bound (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) (t : LocalChartFamilyTolerances)
    (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ P : LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequests.Meets P ∧
      shortBufferStagedRequests.Δ P.toLocalChartFamilyExclusionParameters ≤ P.Δ ∧
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          CurvatureRadius.curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * Comparison.Volume.firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (Comparison.Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
        (∀ i, ManifoldOrientation (𝓡 3) (X i) 3) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ∃ L : LocalChartFamilyWithWeakEdgeDensity (X i) (g i) (hmetric i) ρ hρpos P.Λ P.β P.Δ P.σs K
          P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc (c14Lmax Rq.toStagedRequests P V) P.τ P.γ δ P.εr
          P.e P.T V P.vs P.ζ P.Λz,
        ∀ x ∈ L.circle.centres,
          (({j | j ∈ L.circle.centres ∧
                (tsupport (L.circle.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard : ℝ) +
              {j | j ∈ L.slim.centres ∧
                (tsupport (L.slim.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard +
              {j | j ∈ L.edge.centres ∧
                (tsupport (L.edge.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard +
              (zeroMeetingList L.zero x 10).ncard ≤ activeSupportBound) ∧
          ∀ k ∈ zeroMeetingList L.zero x 10, ∀ k' ∈ zeroMeetingList L.zero x 10, k = k' := by
  obtain ⟨P, hPt, hM, -, h⟩ := Collapse.LocalExport.exists_staged_localChartFamily_of_requests K hK A hA t Rq
  refine ⟨P, hPt, hM, P.meets_short_buffer_request, ?_⟩
  intro X _ _ _ _ g hmetric α hα hstand hder hor
  obtain ⟨V, hTV, δ, hδ, hδδ', -, -, hev⟩ := h X g hmetric α hα hstand hder hor
  obtain ⟨hΛ, h1200, hμ, hτ, hLΛ, hLmax, he, hT⟩ := P.short_buffer_parameter_bounds Rq.toStagedRequests hTV
  refine ⟨V, hTV, δ, hδ, hδδ', ?_⟩
  filter_upwards [hev] with i hi
  obtain ⟨ρ, hρ, -, ⟨L⟩⟩ := hi
  refine ⟨ρ, hρ, L, fun x hx => ?_⟩
  have hrow := exists_comparison_list_of_circle_centre L.toLocalChartAtlas hΛ (by linarith) hμ hτ hLΛ hLmax he hT
    P.γ_pos.le hx
  exact ⟨hrow.1, hrow.2.2.2.2.1⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration

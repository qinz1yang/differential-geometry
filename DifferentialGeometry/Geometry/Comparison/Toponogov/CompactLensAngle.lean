module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import DifferentialGeometry.Geometry.Comparison.Toponogov.MinimizingLensAngle
public import DifferentialGeometry.Geometry.Metric.Distance.Topology
public import DifferentialGeometry.Topology.MetricSpace.ComparisonAngle

@[expose] public section

set_option autoImplicit false
open Filter Set
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem eventually_lt_comparisonAngle_of_compact_riemannian_distance_lenses
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel M)
    (hcomplete : RiemannianMetricComplete g)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g)
    {K : Set M} (hK : IsCompact K)
    (y p z : M) (u v : ℕ → M) (c : ℕ → ℝ) {r θ : ℝ} (hr : 0 < r)
    (hrp : r < (riemannianEDistOf g y p).toReal)
    (hrz : r < (riemannianEDistOf g y z).toReal)
    (hmem : ∀ᶠ i in atTop, u i ∈ K ∧ v i ∈ K)
    (hyu : Tendsto (fun i => (riemannianEDistOf g y (u i)).toReal) atTop (𝓝 r))
    (hyv : Tendsto (fun i => (riemannianEDistOf g y (v i)).toReal) atTop (𝓝 r))
    (hup : Tendsto (fun i => (riemannianEDistOf g (u i) p).toReal)
      atTop (𝓝 ((riemannianEDistOf g y p).toReal - r)))
    (hvz : Tendsto (fun i => (riemannianEDistOf g (v i) z).toReal)
      atTop (𝓝 ((riemannianEDistOf g y z).toReal - r)))
    (hc : Tendsto (fun i => c i - (riemannianEDistOf g (u i) (v i)).toReal) atTop (𝓝 0))
    (hθ : θ < comparisonAngle (riemannianEDistOf g y p).toReal
      (riemannianEDistOf g y z).toReal (riemannianEDistOf g p z).toReal) :
    ∀ᶠ i in atTop, θ < comparisonAngle r r (c i) := by
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact eventually_lt_comparisonAngle_of_compact_distance_lenses hK y p z u v c hr
    hmem hyu hyv hup hvz hc (fun q _ w _ hq hw hqp hwz =>
      DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.comparisonAngle_le_of_equal_radius_minimizing_lenses
        g hcomplete hsec y p z q w hr hrp hrz hq hw hqp hwz) hθ

end DifferentialGeometry.Geometry.Comparison.Toponogov

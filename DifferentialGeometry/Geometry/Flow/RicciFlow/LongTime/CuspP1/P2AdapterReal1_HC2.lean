import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterImportedDefs
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.HomogeneousRegularity
import DifferentialGeometry.Geometry.Metric.Completeness.PseudoEMetric
import DifferentialGeometry.Geometry.Metric.Conformal.PositiveDomain

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

section PositiveDomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
theorem canonicalPositiveDomainMetric_P2A_eq_HC2
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {δ : M → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x) :
    canonicalPositiveDomainMetric_P2A g hδ U hU =
      DifferentialGeometry.Geometry.Metric.canonicalPositiveDomainMetric g hδ U hU :=
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem canonicalPositiveDomainMetric_complete_homogeneous_P2A_HC2
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {δ : M → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x)
    (hK : IsCompact (closure (U : Set M))) (hdim : Module.finrank ℝ E = 3) :
    let : LocallyCompactSpace M :=
      Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
    DifferentialGeometry.Geometry.RiemannianMetricComplete
        (canonicalPositiveDomainMetric_P2A g hδ U hU) ∧
      HomogeneouslyRegularMetric (canonicalPositiveDomainMetric_P2A g hδ U hU) :=
  DifferentialGeometry.Geometry.Metric.canonicalPositiveDomainMetric_complete_homogeneous
    g hδ U hU hK hdim

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem canonicalPositiveDomainMetric_complete_P2A_HC2
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {δ : M → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x)
    (hK : IsCompact (closure (U : Set M))) (hdim : Module.finrank ℝ E = 3) :
    let : LocallyCompactSpace M :=
      Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
    DifferentialGeometry.Geometry.RiemannianMetricComplete
      (canonicalPositiveDomainMetric_P2A g hδ U hU) :=
  (canonicalPositiveDomainMetric_complete_homogeneous_P2A_HC2 g hδ U hU hK hdim).1

end PositiveDomain

end DifferentialGeometry.RicciFlow.LongTime

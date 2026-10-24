import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SameManifoldSlabWindowLink
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Subsequence

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

namespace PointedFlowSeq

end PointedFlowSeq

namespace PointedCGHMaps

end PointedCGHMaps

namespace MetricInnerPullbackTendsto

end MetricInnerPullbackTendsto

namespace MetricPullbackTendsto

end MetricPullbackTendsto

namespace MetricRicciPullbackTendsto

end MetricRicciPullbackTendsto

namespace RicciPullbackTendsto

end RicciPullbackTendsto

namespace FunctionPullbackTendsto

end FunctionPullbackTendsto

namespace ScalarPullbackTendsto

end ScalarPullbackTendsto

namespace RicNormPullback

end RicNormPullback

namespace SourceDomainMetricData

end SourceDomainMetricData

namespace SourceMetricConvergenceData

end SourceMetricConvergenceData

namespace SourceSpacetimeConvergenceData

end SourceSpacetimeConvergenceData

namespace PointedCGConverges

end PointedCGConverges

namespace SmoothCGHConverges

end SmoothCGHConverges

namespace SourceMetricCPConvergenceOnWindow

end SourceMetricCPConvergenceOnWindow

namespace SourceSpacetimeConvergenceData

end SourceSpacetimeConvergenceData

namespace PointedCGHMaps

theorem atTimeSlice_compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {subseq : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (φ : Nat -> Nat) (hφ : StrictMono φ) (t : Real) :
    (Φ.compSubseq φ hφ).atTimeSlice (I := I) t =
      (Φ.atTimeSlice (I := I) t).compSubseq φ hφ := rfl

end PointedCGHMaps

namespace PointedFlowData

end PointedFlowData

namespace PointedFlowSeq

end PointedFlowSeq

namespace PointedCGHMaps

end PointedCGHMaps

end CheegerGromovCompactness
end DifferentialGeometry

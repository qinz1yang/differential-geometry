module

public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Completeness
public import DifferentialGeometry.Geometry.Curvature.UniversalCover

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Covering.UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M]
  [DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

theorem normalizedGradientRicciSoliton_liftedMetric
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : DifferentialGeometry.Geometry.normalizedGradientRicciSoliton (I := I) g f) :
    let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    DifferentialGeometry.Geometry.normalizedGradientRicciSoliton (I := I) (liftedMetric (I := I) g)
      (f.comp ⟨proj, proj_contMDiff (I := I)⟩) := by
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hc := liftedMetric_complete g h.1
  rw [DifferentialGeometry.Geometry.universalCover_liftedMetric_eq_localPull] at hc ⊢
  exact DifferentialGeometry.Geometry.normalizedGradientRicciSoliton_localPullMetric h (proj_localDiffeo (I := I)) hc

end DifferentialGeometry.Topology.Covering.UniversalCover

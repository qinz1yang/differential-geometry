module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeamImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

def sliceApprox {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (S : LatePointSequence F) (H : FiniteVolumeHyperbolicModel.{u})
    (Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed H) id) (i : ℕ) :
    H.Carrier → (postStage F.observation (S.slices i).time).Carrier :=
  fun x => cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier)
    (postStage_eq_sliceStage (S.slices i))).symm (Φ.partialDiffeomorph i x)

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeamImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

def sliceApprox {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (S : LatePointSequence F) (H : FiniteVolumeHyperbolicModel.{u})
    (Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed H) id) (i : ℕ) :
    H.Carrier → (postStage F.observation (S.slices i).time).Carrier :=
  fun x => cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier)
    (postStage_eq_sliceStage (S.slices i))).symm (Φ.partialDiffeomorph i x)

end DifferentialGeometry.RicciFlow.LongTime

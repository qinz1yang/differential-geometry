module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeamImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open TopologicalSpace Filter
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem isSmoothEmbedding_heq {H₁ : FiniteVolumeHyperbolicModel.{u}}
    {A B : OrientedThreeStage.{u}} (h : A = B) {qA : H₁.Carrier → A.Carrier}
    {qB : H₁.Carrier → B.Carrier} (hq : HEq qA qB) (U : TopologicalSpace.Opens H₁.Carrier) :
    IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => qA x) →
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => qB x) := by
  subst h; cases hq; exact id

end DifferentialGeometry.RicciFlow.LongTime

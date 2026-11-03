module

public import Mathlib.Topology.Connected.Clopen
public import DifferentialGeometry.Geometry.Boundary.Manifold.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace X] [ChartedSpace H X]

noncomputable def boundaryComponentsEquivOfCollar {ι : Type*}
    (U : ι → Set (BoundaryManifold I X))
    (hclopen : ∀ i, IsClopen (U i))
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcover : ⋃ i, U i = univ) (hconn : ∀ i, IsConnected (U i)) :
    ι ≃ ConnectedComponents (BoundaryManifold I X) :=
  (ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hcover hconn).symm

theorem boundaryComponentsEquivOfCollar_apply_mk {ι : Type*}
    (U : ι → Set (BoundaryManifold I X))
    (hclopen : ∀ i, IsClopen (U i))
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcover : ⋃ i, U i = univ) (hconn : ∀ i, IsConnected (U i)) {i : ι}
    (x : BoundaryManifold I X) (hx : x ∈ U i) :
    boundaryComponentsEquivOfCollar I U hclopen hdisj hcover hconn i =
      ConnectedComponents.mk x := by
  apply (boundaryComponentsEquivOfCollar I U hclopen hdisj hcover hconn).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (ConnectedComponents.equivOfIsClopenOfIsConnected_mk hclopen hdisj hcover hconn x hx).symm

end DifferentialGeometry.Topology.Manifold

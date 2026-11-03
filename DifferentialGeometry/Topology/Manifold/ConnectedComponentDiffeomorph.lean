module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

@[expose] public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]

def connectedComponentOpenOf (I : ModelWithCorners Real E H) [I.Boundaryless] (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (c : ConnectedComponents M) : Opens M := by
  letI : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  exact ⟨{x | ConnectedComponents.mk x = c}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [show {y | ConnectedComponents.mk y = ConnectedComponents.mk x} = connectedComponent x from by
      ext y
      exact ConnectedComponents.coe_eq_coe']
    exact isOpen_connectedComponent⟩

def connectedComponentDiffeomorph (I : ModelWithCorners Real E H) [I.Boundaryless] (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [ConnectedSpace M]
    (c : ConnectedComponents M) :
    connectedComponentOpenOf I M c ≃ₘ⟮I, I⟯ M where
  toFun := Subtype.val
  invFun x := ⟨x, Subsingleton.elim _ _⟩
  left_inv x := Subtype.ext rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := by
    intro x
    exact codRestr_contMDiffAt (V := connectedComponentOpenOf I M c)
      (f := id) (fun _ => Subsingleton.elim _ _) contMDiffAt_id

end DifferentialGeometry.Topology.Manifold

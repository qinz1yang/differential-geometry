module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet
public import DifferentialGeometry.Topology.SimplicialSet.FiniteCellInduction

public section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι]

theorem isEmpty_orderedRealization (K : PreAbstractSimplicialComplex ι) (hK : K.faces = ∅) :
    IsEmpty (SSet.toTop.obj (orderedSimplicialSet K)) := by
  let : IsEmpty (orderedSimplicialSet K).N := ⟨fun a => by
    have ha := a.simplex.prop
    change Finset.univ.image a.simplex.val.obj ∈ K.faces at ha
    rw [hK] at ha
    exact ha⟩
  have hI := (DifferentialGeometry.Topology.SimplicialSet.SSet.isInitialOfIsEmptyNondegenerate (orderedSimplicialSet K)).isInitialObj
    SSet.toTop
  exact ⟨fun x => PEmpty.elim (hI.to (TopCat.of PEmpty.{u + 1}) x)⟩

end DifferentialGeometry.Topology.SimplicialComplex

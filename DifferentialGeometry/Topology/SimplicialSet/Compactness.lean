module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import DifferentialGeometry.Topology.Category.TopCat.PushoutClosedEmbedding
public import DifferentialGeometry.Topology.SimplicialSet.FiniteCellInduction

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial

universe u

namespace DifferentialGeometry.Topology.SimplicialSet.SSet

private theorem compactSpace_pushout {A D X P : TopCat.{u}} {f : A ⟶ D} {g : A ⟶ X}
    {r : D ⟶ P} {b : X ⟶ P} (h : IsPushout f g r b)
    [CompactSpace D] [CompactSpace X] : CompactSpace P := by
  have hc : Continuous (Sum.elim r b) :=
    continuous_sum_dom.mpr ⟨r.hom.continuous, b.hom.continuous⟩
  apply Function.Surjective.compactSpace hc
  intro p
  rcases Types.eq_or_eq_of_isPushout (h.map (forget TopCat)) p with ⟨d, hd⟩ | ⟨x, hx⟩
  · exact ⟨Sum.inl d, hd⟩
  · exact ⟨Sum.inr x, hx⟩

instance compactSpace_realization (X : _root_.SSet.{u}) [X.Finite] :
    CompactSpace (_root_.SSet.toTop.obj X) := by
  apply finite_cell_induction (fun Y ↦ CompactSpace (_root_.SSet.toTop.obj Y)) ?_ ?_ X
  · intro Y hY
    let h : IsInitial (_root_.SSet.toTop.obj Y) := hY.isInitialObj _root_.SSet.toTop
    let : IsEmpty (_root_.SSet.toTop.obj Y) :=
      ⟨fun y ↦ PEmpty.elim (h.to (TopCat.of PEmpty.{u + 1}) y)⟩
    infer_instance
  · intro n Y Z g r b h _ hY
    let : CompactSpace (_root_.SSet.toTop.obj Y) := hY
    let : CompactSpace (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u})) :=
      (SimplexCategory.toTopHomeo ⦋n⦌).symm.compactSpace
    exact compactSpace_pushout (h.map _root_.SSet.toTop)

end DifferentialGeometry.Topology.SimplicialSet.SSet

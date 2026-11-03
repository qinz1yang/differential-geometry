module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageSource
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcPieceComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
  {A : SmoothDecompositionGeometry W E} {D : CutChoice A} {Bs : Type*} [TopologicalSpace Bs]
  [T2Space Bs] {q : W.Carrier → Bs} {ι : A.slim.Base → Bs} {src : Set W.Carrier} {N : ℕ}
  {pc : Fin N → Set Bs}

theorem exists_slimExit_of_arcPieces
    (hid : StageIdentSrc A.slim.toSmoothSubmersion q ι src)
    (hcpt : ∀ i, IsCompact (pc i)) (hpre : ∀ i, IsPreconnected (pc i))
    (hne : ∀ i, (pc i).Nonempty) (hdisj : Pairwise fun i j => Disjoint (pc i) (pc j))
    {Dtot : Set Bs} (hU : (⋃ j, pc j) = Dtot)
    (comp : Component D.D₃ ≃ Component Dtot)
    (hcomp : ∀ c, ι '' c.1 = (comp c).1)
    (Pp : Fin N → SlimPieceExit A.zero A.cusp → Prop)
    (arcX : ∀ i, ∃ x : SlimPieceExit A.zero A.cusp,
      range x.piece.map = src ∩ q ⁻¹' pc i ∧ Pp i x) :
    ∃ Xe : SlimExit A D, (∀ i, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = pc i ∧ Pp i (Xe.exit jx)) ∧
      ∀ jx : Fin Xe.count, ∃ i, (comp (Xe.componentEquiv jx)).1 = pc i := by
  subst hU
  choose xa ha hpa using arcX
  let ce := arcPieceComponentEquiv hcpt hpre hne hdisj
  let Xe : SlimExit A D := {
    count := N
    exit := xa
    componentEquiv := ce.trans comp.symm
    piece_range := fun j => by
      change range (xa j).piece.map = {x | ∃ h : x ∈ A.slim.parent,
        A.slim.proj ⟨x, h⟩ ∈ (comp.symm (ce j)).1}
      rw [ha j, stageSetSrc hid, hcomp, comp.apply_symm_apply]
      rfl }
  refine ⟨Xe, fun i => ⟨i, ?_, hpa i⟩, fun jx => ⟨jx, ?_⟩⟩
  · change (comp (comp.symm (ce i))).1 = pc i
    rw [comp.apply_symm_apply]
    rfl
  · change (comp (comp.symm (ce jx))).1 = pc jx
    rw [comp.apply_symm_apply]
    rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

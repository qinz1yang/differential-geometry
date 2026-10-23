import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageSrc74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimArcPiecesComponentsOBDd
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
  {A : SmoothStageGeometry74 W E} {D : StageCutChoice74 A} {Bs : Type*} [TopologicalSpace Bs]
  [T2Space Bs] {q : W.Carrier → Bs} {ι : A.slim.Base → Bs} {src : Set W.Carrier} {N : ℕ}
  {pc : Fin N → Set Bs}

theorem exists_slimExit74_of_arcPieces_OBDd
    (hid : StageIdentSrc_LND74 A.slim.toStageProj74 q ι src)
    (hcpt : ∀ i, IsCompact (pc i)) (hpre : ∀ i, IsPreconnected (pc i))
    (hne : ∀ i, (pc i).Nonempty) (hdisj : Pairwise fun i j => Disjoint (pc i) (pc j))
    {Dtot : Set Bs} (hU : (⋃ j, pc j) = Dtot)
    (comp : ActualComponent D.D₃ ≃ ActualComponent Dtot)
    (hcomp : ∀ c, ι '' c.1 = (comp c).1)
    (Pp : Fin N → SlimPieceExit74 A.zero A.cusp → Prop)
    (arcX : ∀ i, ∃ x : SlimPieceExit74 A.zero A.cusp,
      range x.piece.map = src ∩ q ⁻¹' pc i ∧ Pp i x) :
    ∃ Xe : SlimExit74 A D, (∀ i, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = pc i ∧ Pp i (Xe.exit jx)) ∧
      ∀ jx : Fin Xe.count, ∃ i, (comp (Xe.componentEquiv jx)).1 = pc i := by
  subst hU
  choose xa ha hpa using arcX
  let ce := arcPieceComponentEquiv_OBDd hcpt hpre hne hdisj
  let Xe : SlimExit74 A D := {
    count := N
    exit := xa
    componentEquiv := ce.trans comp.symm
    piece_range := fun j => by
      change range (xa j).piece.map = {x | ∃ h : x ∈ A.slim.parent,
        A.slim.proj ⟨x, h⟩ ∈ (comp.symm (ce j)).1}
      rw [ha j, stageSetSrc_LND74 hid, hcomp, comp.apply_symm_apply]
      rfl }
  refine ⟨Xe, fun i => ⟨i, ?_, hpa i⟩, fun jx => ⟨jx, ?_⟩⟩
  · change (comp (comp.symm (ce i))).1 = pc i
    rw [comp.apply_symm_apply]
    rfl
  · change (comp (comp.symm (ce jx))).1 = pc jx
    rw [comp.apply_symm_apply]
    rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

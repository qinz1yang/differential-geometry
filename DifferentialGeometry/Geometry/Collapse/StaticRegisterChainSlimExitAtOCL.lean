import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeSetEqOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimArcExits74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimLoopExitsRel74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimZeroEndFace74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe v w

theorem exists_slimExit74_of_exits {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {A : SmoothStageGeometry74 W E} {D : StageCutChoice74 A} {X : Type v}
    {H : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H} {ψ : X ≃ W.Carrier}
    {q : X → H} {ι : A.slim.Base → H}
    (hid : StageIdent ψ A.slim.toStageProj74 q ι) (Dc : SmoothCompactOneDomain Bs)
    (comp : Component D.D₃ ≃ Component Dc.carrier)
    (hcomp : ∀ c, ι '' c.1 = (comp c).1)
    (Parc : Fin Dc.m → SlimPieceExit74 A.zero A.cusp → Prop)
    (Ploop : Fin Dc.l → SlimPieceExit74 A.zero A.cusp → Prop)
    (arcX : ∀ k : Fin Dc.m, ∃ x : SlimPieceExit74 A.zero A.cusp,
      range x.piece.map = ψ '' (q ⁻¹' (Dc.arc k '' Icc 0 1)) ∧ Parc k x)
    (loopX : ∀ j : Fin Dc.l, ∃ x : SlimPieceExit74 A.zero A.cusp,
      range x.piece.map = ψ '' (q ⁻¹' range (Dc.loop j)) ∧ Ploop j x) :
    ∃ Xe : SlimExit74 A D,
      (∀ k : Fin Dc.m, ∃ jx : Fin Xe.count,
        (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k (Xe.exit jx)) ∧
      ∀ j : Fin Dc.l, ∃ jx : Fin Xe.count,
        (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j (Xe.exit jx) := by
  classical
  let xa : Fin Dc.m → SlimPieceExit74 A.zero A.cusp := fun k => Classical.choose (arcX k)
  let xl : Fin Dc.l → SlimPieceExit74 A.zero A.cusp := fun j => Classical.choose (loopX j)
  have hxa (k : Fin Dc.m) :
      range (xa k).piece.map = ψ '' (q ⁻¹' (Dc.arc k '' Icc 0 1)) ∧ Parc k (xa k) :=
    Classical.choose_spec (arcX k)
  have hxl (j : Fin Dc.l) :
      range (xl j).piece.map = ψ '' (q ⁻¹' range (Dc.loop j)) ∧ Ploop j (xl j) :=
    Classical.choose_spec (loopX j)
  have hR : ∀ i : Fin Dc.m ⊕ Fin Dc.l,
      range (Sum.elim xa xl i).piece.map = ψ '' (q ⁻¹' Dc.piece74 i) := by
    rintro (k | j)
    · exact (hxa k).1
    · exact (hxl j).1
  have hpiece (i : Fin Dc.m ⊕ Fin Dc.l) :
      range (Sum.elim xa xl i).piece.map = {x |
        ∃ h : x ∈ A.slim.parent,
          A.slim.proj ⟨x, h⟩ ∈ (comp.symm (Dc.componentEquiv74 i)).1} := by
    rw [hR, stageSet hid, hcomp, comp.apply_symm_apply]
    rfl
  let Xe : SlimExit74 A D := {
    count := Dc.m + Dc.l
    exit := fun j => Sum.elim xa xl (finSumFinEquiv.symm j)
    componentEquiv := finSumFinEquiv.symm.trans (Dc.componentEquiv74.trans comp.symm)
    piece_range := fun j => hpiece (finSumFinEquiv.symm j) }
  have hindex (i : Fin Dc.m ⊕ Fin Dc.l) :
      (comp (Xe.componentEquiv (finSumFinEquiv i))).1 = (Dc.componentEquiv74 i).1 := by
    change (comp (comp.symm (Dc.componentEquiv74
      (finSumFinEquiv.symm (finSumFinEquiv i))))).1 = _
    rw [Equiv.symm_apply_apply, comp.apply_symm_apply]
  have hexit (i : Fin Dc.m ⊕ Fin Dc.l) :
      Xe.exit (finSumFinEquiv i) = Sum.elim xa xl i := by
    change Sum.elim xa xl (finSumFinEquiv.symm (finSumFinEquiv i)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨Xe, fun k => ⟨finSumFinEquiv (Sum.inl k), ?_, ?_⟩,
    fun j => ⟨finSumFinEquiv (Sum.inr j), ?_, ?_⟩⟩
  · exact hindex (Sum.inl k)
  · rw [hexit]
    exact (hxa k).2
  · exact hindex (Sum.inr j)
  · rw [hexit]
    exact (hxl j).2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

namespace ClosedChainEZRowsSource

section At

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse

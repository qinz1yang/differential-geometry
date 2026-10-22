import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainGate4OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimLoopExitsRel74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimArcExits74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimZeroEndFace74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.SlimPiecesOfExits74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.RowsLinkOfStage74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

universe v w

theorem exists_slimExit74_of_exits {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {A : SmoothStageGeometry74 W E} {D : StageCutChoice74 A} {X : Type v}
    {H : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H} {ψ : X ≃ W.Carrier}
    {q : X → H} {ι : A.slim.Base → H}
    (hid : StageIdent_LND74 ψ A.slim.toStageProj74 q ι) (Dc : SmoothCompactOneDomain_BCF Bs)
    (comp : ActualComponent D.D₃ ≃ ActualComponent Dc.carrier)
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
    rw [hR, stageSet_LND74 hid, hcomp, comp.apply_symm_apply]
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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2) (zero : ZSP02SmoothExit74 S)
  (P : ClosedStageGeometryU74 (S.goodCut_OCL B hT hεr) zero)

theorem exists_slimExit_rel_OCL (hK : 5 ≤ K) :
    ∃ Xe : SlimExit74 P.A P.cut,
      (∀ k : Fin (S.chain.slimD₃_OCL hεr).m, ∃ jx : Fin Xe.count,
        (P.comp (Xe.componentEquiv jx)).1 = (S.chain.slimD₃_OCL hεr).arc k '' Icc 0 1 ∧
        ((∃ a : SphereArcExit74 P.A.zero P.A.cusp, Xe.exit jx = .sphereArc a ∧
            (∀ z, S.chain.slimMap_ZSP35 (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃_OCL hεr).arc k z.2) ∧
            ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)})) ∨
          (∃ a : TorusArcExit74 P.A.zero P.A.cusp, Xe.exit jx = .torusArc a ∧
            (∀ z, S.chain.slimMap_ZSP35 (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃_OCL hεr).arc k z.2) ∧
            ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)})))) ∧
      ∀ j : Fin (S.chain.slimD₃_OCL hεr).l, ∃ jx : Fin Xe.count,
        (P.comp (Xe.componentEquiv jx)).1 = range ((S.chain.slimD₃_OCL hεr).loop j) ∧
        ((∃ l : SphereLoopExit74 W, Xe.exit jx = .sphereLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              range ((S.chain.slimD₃_OCL hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap_ZSP35 (M.ψ.symm y) = (S.chain.slimD₃_OCL hεr).loop j t) ∨
          (∃ l : TorusLoopExit74 W, Xe.exit jx = .torusLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              range ((S.chain.slimD₃_OCL hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap_ZSP35 (M.ψ.symm y) = (S.chain.slimD₃_OCL hεr).loop j t)) := by
  obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec_OCL hεr
  have hdD := S.goodCut_D₃_bdry_OCL B hT hεr
  have hDreg := S.goodCut_D₃_reg_OCL B hT hεr
  refine exists_slimExit74_of_exits P.slim_ident (S.chain.slimD₃_OCL hεr) P.comp P.comp_eq
    (fun k x => (∃ a : SphereArcExit74 P.A.zero P.A.cusp, x = .sphereArc a ∧
        (∀ z, S.chain.slimMap_ZSP35 (M.ψ.symm (a.F z)) = (S.chain.slimD₃_OCL hεr).arc k z.2) ∧
        ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
          {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)})) ∨
      (∃ a : TorusArcExit74 P.A.zero P.A.cusp, x = .torusArc a ∧
        (∀ z, S.chain.slimMap_ZSP35 (M.ψ.symm (a.F z)) = (S.chain.slimD₃_OCL hεr).arc k z.2) ∧
        ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
          {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)})))
    (fun j x => (∃ l : SphereLoopExit74 W, x = .sphereLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹' range ((S.chain.slimD₃_OCL hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap_ZSP35 (M.ψ.symm y) = (S.chain.slimD₃_OCL hεr).loop j t) ∨
      (∃ l : TorusLoopExit74 W, x = .torusLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹' range ((S.chain.slimD₃_OCL hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap_ZSP35 (M.ψ.symm y) = (S.chain.slimD₃_OCL hεr).loop j t))
    (fun k => ?_) (fun j => ?_)
  · obtain ⟨x, hx, hrel⟩ := S.chain.slim_arc_exit74 hεr hK M.ψ M.boundary_empty_R74
      (S.chain.slimK₃_OCL hεr) (S.chain.slimD₃_OCL hεr) hD hKs hKF hDreg hdD
      (fun y hy hs hne => S.zero_end_face74 zero hεr hy hs hne) k
    exact ⟨x, hx, hrel⟩
  · obtain ⟨x, hx, hrel⟩ := S.chain.slim_loop_exit_rel74 hK M.ψ M.boundary_empty_R74
      (S.chain.slimD₃_OCL hεr) j
    exact ⟨x, hx, hrel⟩

theorem nonempty_slimExit_OCL (hK : 5 ≤ K) : Nonempty (SlimExit74 P.A P.cut) :=
  (S.exists_slimExit_rel_OCL B hT hεr zero P hK).elim fun Xe _ => ⟨Xe⟩

end At

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse

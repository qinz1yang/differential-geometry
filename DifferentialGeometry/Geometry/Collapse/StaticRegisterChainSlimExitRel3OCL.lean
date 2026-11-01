import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimArcExits3OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimExitRel2OCL
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainSlimArcExits3OCL
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCusp74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeSetEqOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeStage74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsEZ
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimExitAtOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimZeroEndFace74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Fibration.StageChainGoodCutOCL
import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPieceExit74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
  (P : ClosedStageGeometry (S.goodCut B hT hεr) zero)

theorem exists_slimArcExit3 (hK : 5 ≤ K) (k : Fin (S.chain.slimD₃ hεr).m) :
    ∃ x : SlimPieceExit74 P.A.zero P.A.cusp,
      range x.piece.map = M.ψ '' (S.chain.slimMap ⁻¹'
        ((S.chain.slimD₃ hεr).arc k '' Icc 0 1)) ∧
      ((∃ a : SphereArcExit74 P.A.zero P.A.cusp, x = .sphereArc a ∧
          (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
            (S.chain.slimD₃ hεr).arc k z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
            {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier),
                S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) ∨
        (∃ a : TorusArcExit74 P.A.zero P.A.cusp, x = .torusArc a ∧
          (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
            (S.chain.slimD₃ hεr).arc k z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
            {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier),
                S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints)) := by
  obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec hεr
  exact S.chain.slim_arc_exit3 hεr hK M.ψ M.boundary_empty
    (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr) hD hKs hKF
    (S.goodCut_D₃_reg B hT hεr) (S.goodCut_D₃_bdry B hT hεr)
    (fun y hy hs hne => S.zero_end_face74 zero hεr hy hs hne) k

theorem exists_slimExit_rel3 (hK : 5 ≤ K) :
    ∃ Xe : SlimExit74 P.A P.cut,
      (∀ k : Fin (S.chain.slimD₃ hεr).m, ∃ jx : Fin Xe.count,
        (P.comp (Xe.componentEquiv jx)).1 = (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
        ((∃ a : SphereArcExit74 P.A.zero P.A.cusp, Xe.exit jx = .sphereArc a ∧
            (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃ hεr).arc k z.2) ∧
            (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
              {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
            (∀ b : Bool, a.ends.kind b = none →
              ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
                IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
                (∀ y ∈ (a.ends.near b : Set W.Carrier),
                  S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
                ∀ y ∈ (a.ends.near b : Set W.Carrier),
                  a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
            ∀ b : Bool, a.ends.kind b = none ↔
              (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) ∨
          (∃ a : TorusArcExit74 P.A.zero P.A.cusp, Xe.exit jx = .torusArc a ∧
            (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃ hεr).arc k z.2) ∧
            (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
              {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
            (∀ b : Bool, a.ends.kind b = none →
              ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
                IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
                (∀ y ∈ (a.ends.near b : Set W.Carrier),
                  S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
                ∀ y ∈ (a.ends.near b : Set W.Carrier),
                  a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
            ∀ b : Bool, a.ends.kind b = none ↔
              (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints))) ∧
      ∀ j : Fin (S.chain.slimD₃ hεr).l, ∃ jx : Fin Xe.count,
        (P.comp (Xe.componentEquiv jx)).1 = range ((S.chain.slimD₃ hεr).loop j) ∧
        ((∃ l : SphereLoopExit74 W, Xe.exit jx = .sphereLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t) ∨
          (∃ l : TorusLoopExit74 W, Xe.exit jx = .torusLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t)) :=
  exists_slimExit74_of_exits P.slim_ident (S.chain.slimD₃ hεr) P.comp P.comp_eq
    (fun k x => (∃ a : SphereArcExit74 P.A.zero P.A.cusp, x = .sphereArc a ∧
        (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) = (S.chain.slimD₃ hεr).arc k z.2) ∧
        (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
          {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
        (∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
            IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier),
              a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
        ∀ b : Bool, a.ends.kind b = none ↔
          (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) ∨
      (∃ a : TorusArcExit74 P.A.zero P.A.cusp, x = .torusArc a ∧
        (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) = (S.chain.slimD₃ hεr).arc k z.2) ∧
        (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
          {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
        (∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
            IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier),
              a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
        ∀ b : Bool, a.ends.kind b = none ↔
          (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints))
    (fun j x => (∃ l : SphereLoopExit74 W, x = .sphereLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap ⁻¹' range ((S.chain.slimD₃ hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t) ∨
      (∃ l : TorusLoopExit74 W, x = .torusLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap ⁻¹' range ((S.chain.slimD₃ hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t))
    (fun k => S.exists_slimArcExit3 B hT hεr zero P hK k)
    (fun j => S.exists_slimLoopExit B hT hεr zero P hK j)

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse

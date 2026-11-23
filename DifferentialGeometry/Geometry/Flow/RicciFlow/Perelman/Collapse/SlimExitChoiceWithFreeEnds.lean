module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitExistenceWithFreeEnds
public import DifferentialGeometry.Geometry.Collapse.SmoothCompactOneDomainComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits
public import DifferentialGeometry.Geometry.Collapse.SlimEndGeometry
public import DifferentialGeometry.Analysis.Analytic.CompactlySupportedLaplaceTransform
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Manifold.OneManifold.AdaptedChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Analysis.LinearAlgebra.ComplexDeterminant
public import DifferentialGeometry.Analysis.Complex.PolarJacobian
public import DifferentialGeometry.Analysis.Calculus.PolarJacobian
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
  (P : ClosedStageGeometry (S.goodCut B hT hεr) zero) (hK : 5 ≤ K)

def slimExitOf3 : SlimExit P.A P.cut :=
  Classical.choose (S.exists_slimExit_rel3 B hT hεr zero P hK)

local notation "Xc" => S.slimExitOf3 B hT hεr zero P hK

theorem slimExitOf3_rel3 :
      (∀ k : Fin (S.chain.slimD₃ hεr).m, ∃ jx : Fin (Xc).count,
        (P.comp ((Xc).componentEquiv jx)).1 = (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
        ((∃ a : SphereArcExit P.A.zero P.A.cusp, (Xc).exit jx = .sphereArc a ∧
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
          (∃ a : TorusArcExit P.A.zero P.A.cusp, (Xc).exit jx = .torusArc a ∧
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
      ∀ j : Fin (S.chain.slimD₃ hεr).l, ∃ jx : Fin (Xc).count,
        (P.comp ((Xc).componentEquiv jx)).1 = range ((S.chain.slimD₃ hεr).loop j) ∧
        ((∃ l : SphereLoopExit W, (Xc).exit jx = .sphereLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t) ∨
          (∃ l : TorusLoopExit W, (Xc).exit jx = .torusLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t)) :=
  by
    unfold slimExitOf3
    exact Classical.choose_spec (S.exists_slimExit_rel3 B hT hεr zero P hK)

end At

section AtZ

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)

abbrev slimExitAt3 :
    SlimExit (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut :=
  S.slimExitOf3 B hT hεr (S.zeroDomainExit hεr) (S.stagesAtZ B hT hεr A) hK

end AtZ

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

section SlimEndFacePointCriterion

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)

theorem slim_end_free_iff_not_mem_face_points
    (e : (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint).End) :
    ∃ k : Fin (S.chain.slimD₃ hεr).m,
      ((S.stagesAtZ B hT hεr A).comp
        ((S.slimExitAt3 B hT hεr A hK).componentEquiv e.1.1)).1 =
          (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
      (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
        (S.slimExitAt3 B hT hεr A hK).disjoint).endSet e =
          M.ψ '' (S.chain.slimMap ⁻¹'
            {(S.chain.slimD₃ hεr).arc k (iccEnd e.1.2)}) ∧
      ((slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
        (S.slimExitAt3 B hT hεr A hK).disjoint).endKind e = none ↔
          (S.chain.slimD₃ hεr).arc k (iccEnd e.1.2) ∉ S.chain.slimFacePoints) := by
  obtain ⟨harc, hloop⟩ := S.slimExitOf3_rel3 B hT hεr (S.zeroDomainExit hεr)
    (S.stagesAtZ B hT hεr A) hK
  have hcov := exit_cover_comp_of_rel (S.chain.slimD₃ hεr)
    (S.stagesAtZ B hT hεr A).comp (S.slimExitAt3 B hT hεr A hK) _ _ harc hloop e.1.1
  rcases hcov with ⟨k, hkc, ⟨a, ha, -, hsl, -, hiff⟩ | ⟨a, ha, -, hsl, -, hiff⟩⟩ |
    ⟨j, -, ⟨l, hl, -⟩ | ⟨l, hl, -⟩⟩
  · have hd := slimPieceExit_slice_endKind ((S.slimExitAt3 B hT hεr A hK).exit e.1.1)
      (fun b => M.ψ '' (S.chain.slimMap ⁻¹' {(S.chain.slimD₃ hεr).arc k (iccEnd b)}))
      (fun b => (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints)
      (Or.inl ⟨a, ha, hsl, hiff⟩) e.1.2 e.2
    exact ⟨k, hkc, ((S.slimExitAt3 B hT hεr A hK).exit e.1.1).image_end_eq e.1.2 e.2 |>.trans
      hd.1, hd.2⟩
  · have hd := slimPieceExit_slice_endKind ((S.slimExitAt3 B hT hεr A hK).exit e.1.1)
      (fun b => M.ψ '' (S.chain.slimMap ⁻¹' {(S.chain.slimD₃ hεr).arc k (iccEnd b)}))
      (fun b => (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints)
      (Or.inr ⟨a, ha, hsl, hiff⟩) e.1.2 e.2
    exact ⟨k, hkc, ((S.slimExitAt3 B hT hεr A hK).exit e.1.1).image_end_eq e.1.2 e.2 |>.trans
      hd.1, hd.2⟩
  · exact (slimPieceExit_noEnd _ (Or.inl ⟨l, hl⟩) e.2).elim
  · exact (slimPieceExit_noEnd _ (Or.inr ⟨l, hl⟩) e.2).elim

theorem slimEnd3_coord
    (en : (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint).NewEnd) :
    ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
      (∀ y ∈ ((slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
          (S.slimExitAt3 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier),
        S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
      ∀ y ∈ ((slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
          (S.slimExitAt3 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier),
        (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
          (S.slimExitAt3 B hT hεr A hK).disjoint).residualFn (.inr en) y =
          e (S.chain.slimMap (M.ψ.symm y)) := by
  obtain ⟨harc, hloop⟩ := S.slimExitOf3_rel3 B hT hεr (S.zeroDomainExit hεr)
    (S.stagesAtZ B hT hεr A) hK
  have hcov := exit_cover_of_rel (S.chain.slimD₃ hεr) (S.stagesAtZ B hT hεr A).comp
    (S.slimExitAt3 B hT hεr A hK) _ _ harc hloop en.1.1.1
  refine slimPieceExit_endCoord (fun y => S.chain.slimMap (M.ψ.symm y))
    ((S.slimExitAt3 B hT hεr A hK).exit en.1.1.1) ?_ en.1.1.2 en.1.2 en.2
  rcases hcov with ⟨k, ⟨a, ha, -, -, hend, -⟩ | ⟨a, ha, -, -, hend, -⟩⟩ |
    ⟨j, ⟨l, hl, -⟩ | ⟨l, hl, -⟩⟩
  exacts [Or.inl ⟨a, ha, hend⟩, Or.inr (Or.inl ⟨a, ha, hend⟩),
    Or.inr (Or.inr (Or.inl ⟨l, hl⟩)), Or.inr (Or.inr (Or.inr ⟨l, hl⟩))]

theorem slimEnd3_fibreConst
    (en : (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint).NewEnd) {y y' : W.Carrier}
    (hy : y ∈ ((slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier))
    (hy' : y' ∈ ((slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier))
    (hE : S.chain.toChain.E (M.ψ.symm y) = S.chain.toChain.E (M.ψ.symm y')) :
    (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint).residualFn (.inr en) y =
    (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint).residualFn (.inr en) y' := by
  obtain ⟨Ne, e, -, -, -, hfe⟩ := S.slimEnd3_coord B hT hεr A hK en
  refine endFn_fibreConst_of_coord (f := fun y => S.chain.slimMap (M.ψ.symm y))
    hfe hy hy' ?_
  unfold StageChainWithPlanes.slimMap
  rw [hE]

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
end
end SlimEndFacePointCriterion

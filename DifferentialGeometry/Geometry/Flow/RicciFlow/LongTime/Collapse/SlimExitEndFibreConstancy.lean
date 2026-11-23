module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitExistence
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
public import DifferentialGeometry.Geometry.Collapse.SlimEndGeometry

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
  (P : ClosedStageGeometry (S.goodCut B hT hεr) zero)

theorem exists_slimExit_endFibreConst (hK : 5 ≤ K) :
    ∃ Xe : SlimExit P.A P.cut, ∀ k : Fin (S.chain.slimD₃ hεr).m, ∃ jx : Fin Xe.count,
      (P.comp (Xe.componentEquiv jx)).1 = (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
      ((∃ a : SphereArcExit P.A.zero P.A.cusp, Xe.exit jx = .sphereArc a ∧
          ∀ b : Bool, a.ends.kind b = none → ∀ y ∈ (a.ends.near b : Set W.Carrier),
            ∀ y' ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) = S.chain.slimMap (M.ψ.symm y') →
                a.ends.fn b y = a.ends.fn b y') ∨
        (∃ a : TorusArcExit P.A.zero P.A.cusp, Xe.exit jx = .torusArc a ∧
          ∀ b : Bool, a.ends.kind b = none → ∀ y ∈ (a.ends.near b : Set W.Carrier),
            ∀ y' ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) = S.chain.slimMap (M.ψ.symm y') →
                a.ends.fn b y = a.ends.fn b y')) := by
  obtain ⟨Xe, harc, -⟩ := S.exists_slimExit_rel2 B hT hεr zero P hK
  refine ⟨Xe, fun k => ?_⟩
  obtain ⟨jx, hjx, h⟩ := harc k
  refine ⟨jx, hjx, ?_⟩
  rcases h with ⟨a, ha, -, -, hend⟩ | ⟨a, ha, -, -, hend⟩
  · refine Or.inl ⟨a, ha, fun b hb y hy y' hy' hf => ?_⟩
    obtain ⟨Ne, e, -, -, -, hfe⟩ := hend b hb
    exact endFn_fibreConst_of_coord (f := fun y => S.chain.slimMap (M.ψ.symm y))
      (N := (a.ends.near b : Set W.Carrier)) hfe hy hy' hf
  · refine Or.inr ⟨a, ha, fun b hb y hy y' hy' hf => ?_⟩
    obtain ⟨Ne, e, -, -, -, hfe⟩ := hend b hb
    exact endFn_fibreConst_of_coord (f := fun y => S.chain.slimMap (M.ψ.symm y))
      (N := (a.ends.near b : Set W.Carrier)) hfe hy hy' hf

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

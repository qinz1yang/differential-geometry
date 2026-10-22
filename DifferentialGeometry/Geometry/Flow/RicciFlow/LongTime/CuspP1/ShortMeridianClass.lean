import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Basic.Real.Sign
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ShortMeridianCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ShortMeridianLattice
import DifferentialGeometry.Topology.FundamentalGroup.BasepointChange
import DifferentialGeometry.Topology.FundamentalGroup.TorusSlope

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Set Function DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ContinuousMap
namespace DifferentialGeometry.RicciFlow.LongTime

theorem isCoprime_of_map_eq_CPA3
    (ρ : Multiplicative ℤ × Multiplicative ℤ ≃* Multiplicative ℤ × Multiplicative ℤ)
    (w : Multiplicative ℤ × Multiplicative ℤ) (hw : ρ w = (Multiplicative.ofAdd 1, 1)) :
    IsCoprime w.1.toAdd w.2.toAdd := by
  let f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
    (MonoidHom.fst _ _).comp ρ.toMonoidHom
  have hw' : w = ((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ) ^ w.1.toAdd *
      ((1, Multiplicative.ofAdd 1) : Multiplicative ℤ × Multiplicative ℤ) ^ w.2.toAdd := by
    refine Prod.ext ?_ ?_
    · simp [← ofAdd_zsmul]
    · simp [← ofAdd_zsmul]
  have hf : f w = Multiplicative.ofAdd 1 := by
    change (ρ w).1 = _
    rw [hw]
  rw [hw', map_mul, map_zpow, map_zpow] at hf
  refine ⟨(f (Multiplicative.ofAdd 1, 1)).toAdd, (f (1, Multiplicative.ofAdd 1)).toAdd, ?_⟩
  have := congrArg Multiplicative.toAdd hf
  simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at this
  linarith

theorem slope_injective_CPA3 {a b : ℤ} (hab : IsCoprime a b) :
    Function.Injective (Circle.slopeContinuousMap ![a, b]) := by
  obtain ⟨r, s, hrs⟩ := hab
  intro z u h
  have h1 : z ^ a = u ^ a := congrArg Prod.fst h
  have h2 : z ^ b = u ^ b := congrArg Prod.snd h
  have key : ∀ x : Circle, x = (x ^ a) ^ r * (x ^ b) ^ s := by
    intro x
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm a r, mul_comm b s, hrs, zpow_one]
  rw [key z, key u, h1, h2]

end DifferentialGeometry.RicciFlow.LongTime

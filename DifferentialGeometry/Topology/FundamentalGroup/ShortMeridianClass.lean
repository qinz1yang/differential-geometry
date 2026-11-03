module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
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
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Topology.FundamentalGroup.TorusSlope
public import Mathlib.Data.Int.Star
public import DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.ThreeManifold.Closed

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Set Function DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ContinuousMap
namespace DifferentialGeometry.RicciFlow.LongTime

theorem isCoprime_of_map_eq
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

theorem slope_injective {a b : ℤ} (hab : IsCoprime a b) :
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

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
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
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Euclidean

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry Set
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

abbrev plateauCoordinateSpace := EuclideanSpace ℝ (Fin 3)

def plateauOpenCube : Set plateauCoordinateSpace := {y | ∀ i, |y i| < 1}
def plateauClosedCube : Set plateauCoordinateSpace := {y | ∀ i, |y i| ≤ 1}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def plateauChartCoefficient (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M) (i j : Fin 3)
    (y : plateauCoordinateSpace) : ℝ :=
  g.inner (ψ y)
    (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y (EuclideanSpace.single i (1 : ℝ)))
    (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y (EuclideanSpace.single j (1 : ℝ)))

def HomogeneouslyRegularMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∃ m A : ℝ, 0 < m ∧ m ≤ A ∧
    ∃ ψ : M → OpenPartialHomeomorph plateauCoordinateSpace M,
      (∀ p, plateauClosedCube ⊆ (ψ p).source ∧ ψ p 0 = p ∧
        ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ (ψ p) (ψ p).source ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, plateauCoordinateSpace) ∞ (ψ p).symm (ψ p).target ∧
        ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
          m * ‖ξ‖ ^ 2 ≤ g.inner (ψ p y)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ) ∧
          g.inner (ψ p y)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ) ≤ A * ‖ξ‖ ^ 2) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j y, y ∈ plateauOpenCube →
        ‖iteratedFDeriv ℝ k (plateauChartCoefficient g (ψ p) i j) y‖ ≤ C


theorem homogeneouslyRegularMetric_euclideanMetric :
    HomogeneouslyRegularMetric
      (DifferentialGeometry.euclideanMetric (E := plateauCoordinateSpace)) := by
  let g := DifferentialGeometry.euclideanMetric (E := plateauCoordinateSpace)
  refine ⟨1, 1, one_pos, le_rfl,
    fun p => (Homeomorph.addRight p).toOpenPartialHomeomorph, ?_, ?_⟩
  · intro p
    have hcont : ContMDiff 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace) ∞
        (fun z : plateauCoordinateSpace => z + p) :=
      (contDiff_id.add contDiff_const).contMDiff
    have hcont' : ContMDiff 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace) ∞
        (fun z : plateauCoordinateSpace => z + (-p)) :=
      (contDiff_id.add contDiff_const).contMDiff
    have hmf : ∀ (y : plateauCoordinateSpace) (v : plateauCoordinateSpace),
        mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
          (fun z : plateauCoordinateSpace => z + p) y v = v := by
      intro y v
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp
    · simp
    · rw [contMDiffOn_iff_contDiffOn]
      simpa [Homeomorph.coe_addRight] using
        (contDiff_id.add contDiff_const : ContDiff ℝ ∞
          (fun z : plateauCoordinateSpace => z + p)).contDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      simpa [Homeomorph.coe_addRight, Homeomorph.addRight_symm] using
        (contDiff_id.add contDiff_const : ContDiff ℝ ∞
          (fun z : plateauCoordinateSpace => z + (-p))).contDiffOn
    · intro y hy ξ
      change 1 * ‖ξ‖ ^ 2 ≤ g.inner (y + p)
          (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
            (fun z : plateauCoordinateSpace => z + p) y ξ)
          (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
            (fun z : plateauCoordinateSpace => z + p) y ξ) ∧
        g.inner (y + p)
          (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
            (fun z : plateauCoordinateSpace => z + p) y ξ)
          (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
            (fun z : plateauCoordinateSpace => z + p) y ξ) ≤ 1 * ‖ξ‖ ^ 2
      dsimp only [g]
      rw [DifferentialGeometry.euclideanMetric_inner]
      rw [hmf]
      change 1 * ‖ξ‖ ^ 2 ≤ inner ℝ (ξ : plateauCoordinateSpace) ξ ∧
        inner ℝ (ξ : plateauCoordinateSpace) ξ ≤ 1 * ‖ξ‖ ^ 2
      rw [real_inner_self_eq_norm_sq]
      constructor <;> nlinarith
  · intro k
    refine ⟨1, zero_le_one, fun p i j y hy => ?_⟩
    have hmf : ∀ (z : plateauCoordinateSpace) (v : plateauCoordinateSpace),
        mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
          (fun w : plateauCoordinateSpace => w + p) z v = v := by
      intro z v
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      rfl
    have hcoef : plateauChartCoefficient g
        ((Homeomorph.addRight p).toOpenPartialHomeomorph) i j =
        fun _ => inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) := by
      funext z
      unfold plateauChartCoefficient
      change g.inner (z + p)
          (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
            (fun w : plateauCoordinateSpace => w + p) z (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, plateauCoordinateSpace)
            (fun w : plateauCoordinateSpace => w + p) z (EuclideanSpace.single j 1)) =
        inner ℝ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      dsimp only [g]
      simp only [hmf]
      rfl
    rw [hcoef]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      have habs := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))
      rw [Real.norm_eq_abs]
      simpa using habs
    · rw [iteratedFDeriv_const_of_ne (by simp) _]
      simp


end DifferentialGeometry.Geometry

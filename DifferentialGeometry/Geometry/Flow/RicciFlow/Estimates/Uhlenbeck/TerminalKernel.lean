module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.TerminalKernel
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionPositivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.TerminalSections
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.InnerProductSpace.ExteriorPower
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open CovariantDerivative
open scoped Bundle Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

local instance TerminalKernel.terminalModelComplete : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem curvatureOperator_kernel_isCovariantlyInvariant_terminal_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (hdim : Module.finrank ℝ F = 3)
    (hcone : ∀ t ∈ Set.Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric b).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι₀ y).toLinearEquiv)
      (hι₀.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
      (LeviCivita (S.family.metric b))
    let T := fun x => (S.base.rm04 b x).compContinuousLinearMap
      (fun _ => (ι₀ x).toContinuousLinearMap)
    let R := fun x => exteriorPower.traceNormalizedCurvatureEndomorphism (T x)
      (by
        have hT := mem_algebraicCurvatureTensorSubmodule.mp
          (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric b) x)
        exact hT.compContinuousLinearMap (ι₀ x).toContinuousLinearMap)
    IsCovariantlyInvariantSubmoduleFamily (cov.exteriorPower 2) (fun x => (R x).ker) := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun y => (ι₀ y).toLinearEquiv)
    (hι₀.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
    (LeviCivita (S.family.metric b))
  obtain ⟨ι, hinit, A, hA, hpos, hsmooth, hmetric, hevo⟩ :=
    exists_nonnegative_curvatureOperator_sections_terminal_evolution
      (F := F) (V := V) S hS hab hslab hreg hdim hcone ι₀ hι₀ h₀
  let _ : ContMDiffCovariantDerivative (cov.exteriorPower 2) ∞ := hsmooth
  have hinv := PositiveSystem.kernel_isCovariantlyInvariant_at_right_endpoint
    (S.family.metric b) (cov.exteriorPower 2) hmetric A hab hpos
    (fun _ => 0)
    (fun x => (curvatureOperatorReactionEndomorphism3 (A b x).toLinearMap).toContinuousLinearMap)
    (fun x v _ => (curvatureOperatorReactionEndomorphism3_isPositive
      (hpos b ⟨hab.le, le_rfl⟩ x).toLinearMap).inner_nonneg_left v)
    (fun x => by simpa only [map_zero, add_zero] using hevo x)
  simp only [hA, hinit] at hinv
  exact hinv

end DifferentialGeometry.RicciFlow

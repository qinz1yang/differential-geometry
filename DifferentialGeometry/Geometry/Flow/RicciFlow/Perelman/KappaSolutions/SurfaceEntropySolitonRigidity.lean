module

public import DifferentialGeometry.Analysis.Elliptic.SurfaceEntropyPoisson
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropySoliton
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceEntropyFlow
public import DifferentialGeometry.Topology.LocalHomeomorphism
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

open _root_.Bundle Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]

local instance surfaceSolitonMeasurable : MeasurableSpace M := borel M
local instance surfaceSolitonBorel : BorelSpace M := ⟨rfl⟩

section FlowRigidity

variable [ConnectedSpace M] [CompactSpace M] [Nonempty M]

theorem surfaceEntropy_deriv_eq_zero_soliton
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (hdim : Module.finrank ℝ E = 2)
    (hpositive : ∀ s ∈ D.regular, ∀ x : M, 0 < S.scalar s x)
    {t : ℝ} (ht : t ∈ D.regular)
    (hzero : deriv (fun s => surfaceEntropy (S.family.metric s)) t = 0) :
    ∃ F : C^∞⟮I, M; ℝ⟯,
      (∫ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) = 0 ∧
      (∀ x : M, ΔG (I := I) (S.family.metric t) F x =
        meanScalarCurvature (I := I) (M := M) (S.family.metric t) - S.scalar t x) ∧
      (∀ x : M, metricRicciAt (I := I) (S.family.metric t) x +
          hessTensorAt (I := I) (S.family.metric t) (F : M → ℝ) x =
        (meanScalarCurvature (I := I) (M := M) (S.family.metric t) / 2) •
          metricTensor0S (I := I) (S.family.metric t) x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hmean : meanScalarCurvature (I := I) (M := M) (S.family.metric t) =
      (∫ y, metricScalarAt (I := I) (S.family.metric t) y
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) /
        (riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t)).real
          Set.univ := rfl
  rw [hmean]
  let g := S.family.metric t
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hd := surfaceEntropy_hasDerivAt_first (I := I) (M := M) S hS hdim hpositive ht
  have h0 : -(∫ x, normGradSqFun (I := I) (S.family.metric t) (S.scalar t) x / S.scalar t x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) +
      ∫ x, (S.scalar t x - meanScalarCurvature (I := I) (M := M) (S.family.metric t)) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t)) = 0 :=
    hd.deriv.symm.trans hzero
  have hex : ∃ F : C^∞⟮I, M; ℝ⟯,
      (∫ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 ∧
      (∀ x : M, ΔG (I := I) g F x =
        meanScalarCurvature (I := I) (M := M) g - metricScalarAt (I := I) g x) :=
    exists_mean_zero_smooth_poisson_scalar_sub_mean (I := I) (M := M) g
  obtain ⟨F, hFmean, hFpoisson⟩ := hex
  refine ⟨F, hFmean, ?_, ?_⟩
  · intro x
    rw [← hmean]
    exact hFpoisson x
  have hpos : ∀ x : M, 0 < metricScalarAt (I := I) g x := fun x => hpositive t ht x
  have hpoisson : ∀ x : M, ΔG (I := I) g F x =
      (∫ y, metricScalarAt (I := I) g y ∂μ) / μ.real Set.univ -
        metricScalarAt (I := I) g x := by
    intro x
    have h := hFpoisson x
    rw [hmean] at h
    simpa only [g, μ] using h
  have hLHS : -(∫ x, normGradSqFun (I := I) g (fun y => metricScalarAt (I := I) g y) x /
        metricScalarAt (I := I) g x ∂μ) +
      ∫ x, (metricScalarAt (I := I) g x - (∫ y, metricScalarAt (I := I) g y ∂μ) /
        μ.real Set.univ) ^ 2 ∂μ = 0 := by
    have hfun : S.scalar t = fun y : M => metricScalarAt (I := I) g y := rfl
    rw [hmean] at h0
    rw [hfun] at h0
    simpa only [g, μ, SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family] using h0
  intro x
  have hsol := surfaceEntropy_static_soliton_equation_of_firstVariation_eq_zero
    (I := I) (M := M) g hdim hpos F hpoisson hLHS x
  simpa only [g, μ] using hsol

end FlowRigidity

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

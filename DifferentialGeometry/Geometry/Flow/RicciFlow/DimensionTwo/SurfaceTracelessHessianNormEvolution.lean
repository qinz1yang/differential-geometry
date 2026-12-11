module

public import DifferentialGeometry.Geometry.Metric.CovariantTimeNorm
public import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceTracelessHessianEvolution
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciTimeCorrection
import all DifferentialGeometry.Geometry.Metric.CovariantTimeDerivative
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Module.PerfectSpace
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Connection.MetricTrace
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

theorem surfaceFlow_tracelessHess_normSq_evolution
    [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hfeq : ∀ t ∈ Ioo 0 T, ∀ x,
      ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
    {a : ℝ → ℝ} (hft : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => f s x)
      (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x) :
    ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => normSq0S (S.metric s) x 2 (Mf s x))
      (Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (fun y => normSq0S (S.metric t) y 2 (Mf t y)) x +
        (2 / (flowExtinctionTime S - t) - 2 * S.scalar t x) *
          normSq0S (S.metric t) x 2 (Mf t x) -
        2 * normSq0S (S.metric t) x (2 + 1)
          (iterCov (S.metric t) 2 (Mf t) 1 x)) t := by
  intro t ht x
  set g := S.metric t with hgdef
  set c := 1 / (flowExtinctionTime S - t) - 2 * S.scalar t x with hc
  set Mdot : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x :=
    roughLap0STensor g (iterCov g 2 (Mf t) 2 x) + c • Mf t x with hMdot
  have hreg : t ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular := ht
  have hT' : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivWithinAt (fun r => Mf r x v) (Mdot v) univ t := by
    intro v
    have h := surfaceFlow_tracelessHess_tensor_evolution hdim S hS hscal f hf hfeq hft Mf hM t ht
      x v
    rw [hMdot, add_apply, TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
    exact h.hasDerivWithinAt
  have hflow : ∀ v w : TangentSpace I x, HasDerivWithinAt
      (fun r => (S.metric r).inner x v w) (-2 * ricciTensor g x v w) univ t := by
    intro v w
    have h := metricDerivAt S hS ⟨t, hreg⟩ x v w
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor
      ] at h
    exact h.hasDerivWithinAt
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  have hd := DifferentialGeometry.Geometry.Metric.hasDerivWithinAt_normSq0S_covariantTime S.metric (fun r => Mf r x) Mdot univ
    t uniqueDiffWithinAt_univ b hb hflow hT'
  have he : DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric (fun r => Mf r x) univ t =
      Mdot + metricScalarAt g x • Mf t x := by
    have hh : derivWithin (fun r => Mf r x) univ t = Mdot :=
      (DifferentialGeometry.Geometry.Metric.hasDerivWithinAt_tensor0S_of_eval (fun r => Mf r x) Mdot univ t hT').derivWithin
        uniqueDiffWithinAt_univ
    rw [DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin, hh, ricciTimeCorrection_eq_smul_of_finrank_two hdim]
    congr 2
    rw [Nat.cast_ofNat]
    ring
  rw [he, hasDerivWithinAt_univ] at hd
  refine hd.congr_deriv ?_
  have hlap : Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (fun y => normSq0S g y 2 (Mf t y)) x =
      ΔG g (⟨fun y => normSq0S g y 2 (Mf t y), normSq0S_smooth g (Mf t)⟩ : C^∞⟮I, M; ℝ⟯) x :=
    laplacian_levi_eq g (normSq0S_smooth g (Mf t)) x
  rw [hlap, laplacian_normSq0S_eq, hMdot, inner0S_add_left, inner0S_add_left, inner0S_smul_left,
    inner0S_smul_left]
  have hRx : metricScalarAt g x = S.scalar t x := rfl
  rw [hRx, hc]
  unfold normSq0S
  ring

end DifferentialGeometry.Geometry

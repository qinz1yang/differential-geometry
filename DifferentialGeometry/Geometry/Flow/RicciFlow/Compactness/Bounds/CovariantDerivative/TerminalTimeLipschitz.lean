module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.TimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CovariantContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CovariantEvolution
public import DifferentialGeometry.Topology.Order.Interval
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

section

noncomputable section


namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_metric_time_lipschitz_constant_of_local_solution
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (gRef : SmoothRiemannianMetric I M) {B : ℝ} (hB : 1 ≤ B)
    (N : ℕ) (C : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ q ≤ N, ∃ L : ℝ, 0 ≤ L ∧
      ∀ (g : ℝ → SmoothRiemannianMetric I M)
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)),
      IsSolutionOn S D →
      (∀ t, S.metric t = (g t).restrictOpen U) →
      ∀ {a b : ℝ}, a < b → (Icc a b ⊆ D.carrier) → (Ico a b ⊆ D.regular) →
      (∀ t ∈ Ico a b, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn U gRef (g t) B) →
      (∀ r, 1 ≤ r → r ≤ N → ∀ t ∈ Ico a b, ∀ x ∈ U,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm r (g t) gRef x ≤ C r) →
      (∀ ψ ∈ Ico a b, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U a ψ (fun _ t => g t) N K) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ U,
        metricDerivNorm q (g s) (g t) gRef x ≤ L * |s - t| := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  intro q hq
  obtain ⟨L, hL, hbound⟩ := exists_metric_time_lipschitz_constant_of_local_evolution
    U.isOpen gRef hB N C hK q hq
  refine ⟨L, hL, ?_⟩
  intro g D S hS hmet a b hab hslab hreg hequiv hcov hShi
  have hinter := hbound g hequiv hcov hShi
    (fun t ht x hx v =>
      Compactness.Metric.TimeContinuity.metricCovDeriv_hasDerivAt_of_local_solution
        g gRef U S hS hmet q (hreg ht) ⟨x, hx⟩ v)
  have hterminal (s : ℝ) (x : M) (hx : x ∈ U) :
      ContinuousWithinAt (fun t => metricDerivNorm q (g s) (g t) gRef x) (Iic b) b := by
    classical
    let R := gRef.restrictOpen U
    let y : U := ⟨x, hx⟩
    obtain ⟨basis, horth⟩ := exists_orthonormal_basis R y
    have hinv := metricInverseInBasis_of_orthonormal R basis horth
    have hnorm (h : SmoothRiemannianMetric I U) :
        metricDerivNorm q ((g s).restrictOpen U) h R y = Real.sqrt
          (∑ slots : Fin (q + 2) → Fin (Module.finrank ℝ (TangentSpace I y)),
            (DifferentialGeometry.Geometry.TensorField.Coordinates.component0S basis (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv ((g s).restrictOpen U) R q y) slots -
              DifferentialGeometry.Geometry.TensorField.Coordinates.component0S basis (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv h R q y) slots) ^ 2) := by
      rw [metricDerivNorm, metricDiffCovDerivAt,
        normSq0S_identity_eq_sum_sq R y (q + 2) basis hinv]
      congr 1
    have hc : ContinuousWithinAt
        (fun t => metricDerivNorm q ((g s).restrictOpen U) (S.metric t) R y)
        (Iic b) b := by
      simp only [hnorm]
      apply ContinuousWithinAt.sqrt
      apply tendsto_finsetSum
      intro slots _
      exact (continuousWithinAt_const.sub
        (solution_metricCovDeriv_component_continuousWithinAt_terminal S hS hab hslab
          (Ioo_subset_Ico_self.trans hreg) R q y basis slots)).pow 2
    have heq : (fun t => metricDerivNorm q ((g s).restrictOpen U) (S.metric t) R y) =
        (fun t => metricDerivNorm q (g s) (g t) gRef x) := by
      funext t
      rw [hmet t]
      exact DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (g s) (g t) gRef U q y
    rwa [heq] at hc
  have hright (s : ℝ) (hs : s ∈ Ico a b) (x : M) (hx : x ∈ U) :
      metricDerivNorm q (g s) (g b) gRef x ≤ L * |s - b| := by
    have hleft := (hterminal s x hx).mono Iio_subset_Iic_self
    have hright : Tendsto (fun t : ℝ => L * |s - t|) (𝓝[<] b) (𝓝 (L * |s - b|)) :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id).abs).tendsto.mono_left
        nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [Ico_mem_nhdsLT hab] with t ht
    exact hinter s hs t ht x hx
  intro s hs t ht x hx
  rcases hs.2.lt_or_eq with hsb | hsb
  · rcases ht.2.lt_or_eq with htb | htb
    · exact hinter s ⟨hs.1, hsb⟩ t ⟨ht.1, htb⟩ x hx
    · subst t
      exact hright s ⟨hs.1, hsb⟩ x hx
  · subst s
    rcases ht.2.lt_or_eq with htb | htb
    · rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_symm, abs_sub_comm]
      exact hright t ⟨ht.1, htb⟩ x hx
    · subst t
      rw [DerivativeNorm.metricDerivNorm_self, sub_self, abs_zero, mul_zero]

end DifferentialGeometry.RicciFlow

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology


universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

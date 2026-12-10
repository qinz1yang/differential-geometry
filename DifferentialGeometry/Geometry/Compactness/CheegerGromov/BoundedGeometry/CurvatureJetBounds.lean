module

public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SectionBounds
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Iterated
public import DifferentialGeometry.Geometry.Curvature.Bounds.LowJets
public import DifferentialGeometry.Geometry.Curvature.Bounds.MetricDerivatives
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open _root_.Bundle _root_.Manifold Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : IsManifold I (1 + 1) M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
private local instance :
    ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)

theorem uniform_rm_jet_one_bound
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : M,
        Real.sqrt (normSq0S (I := I) g₀ x 5
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g₀ 4
            (metricRm04 (I := I) (M := M) g₀) 1 x)) ≤ K := by
  have _ : I.Boundaryless := inferInstance
  have _ : SigmaCompactSpace M := inferInstance
  let B : ℝ := Λ * Real.sqrt (Module.finrank ℝ E : ℝ)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (le_trans zero_le_one hΛ) (Real.sqrt_nonneg _)
  have hsqrt : 1 ≤ Real.sqrt (Module.finrank ℝ E : ℝ) := by
    have hn0 : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hn0)
    simpa using Real.sqrt_le_sqrt hn
  have hEq : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ v => hcomp x v⟩
  have hjet0 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 0 g₀ gBase B := by
    dsimp [B]
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covOrder_zero_le (I := I) (K := Set.univ) (g := g₀) (gRef := gBase) hEq
  obtain ⟨C, hC0, hC⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_on_compact_of_metric_jets
      (I := I) (M := M) gBase (K := Set.univ) isCompact_univ 1 Λ B hΛ hB0
  refine ⟨C, le_of_lt hC0, ?_⟩
  intro x
  exact hC g₀ x (Set.mem_univ x) (fun v => hcomp x v) (by
    intro s hs
    interval_cases s
    · exact hjet0 x (Set.mem_univ x)
    · exact (hjet1 x (Set.mem_univ x)).trans
        (le_mul_of_one_le_right (le_trans zero_le_one hΛ) hsqrt)
    · exact (hjet2 x (Set.mem_univ x)).trans
        (le_mul_of_one_le_right (le_trans zero_le_one hΛ) hsqrt)
    · exact (hjet3 x (Set.mem_univ x)).trans
        (le_mul_of_one_le_right (le_trans zero_le_one hΛ) hsqrt))

theorem uniform_rm_sec_one_bound
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + 1) x
          ((Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 1
            (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.riemannCurvatureSection (I := I) (M := M) g₀)).toSection x) ≤ K ^ 2 := by
  obtain ⟨K, hK0, hK⟩ :=
    uniform_rm_jet_one_bound (I := I) (M := M) gBase g₀
      hΛ hcomp hjet1 hjet2 hjet3
  refine ⟨K, hK0, fun x => ?_⟩
  apply Analysis.le_sq_of_sqrt_le
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + 1) x _)
  rw [DifferentialGeometry.Analysis.Integration.L2.SmoothSections.riemannianFiberNormSq_riemannCurvatureSection_eq (I := I) g₀ 1 x]
  exact hK x


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry

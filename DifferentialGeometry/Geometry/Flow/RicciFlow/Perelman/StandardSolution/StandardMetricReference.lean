module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetime

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal BigOperators Topology
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference.E3 := EuclideanSpace ℝ (Fin 3)
private local instance (U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference.E3) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)

theorem exists_uniform_standard_metric_deriv_norm_reference_bound
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference.E3)
      (S : StandardSolution) (t : ℝ), t ∈ Icc 0 θ →
      ∀ (A B : SmoothRiemannianMetric (𝓡 3) U) (r : ℕ), r ≤ p → ∀ x : U,
        metricDerivNorm r A B ((S.val.metric t).restrictOpen U) x ≤
          D * ∑ k ∈ Finset.range (p + 1),
            metricDerivNorm k A B (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) x := by
  have hlt : ENNReal.ofReal θ < uniformStandardLifetime := by
    rw [uniformStandardLifetime_eq_one]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hθ1
  obtain ⟨hlife, K, hK, hRm⟩ := uniformStandardLifetime_slab θ hθ hlt
  obtain ⟨Λ, hΛ, C, L, hC, hL, hstd⟩ := standard_metric_bounds_on_shorter_windows θ K hθ hK
  let Csum := ∑ k ∈ Finset.range (p + 1), C k
  have hCsum : 0 ≤ Csum := Finset.sum_nonneg fun k _ => hC k
  let B₀ := Real.sqrt (Λ ^ (2 + p)) * Csum
  have hB₀ : 0 ≤ B₀ := mul_nonneg (Real.sqrt_nonneg _) hCsum
  obtain ⟨D, hD, hbound⟩ :=
    Convergence.CovariantDerivative.Norm.exists_uniform_metric_deriv_norm_reference_bound (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference.E3) p hΛ hB₀
  refine ⟨D, hD, ?_⟩
  intro U S t ht A B r hr x
  obtain ⟨heq, hjets, _⟩ := hstd S.val θ hθ le_rfl (hlife S) (hRm S)
  have hjet (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference.E3) (j : ℕ) (hj : j ≤ p) :
      Real.sqrt (TensorInner.FiberMetric.normSq0S (S.val.metric t) y (2 + j)
        (Convergence.CovariantDerivative.iterCov DifferentialGeometry.Geometry.Neck.metric 2 (metricTensorField (S.val.metric t)) j y)) ≤ B₀ := by
    have hh := (heq t ht).sqrt_normSq0S_le (mem_univ y)
      (Convergence.CovariantDerivative.iterCov DifferentialGeometry.Geometry.Neck.metric 2 (metricTensorField (S.val.metric t)) j y)
    obtain ⟨b, hb⟩ := TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis DifferentialGeometry.Geometry.Neck.metric y
    rw [← DerivativeNorm.metricCovDerivNorm_eq_iterCov (S.val.metric t) DifferentialGeometry.Geometry.Neck.metric j b
      (TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal DifferentialGeometry.Geometry.Neck.metric b hb)] at hh
    have hfac : Real.sqrt (Λ ^ (2 + j)) ≤ Real.sqrt (Λ ^ (2 + p)) :=
      Real.sqrt_le_sqrt (pow_le_pow_right₀ hΛ (by omega))
    have hCj : C j ≤ Csum := Finset.single_le_sum (fun k _ => hC k)
      (Finset.mem_range.mpr (by omega))
    exact hh.trans (mul_le_mul hfac ((hjets j t ht y).trans hCj)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨A', Vₐ, hxa, hVa, hA', _⟩ :=
    exists_smooth_metric_agrees_on_neighborhood_of_is_compact DifferentialGeometry.Geometry.Neck.metric U A
      (K := {x.val}) isCompact_singleton (by intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact x.property)
  obtain ⟨B', Vb, hxb, hVb, hB', _⟩ :=
    exists_smooth_metric_agrees_on_neighborhood_of_is_compact DifferentialGeometry.Geometry.Neck.metric U B
      (K := {x.val}) isCompact_singleton (by intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact x.property)
  have hAe : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace (𝓡 3) y,
      (A'.restrictOpen U).inner y v w = A.inner y v w := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Vₐ.isOpen.mem_nhds (hxa (Set.mem_singleton x.val)))] with y hy
    exact hA' y.val hy
  have hBe : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace (𝓡 3) y,
      (B'.restrictOpen U).inner y v w = B.inner y v w := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Vb.isOpen.mem_nhds (hxb (Set.mem_singleton x.val)))] with y hy
    exact hB' y.val hy
  have hnorm (j : ℕ) (G : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricReference.E3) :
      metricDerivNorm j A' B' G x.val = metricDerivNorm j A B (G.restrictOpen U) x := by
    rw [← DerivativeNorm.Restriction.metricDerivNorm_restrictOpen A' B' G U j x,
      DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq j (A'.restrictOpen U) A
        (B'.restrictOpen U) (G.restrictOpen U) x hAe,
      Convergence.CovariantDerivative.metricDerivNorm_symm,
      DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq j (B'.restrictOpen U) B
        A (G.restrictOpen U) x hBe,
      Convergence.CovariantDerivative.metricDerivNorm_symm]
  have hh := hbound univ isOpen_univ DifferentialGeometry.Geometry.Neck.metric (S.val.metric t)
    ((heq t ht).2) (fun y _ j _ hj => hjet y j hj) A' B' r hr x.val (mem_univ _)
  simpa only [hnorm] using hh

end DifferentialGeometry.RicciFlow

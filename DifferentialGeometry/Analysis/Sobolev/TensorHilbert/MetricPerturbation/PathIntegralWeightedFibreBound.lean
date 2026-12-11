module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_nonneg tensorPointwiseNorm)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation



open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric (pathIntegralCoeffField
  pathIntegralCoeffField_toSection pathIntegralFib pathIntegralFib_toModel)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_pathIntegralCoeffField_le_weighted_sq
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → Integration.L2.SmoothSections.SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S))
    (x : M) (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (hcont : ContinuousOn (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x))
      (Set.Icc (0 : ℝ) 1))
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((Φ t).toSection x)) ≤ w t) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x
        ((pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x) ≤
      (∫ t in (0 : ℝ)..1, w t) ^ 2 := by
  classical
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, pathIntegralCoeffField_toSection,
    pathIntegralFib_toModel]
  set f : ℝ → TensorRSModel r s ℝ E :=
    fun t => TensorRSSpace.toModel ((Φ t).toSection x)
  rw [← Real.sq_sqrt (tensorInnerPointwise_nonneg (I := I) (M := M) g₀ r s x
    (∫ t in (0 : ℝ)..1, f t))]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
  refine le_trans
    (Spectral.Tensor.CovGrad.Parametric.tensorPointwiseNorm_intervalIntegral_le (I := I) (M := M) g₀ r s x f hcont) ?_
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      tensorPointwiseNorm (I := I) (M := M) g₀ r s x (f t) ≤ w t := by
    intro t ht
    have hfns_t : tensorPointwiseNorm (I := I) (M := M) g₀ r s x (f t) =
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((Φ t).toSection x)) := by
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise]; rfl
    rw [hfns_t]; exact hsup t ht
  exact intervalIntegral.integral_mono_on (by norm_num)
    (((Spectral.Tensor.CovGrad.Parametric.tensorPointwiseNorm_continuous (I := I) (M := M) g₀ r s x).comp_continuousOn
      hcont).intervalIntegrable_of_Icc (by norm_num))
    (hw_cont.intervalIntegrable_of_Icc (by norm_num)) (fun t ht => hpt t ht)



end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation

end

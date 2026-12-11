module

public import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricJointSmoothness
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGramInner

public section

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra (metricDiffAt metricDiffAt_apply metricDiffSq metricDiffSq_def)
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Metric.Family

section JointDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem prodOpen_nhdsWithin {S : Set M} (hS : IsOpen S) {x₀ : M} (hx₀ : x₀ ∈ S)
    (J : Set ℝ) (t : ℝ) :
    J ×ˢ S ∈ 𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) := by
  have hset : (J ×ˢ (Set.univ : Set M)) ∩ ((fun p : ℝ × M => p.2) ⁻¹' S) = J ×ˢ S := by
    ext p
    simp [Set.mem_prod]
  have hopen : ((fun p : ℝ × M => p.2) ⁻¹' S) ∈ nhds ((t, x₀) : ℝ × M) :=
    (hS.preimage continuous_snd).mem_nhds hx₀
  have h := inter_mem_nhdsWithin (J ×ˢ (Set.univ : Set M)) (a := ((t, x₀) : ℝ × M)) hopen
  rwa [hset] at h

section MetricDiff

variable (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)

theorem metricDiffSq_jointContMDiffOn {J : Set ℝ}
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => metricDiffSq (I := I) (g₁ p.1) (g₂ p.1) p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  simp only [metricDiffSq_def]
  refine TensorInner.FiberMetric.normSq0S_jointContMDiffOn (I := I) g₁
    (fun t x => metricDiffAt (I := I) (g₁ t) (g₂ t) x) hgram₁ ?_
  intro x₀ K t ht
  have hsub : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        (g₁ p.1).inner p.2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K 0) p.2)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K 1) p.2) -
          (g₂ p.1).inner p.2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K 0) p.2)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K 1) p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    (DifferentialGeometry.Geometry.contMDiffOn_chartGram_inner (I := I) g₁ hgram₁ x₀ (K 0) (K 1)).sub
      (DifferentialGeometry.Geometry.contMDiffOn_chartGram_inner (I := I) g₂ hgram₂ x₀ (K 0) (K 1))
  have hnhd : J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet ∈
      𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) :=
    prodOpen_nhdsWithin (trivializationAt E (TangentSpace I) x₀).open_baseSet
      (FiberBundle.mem_baseSet_trivializationAt' x₀) J t
  refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ((hsub.congr ?_) ((t, x₀) : ℝ × M)
    ⟨ht, FiberBundle.mem_baseSet_trivializationAt' x₀⟩) hnhd
  intro p _
  exact (metricDiffAt_apply (I := I) (g₁ p.1) (g₂ p.1) p.2
    (fun a : Fin 2 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2)).symm

end MetricDiff


end JointDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuous_metricDiffSq_family
    {K : Set ℝ} (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (hg₁ : tensor0SFamilyContinuousOnSet 2 K (fun t x => metricTensorField (g₁ t) x))
    (hg₂ : tensor0SFamilyContinuousOnSet 2 K (fun t x => metricTensorField (g₂ t) x)) :
    Continuous (fun q : K × M => TensorInner.Tensor0S.Algebra.metricDiffSq (g₁ q.1.1) (g₂ q.1.1) q.2) := by
  apply continuous_normSq0S_family g₁ (fun t x => TensorInner.Tensor0S.Algebra.metricDiffAt (g₁ t) (g₂ t) x) hg₁
  convert hg₁.add (hg₂.const_smul (-1)) using 1
  simp only [TensorInner.Tensor0S.Algebra.metricDiffAt, neg_one_smul, sub_eq_add_neg]

theorem continuousOn_metricDiffSq_family
    {K : Set ℝ} (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (hg₁ : tensor0SFamilyContinuousOnSet 2 K (fun t x => metricTensorField (g₁ t) x))
    (hg₂ : tensor0SFamilyContinuousOnSet 2 K (fun t x => metricTensorField (g₂ t) x))
    (x : M) : ContinuousOn (fun t => TensorInner.Tensor0S.Algebra.metricDiffSq (g₁ t) (g₂ t) x) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hpair : Continuous (fun t : K => (t, x)) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun q : K × M => TensorInner.Tensor0S.Algebra.metricDiffSq (g₁ q.1.1) (g₂ q.1.1) q.2) :=
    continuous_metricDiffSq_family (I := I) g₁ g₂ hg₁ hg₂
  exact Continuous.comp (f := fun t : K => (t, x))
    (g := fun q : K × M => TensorInner.Tensor0S.Algebra.metricDiffSq (g₁ q.1.1) (g₂ q.1.1) q.2) hc hpair

theorem tendsto_metricDiffSq_of_metricTensor_continuous
    {K : Set ℝ} (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (hg₁ : tensor0SFamilyContinuousOnSet 2 K (fun t x => metricTensorField (g₁ t) x))
    (hg₂ : tensor0SFamilyContinuousOnSet 2 K (fun t x => metricTensorField (g₂ t) x))
    {a : ℝ} (ha : a ∈ K) (hinit : g₁ a = g₂ a) (x : M) :
    Tendsto (fun t => TensorInner.Tensor0S.Algebra.metricDiffSq (g₁ t) (g₂ t) x) (𝓝[K] a) (𝓝 0) := by
  have h := (continuousOn_metricDiffSq_family g₁ g₂ hg₁ hg₂ x) a ha
  have hz : TensorInner.Tensor0S.Algebra.metricDiffSq (g₁ a) (g₂ a) x = 0 := by
    rw [hinit, TensorInner.Tensor0S.Algebra.metricDiffSq, TensorInner.Tensor0S.Algebra.metricDiffAt_self]
    exact (TensorInner.FiberMetric.normSq0S_eq_zero_iff (g₂ a) x 2 0).2 rfl
  exact hz ▸ h


end DifferentialGeometry.Geometry.Metric.Family

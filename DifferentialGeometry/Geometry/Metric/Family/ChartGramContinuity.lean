module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGramContinuity

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem inner_eq_sum_chartGram (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g.inner x v w =
      ∑ i, ∑ j, ((Coordinates.Frame.chartBasisFamily (I := I) x
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)).repr v i *
        (Coordinates.Frame.chartBasisFamily (I := I) x
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)).repr w j) *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j := by
  classical
  let hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := Coordinates.Frame.chartBasisFamily (I := I) x hx
  have hv : v = ∑ i, b.repr v i • Coordinates.Frame.chartBasisVecFiber (I := I) x i x := by
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Coordinates.Frame.chartBasisFamily_apply (I := I) x hx i]
  have hw : w = ∑ j, b.repr w j • Coordinates.Frame.chartBasisVecFiber (I := I) x j x := by
    conv_lhs => rw [← b.sum_repr w]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Coordinates.Frame.chartBasisFamily_apply (I := I) x hx j]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [I.Boundaryless] [T2Space M] in
theorem continuousOn_inner_of_chartGram_contMDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    {A : Set ℝ}
    (hgram : ∀ (q : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) q p.2 i j)
        (A ×ˢ (trivializationAt E (TangentSpace I) q).baseSet))
    (x : M) (v w : TangentSpace I x) :
    ContinuousOn (fun t => (g t).inner x v w) A := by
  classical
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hchart (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g t) x x i j) A := by
    have h := (hgram x i j).comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
      (fun t ht => ⟨ht, hx⟩)
    exact h.continuousOn
  have hfun : (fun t => (g t).inner x v w) =
      fun t => ∑ i, ∑ j, ((Coordinates.Frame.chartBasisFamily (I := I) x hx).repr v i *
        (Coordinates.Frame.chartBasisFamily (I := I) x hx).repr w j) *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g t) x x i j := by
    funext t
    exact inner_eq_sum_chartGram (g t) x v w
  rw [hfun]
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_const.mul (hchart i j)

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuousOn_chartGram
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M => chartGramMatrix (g q.1) α q.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  let A : ℝ → (x : M) → TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) 2 x := fun t x => metricTensorField (g t) x
  have hA : tensor0SFamilyContinuousOnSet 2 J A := hg
  have h := DifferentialGeometry.Geometry.continuousOn_chartGramMatrix_of_tensor0SFamily
    (I := I) (M := M) (A := A) hA α i j
  refine h.congr ?_
  intro q _
  simp only [A, metricTensorField_apply, chartGramMatrix_apply]
  congr 1

end DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet

end

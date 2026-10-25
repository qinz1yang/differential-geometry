import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart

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
      ∑ i, ∑ j, ((Tensor.Coordinates.chartBasisFamily (I := I) x
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)).repr v i *
        (Tensor.Coordinates.chartBasisFamily (I := I) x
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)).repr w j) *
        Tensor.Coordinates.chartGramMatrix (I := I) g x x i j := by
  classical
  let hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := Tensor.Coordinates.chartBasisFamily (I := I) x hx
  have hv : v = ∑ i, b.repr v i • Tensor.Coordinates.chartBasisVecFiber (I := I) x i x := by
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Tensor.Coordinates.chartBasisFamily_apply (I := I) x hx i]
  have hw : w = ∑ j, b.repr w j • Tensor.Coordinates.chartBasisVecFiber (I := I) x j x := by
    conv_lhs => rw [← b.sum_repr w]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Tensor.Coordinates.chartBasisFamily_apply (I := I) x hx j]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Tensor.Coordinates.chartGramMatrix_apply]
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
        (fun p : ℝ × M => Tensor.Coordinates.chartGramMatrix (g p.1) q p.2 i j)
        (A ×ˢ (trivializationAt E (TangentSpace I) q).baseSet))
    (x : M) (v w : TangentSpace I x) :
    ContinuousOn (fun t => (g t).inner x v w) A := by
  classical
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hchart (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun t => Tensor.Coordinates.chartGramMatrix (g t) x x i j) A := by
    have h := (hgram x i j).comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
      (fun t ht => ⟨ht, hx⟩)
    exact h.continuousOn
  have hfun : (fun t => (g t).inner x v w) =
      fun t => ∑ i, ∑ j, ((Tensor.Coordinates.chartBasisFamily (I := I) x hx).repr v i *
        (Tensor.Coordinates.chartBasisFamily (I := I) x hx).repr w j) *
        Tensor.Coordinates.chartGramMatrix (g t) x x i j := by
    funext t
    exact inner_eq_sum_chartGram (g t) x v w
  rw [hfun]
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_const.mul (hchart i j)

end DifferentialGeometry.Geometry.Metric

end

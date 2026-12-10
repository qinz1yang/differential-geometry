module

public import DifferentialGeometry.Geometry.Metric.TensorInner.OrthonormalTrace
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace Manifold ContDiff

private theorem sum_four_swap {n : Type*} [Fintype n] {M : Type*} [AddCommMonoid M]
    (F : n → n → n → n → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  rw [← Fintype.sum_prod_type (f := fun p : n × n => ∑ c, ∑ d, F p.1 p.2 c d)]
  conv_lhs =>
    enter [2, p]
    rw [← Fintype.sum_prod_type (f := fun q : n × n => F p.1 p.2 q.1 q.2)]
  rw [← Fintype.sum_prod_type
    (f := fun r : (n × n) × (n × n) => F r.1.1 r.1.2 r.2.1 r.2.2)]
  rw [← Fintype.sum_prod_type (f := fun q : n × n => ∑ a, ∑ b, F a b q.1 q.2)]
  conv_rhs =>
    enter [2, q]
    rw [← Fintype.sum_prod_type (f := fun p : n × n => F p.1 p.2 q.1 q.2)]
  rw [← Fintype.sum_prod_type
    (f := fun r : (n × n) × (n × n) => F r.2.1 r.2.2 r.1.1 r.1.2)]
  exact Fintype.sum_equiv (Equiv.prodComm (n × n) (n × n)) _ _ (fun r => rfl)

private theorem invGram_sum_swap {n : Type*} [Fintype n]
    (G : n → n → ℝ) (A : n → n → n → n → ℝ) :
    (∑ k, ∑ l, G k l * (∑ m, ∑ q, G m q * A m q k l)) =
      ∑ m, ∑ q, G m q * (∑ k, ∑ l, G k l * A m q k l) := by
  have hterm : (∑ k, ∑ l, ∑ m, ∑ q, G k l * (G m q * A m q k l)) =
      ∑ k, ∑ l, ∑ m, ∑ q, G m q * (G k l * A m q k l) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  simp_rw [Finset.mul_sum]
  rw [hterm]
  exact sum_four_swap (fun k l m q => G m q * (G k l * A m q k l))

namespace DifferentialGeometry.Geometry.Curvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem sum_double_eq_invGram
    (K L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (D : Fin (Module.finrank ℝ V) → V)
    (hD : ∀ i j, ⟪D i, D j⟫_ℝ = if i = j then (1 : ℝ) else 0)
    (hspan : Submodule.span ℝ (Set.range D) = ⊤) :
    (∑ i, ∑ j, K (D i) (D j) * L (D i) (D j)) =
      ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l *
        (∑ m, ∑ n, (Matrix.gram ℝ b)⁻¹ m n *
          (K (b m) (b k) * L (b n) (b l))) := by
  classical
  have hD' : Orthonormal ℝ D := by
    rw [orthonormal_iff_ite]
    exact hD
  have hinner : ∀ i : Fin (Module.finrank ℝ V),
      (∑ j, K (D i) (D j) * L (D i) (D j)) =
        ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l *
          (K (D i) (b k) * L (D i) (b l)) := by
    intro i
    let f : V →ₗ[ℝ] ℝ := K (D i)
    let g : V →ₗ[ℝ] ℝ := L (D i)
    let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := f.smulRight g
    have hβ : ∀ x y : V, β x y = K (D i) x * L (D i) y := by
      intro x y
      simp only [β, f, g, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    have h := DifferentialGeometry.Geometry.Metric.bilinearTrace_eq_invGram_sum
      (W := ℝ) β D b hD' hspan
    simpa only [hβ, smul_eq_mul] using h
  calc
    (∑ i, ∑ j, K (D i) (D j) * L (D i) (D j)) =
        ∑ i, ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l *
          (K (D i) (b k) * L (D i) (b l)) := by
      exact Finset.sum_congr rfl (fun i _ => hinner i)
    _ = ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l *
          (∑ i, K (D i) (b k) * L (D i) (b l)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
    _ = ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l *
          (∑ m, ∑ n, (Matrix.gram ℝ b)⁻¹ m n *
            (K (b m) (b k) * L (b n) (b l))) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      congr 1
      let f : V →ₗ[ℝ] ℝ := K.flip (b k)
      let g : V →ₗ[ℝ] ℝ := L.flip (b l)
      let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := f.smulRight g
      have hβ : ∀ x y : V, β x y = K x (b k) * L y (b l) := by
        intro x y
        simp only [β, f, g, LinearMap.smulRight_apply, LinearMap.smul_apply,
          LinearMap.flip_apply, smul_eq_mul]
      have h := DifferentialGeometry.Geometry.Metric.bilinearTrace_eq_invGram_sum
        (W := ℝ) β D b hD' hspan
      simpa only [hβ, smul_eq_mul] using h

theorem doubleOrthonormalContraction_eq_invGram
    (K L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (B : Fin (Module.finrank ℝ V) → V)
    (hB : ∀ i j, ⟪B i, B j⟫_ℝ = if i = j then (1 : ℝ) else 0) :
    (∑ i, ∑ j, K (B i) (B j) * L (B i) (B j)) =
      ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l *
        (∑ m, ∑ n, (Matrix.gram ℝ b)⁻¹ m n *
          (K (b m) (b k) * L (b n) (b l))) := by
  classical
  have hB' : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    exact hB
  have hcard : Fintype.card (Fin (Module.finrank ℝ V)) = Module.finrank ℝ V :=
    Fintype.card_fin _
  have hspan : Submodule.span ℝ (Set.range B) = ⊤ :=
    hB'.linearIndependent.span_eq_top_of_card_eq_finrank' hcard
  exact sum_double_eq_invGram K L b B hB hspan

theorem doubleOrthonormalContraction_independent
    (K L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B C : Fin (Module.finrank ℝ V) → V)
    (hB : ∀ i j, ⟪B i, B j⟫_ℝ = if i = j then (1 : ℝ) else 0)
    (hC : ∀ i j, ⟪C i, C j⟫_ℝ = if i = j then (1 : ℝ) else 0) :
    (∑ i, ∑ j, K (B i) (B j) * L (B i) (B j)) =
      ∑ i, ∑ j, K (C i) (C j) * L (C i) (C j) := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  rw [doubleOrthonormalContraction_eq_invGram K L b B hB,
    doubleOrthonormalContraction_eq_invGram K L b C hC]

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {x : M}

def tangentBilin (K : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp K.toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tangentBilin_apply
    (K : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : TangentSpace I x) :
    tangentBilin K v w = K v w := rfl

private theorem tangent_orthonormal_span
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    Submodule.span ℝ (Set.range B) = ⊤ := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hg : ∀ v w : TangentSpace I x, g.inner x v w = Inner.inner ℝ v w := by
    intro v w
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) v w]
    change D.inner v w = Inner.inner ℝ v w
    exact (DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D v w).symm
  have hON : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← hg]
    exact hB i j
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  exact hON.linearIndependent.span_eq_top_of_card_eq_finrank' hcard

def metricGramMatrix (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j => g.inner x (b i) (b j)

theorem metric_doubleOrthonormalContraction_independent
    (g : SmoothRiemannianMetric I M) (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (B C : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (hC : ∀ i j, g.inner x (C i) (C j) = if i = j then (1 : ℝ) else 0) :
    (∑ i, ∑ j, K (B i) (B j) * L (B i) (B j)) =
      ∑ i, ∑ j, K (C i) (C j) * L (C i) (C j) := by
  classical
  let K' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := tangentBilin K
  let L' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := tangentBilin L
  change (∑ i, ∑ j, K' (B i) (B j) * L' (B i) (B j)) =
    ∑ i, ∑ j, K' (C i) (C j) * L' (C i) (C j)
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hg : ∀ v w : TangentSpace I x, g.inner x v w = Inner.inner ℝ v w := by
    intro v w
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) v w]
    change D.inner v w = Inner.inner ℝ v w
    exact (DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D v w).symm
  have hB' : ∀ i j, ⟪B i, B j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← hg]
    exact hB i j
  have hC' : ∀ i j, ⟪C i, C j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← hg]
    exact hC i j
  exact doubleOrthonormalContraction_independent K' L' B C hB' hC'

theorem metric_doubleOrthonormalContraction_eq_invGram
    (g : SmoothRiemannianMetric I M) (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    (∑ i, ∑ j, K (B i) (B j) * L (B i) (B j)) =
      ∑ k, ∑ l, (metricGramMatrix (I := I) g x b)⁻¹ k l *
        (∑ m, ∑ n, (metricGramMatrix (I := I) g x b)⁻¹ m n *
          (K (b m) (b k) * L (b n) (b l))) := by
  classical
  let K' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := tangentBilin K
  let L' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := tangentBilin L
  change (∑ i, ∑ j, K' (B i) (B j) * L' (B i) (B j)) =
    ∑ k, ∑ l, (metricGramMatrix (I := I) g x b)⁻¹ k l *
      (∑ m, ∑ n, (metricGramMatrix (I := I) g x b)⁻¹ m n *
        (K' (b m) (b k) * L' (b n) (b l)))
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hg : ∀ v w : TangentSpace I x, g.inner x v w = Inner.inner ℝ v w := by
    intro v w
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) v w]
    change D.inner v w = Inner.inner ℝ v w
    exact (DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D v w).symm
  have hB' : ∀ i j, ⟪B i, B j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← hg]
    exact hB i j
  have hG : metricGramMatrix (I := I) g x b = Matrix.gram ℝ b := by
    ext i j
    simp only [metricGramMatrix, Matrix.of_apply, Matrix.gram_apply, hg]
  rw [hG]
  exact doubleOrthonormalContraction_eq_invGram K' L' b B hB' 

theorem metric_doubleOrthonormalContraction_eq_invGram_sum
    (g : SmoothRiemannianMetric I M) (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    (∑ i, ∑ j, K (B i) (B j) * L (B i) (B j)) =
      ∑ m, ∑ n, (metricGramMatrix (I := I) g x b)⁻¹ m n *
        (∑ k, ∑ l, (metricGramMatrix (I := I) g x b)⁻¹ k l *
          (K (b m) (b k) * L (b n) (b l))) := by
  rw [metric_doubleOrthonormalContraction_eq_invGram (I := I) (M := M) g x K L b B hB]
  exact invGram_sum_swap (fun k l => (metricGramMatrix (I := I) g x b)⁻¹ k l)
    (fun m n k l => K (b m) (b k) * L (b n) (b l))

end Metric

end DifferentialGeometry.Geometry.Curvature

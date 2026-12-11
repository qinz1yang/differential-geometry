module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound
public import DifferentialGeometry.Analysis.Estimates.WeightedSumBounds
public import DifferentialGeometry.Analysis.Normed.FiniteSum

@[expose] public section

section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Metric
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section UpperBound

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_upper_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E,
          ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T ≤ C * ‖T‖ ^ 2 := by
  classical
  let K_M : Set M := tsupport (fun x : M =>
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  have hK_M_compact : IsCompact K_M :=
    ChartTensor.InnerBounds.pouTsupport_isCompact (I := I) (M := M) α
  have hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet :=
    ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α
  let Q : M → TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
    fun b => ChartTensor.InnerBounds.chartTensorInnerPointwiseRsModelForm (I := I) (M := M) g r s α b
  have hQ : ContinuousOn (fun p : M × TensorRSModel r s ℝ E => Q p.1 p.2 p.2)
      (K_M ×ˢ (Set.univ : Set (TensorRSModel r s ℝ E))) := by
    refine (ChartTensor.InnerBounds.chartTensorInnerPointwise_rs_model_quadratic_continuousOn
      (I := I) (M := M) g r s α).mono ?_
    intro p hp
    exact ⟨hK_M_sub_baseSet hp.1, Set.mem_univ _⟩
  have hpos : ∀ b ∈ K_M, ∀ T : TensorRSModel r s ℝ E, T ≠ 0 → 0 < Q b T T := by
    intro b hb T hT
    exact ChartTensor.InnerBounds.chartTensorInnerPointwise_rs_model_pos_of_ne_zero
      (I := I) (M := M) g r s α (hK_M_sub_baseSet hb) hT
  obtain ⟨_lam, C, _hlam, hC, hbounds⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_quadratic_form_bounds_of_compact
      (X := M) (V := TensorRSModel r s ℝ E) (K := K_M) hK_M_compact hQ hpos
  exact ⟨C, hC, fun b hb T => by simpa [Q] using (hbounds b hb T).2⟩


end UpperBound




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2

end
end

section
open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (tensorInnerPointwise)

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]

section UpperBoundViaTwist

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_tensorInnerPointwise_chartRSTwist_upper_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E,
          tensorInnerPointwise (I := I) (M := M) g r s b
              (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T)
              (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T) ≤
            C * ‖T‖ ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_chart⟩ :=
    exists_chartTensorInnerPointwise_rs_model_upper_bound_on_pouTsupport
      (I := I) (M := M) (E := E) g r s α
  refine ⟨C, hC_nn, ?_⟩
  intro b hb T
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α hb
  have h := h_chart b hb T
  rw [ChartTensor.Inner.chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
      (I := I) (M := M) g r s α hb_base T T] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_tensorInnerPointwise_le_chartRSTwistInv_norm_sq_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ S : TensorRSModel r s ℝ E,
          tensorInnerPointwise (I := I) (M := M) g r s b S S ≤
            C * ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s S‖ ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_twist⟩ :=
    exists_tensorInnerPointwise_chartRSTwist_upper_bound_on_pouTsupport
      (I := I) (M := M) (E := E) g r s α
  refine ⟨C, hC_nn, ?_⟩
  intro b hb S
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α hb
  set T : TensorRSModel r s ℝ E :=
    ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s S with hT_def
  have h_round : ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T = S := by
    rw [hT_def]
    exact ChartTensor.InnerBounds.chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb_base r s S
  have h := h_twist b hb T
  rw [h_round] at h
  exact h

end UpperBoundViaTwist

section UpperBoundViaTrivProj

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_tensorInnerPointwise_le_tensorTrivProj_norm_sq_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) (b : M),
        b ∈ tsupport (fun x : M =>
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
          tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toFun b) (S.toFun b) ≤
            C * ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) (E := E) g r s S α b‖ ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_inv⟩ :=
    exists_tensorInnerPointwise_le_chartRSTwistInv_norm_sq_on_pouTsupport
      (I := I) (M := M) (E := E) g r s α
  refine ⟨C, hC_nn, ?_⟩
  intro S b hb
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α hb
  have h := h_inv b hb (S.toFun b)
  have h_proj := TrivProj.tensorTrivProj_eq_chartRSTwistInv_toFun
    (I := I) (M := M) g r s α S hb_base
  rw [← h_proj] at h
  exact h

end UpperBoundViaTrivProj




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2

end
end


open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise
  tensorInnerPointwise_nonneg)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev MIdxC (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) :=
  Fin r → Fin (Module.finrank ℝ E)

noncomputable def midxPairCard (r s : ℕ) : ℝ :=
  ((Finset.univ : Finset (MIdxC E r × MIdxC E s)).card : ℝ)

omit [NeZero (Module.finrank ℝ E)] in
omit [FiniteDimensional ℝ E] in
lemma midxPairCard_nonneg (r s : ℕ) :
    0 ≤ midxPairCard (E := E) r s := Nat.cast_nonneg _

private noncomputable def sumScalarSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) (b : M) : ℝ :=
  ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
    (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
        g r s S α Idx Jdx b) ^ 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma sumScalarSq_nonneg (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α b : M) :
    0 ≤ sumScalarSq g r s S α b :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorRSModel_norm_sq_le_sum_projection_sq (r s : ℕ)
    (T : TensorRSModel r s ℝ E) :
    ‖T‖ ^ 2 ≤
      midxPairCard (E := E) r s *
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisNormConstant (E := E) r s) ^ 2 *
        ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx T) ^ 2 := by
  classical
  set V : Finset ((MIdxC E r) × (MIdxC E s)) := Finset.univ
  set Bnorm : ℝ := DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisNormConstant (E := E) r s
  set P : (MIdxC E r) × (MIdxC E s) → ℝ := fun p =>
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s p.1 p.2 T
  have hBnorm_nn : 0 ≤ Bnorm := DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartBasisNormConstant_nonneg (E := E) r s
  have hprod : V = (Finset.univ : Finset (MIdxC E r)) ×ˢ
      (Finset.univ : Finset (MIdxC E s)) := Finset.univ_product_univ.symm
  have hrec_single : T = ∑ p ∈ V,
      P p • DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2 := by
    conv_lhs => rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s T]
    rw [hprod, Finset.sum_product
      (f := fun p : (MIdxC E r) × (MIdxC E s) =>
        P p • DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2)]
  have hsum_bound : ‖T‖ ^ 2 ≤ (V.card : ℝ) *
      ∑ p ∈ V,
        ‖P p • DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2‖ ^ 2 := by
    rw [hrec_single]
    exact Finset.norm_sum_sq_le_card_mul_sum_norm_sq V _
  have hterm : ∀ p ∈ V,
      ‖P p • DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2‖ ^ 2 ≤
        P p ^ 2 * Bnorm ^ 2 := by
    intro p _
    have hb := DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartBasisElement_norm_le (E := E) r s p.1 p.2
    calc
      ‖P p • DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2‖ ^ 2 =
          (|P p| * ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2‖) ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|P p| * Bnorm) ^ 2 := by
            exact pow_le_pow_left₀
              (mul_nonneg (abs_nonneg (P p))
                (norm_nonneg (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2)))
              (mul_le_mul_of_nonneg_left hb (abs_nonneg (P p))) 2
      _ = P p ^ 2 * Bnorm ^ 2 := by
            rw [mul_pow, sq_abs]
  have hVsum : (∑ p ∈ V, (P p) ^ 2) =
      ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx T) ^ 2 := by
    rw [hprod, Finset.sum_product]
  calc
    ‖T‖ ^ 2 ≤ (V.card : ℝ) *
        ∑ p ∈ V,
          ‖P p • DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s p.1 p.2‖ ^ 2 := hsum_bound
    _ ≤ (V.card : ℝ) * ∑ p ∈ V, P p ^ 2 * Bnorm ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
    _ = (V.card : ℝ) * ((∑ p ∈ V, (P p) ^ 2) * Bnorm ^ 2) := by
        rw [← Finset.sum_mul]
    _ = midxPairCard (E := E) r s * Bnorm ^ 2 * (∑ p ∈ V, (P p) ^ 2) := by
        rw [midxPairCard]
        ring
    _ = midxPairCard (E := E) r s * (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisNormConstant (E := E) r s) ^ 2 *
          (∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx T) ^ 2) := by
        rw [hVsum]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pou_sq_tensorInner_le_sum_scalar_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) (b : M),
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 *
            tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ≤
          C * sumScalarSq g r s S α b := by
  classical
  obtain ⟨K, hK_nn, h_C2b⟩ :=
    exists_tensorInnerPointwise_le_tensorTrivProj_norm_sq_on_pouTsupport
      g r s α
  set C₁ : ℝ := midxPairCard (E := E) r s *
    (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisNormConstant (E := E) r s) ^ 2
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (midxPairCard_nonneg _ _) (sq_nonneg _)
  refine ⟨K * C₁, mul_nonneg hK_nn hC₁_nn, ?_⟩
  intro S b
  set ρ : ℝ := (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b with hρ_def
  set Q : ℝ := tensorInnerPointwise g r s b (S.toFun b) (S.toFun b)
  set T : TensorRSModel r s ℝ E := DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj g r s S α b with hT_def
  set sumProj : ℝ :=
    ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx T) ^ 2 with hsumProj_def
  have h_sum_nn := sumScalarSq_nonneg g r s S α b
  have hQ_nn : 0 ≤ Q := tensorInnerPointwise_nonneg g r s b _
  have h_pou_norm : ρ ^ 2 * ‖T‖ ^ 2 ≤ C₁ * sumScalarSq g r s S α b := by
    have h_alg : ‖T‖ ^ 2 ≤ C₁ * sumProj :=
      tensorRSModel_norm_sq_le_sum_projection_sq (E := E) r s T
    have h_mul : ρ ^ 2 * ‖T‖ ^ 2 ≤ ρ ^ 2 * (C₁ * sumProj) :=
      mul_le_mul_of_nonneg_left h_alg (sq_nonneg _)
    rw [show ρ ^ 2 * (C₁ * sumProj) = C₁ * sumScalarSq g r s S α b from by
      rw [show ρ ^ 2 * (C₁ * sumProj) = C₁ * (ρ ^ 2 * sumProj) by ring]
      congr 1
      unfold sumScalarSq
      rw [hsumProj_def, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Idx _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun Jdx _ => by
        rw [show (ChartComponent.tensorChartComponentScalar g r s S α Idx Jdx b) =
            ρ * DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx T from by
          change DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou g r s S α Idx Jdx b = _
          unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou; rw [hρ_def, hT_def]; rfl]
        ring)] at h_mul
    exact h_mul
  by_cases hb : b ∈ tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  · have h_scaled : ρ ^ 2 * Q ≤ ρ ^ 2 * (K * ‖T‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (h_C2b S b hb) (sq_nonneg _)
    nlinarith only [h_scaled, h_pou_norm, hK_nn, hC₁_nn, h_sum_nn,
      sq_nonneg ‖T‖, sq_nonneg ρ]
  · have : ρ = 0 := by by_contra hne; exact hb (subset_tsupport _ hne)
    rw [show ρ ^ 2 * Q = 0 from by rw [this]; ring]
    exact mul_nonneg (mul_nonneg hK_nn hC₁_nn) h_sum_nn

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorInner_le_const_mul_sum_scalar_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) (b : M),
        tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ≤
          C * ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
            sumScalarSq g r s S α b := by
  classical
  set Sf : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
  set N : ℝ := (Sf.card : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  choose Cα hCα_nn hCα_bound using fun α (_ : α ∈ Sf) =>
    pou_sq_tensorInner_le_sum_scalar_sq (E := E) g r s α
  set Cmax : ℝ := ∑ α ∈ Sf.attach, Cα α.val α.property
  have hCmax_nn : 0 ≤ Cmax :=
    Finset.sum_nonneg (fun α _ => hCα_nn α.val α.property)
  refine ⟨N * Cmax, mul_nonneg hN_nn hCmax_nn, ?_⟩
  intro S b
  set Q : ℝ := tensorInnerPointwise g r s b (S.toFun b) (S.toFun b)
  have hQ_nn : 0 ≤ Q := tensorInnerPointwise_nonneg g r s b _
  have hCα_le : ∀ α (hα : α ∈ Sf), Cα α hα ≤ Cmax := by
    intro α hα
    dsimp [Cmax]
    simpa using Finset.single_le_sum
      (fun β _ => hCα_nn β.val β.property)
      (Finset.mem_attach Sf ⟨α, hα⟩)
  have h_bound : ∀ α ∈ Sf,
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b) ^ 2 * Q ≤
        Cmax * sumScalarSq g r s S α b := by
    intro α hα
    exact (hCα_bound α hα S b).trans
      (mul_le_mul_of_nonneg_right (hCα_le α hα)
        (sumScalarSq_nonneg g r s S α b))
  simpa only [one_mul, N] using
    Finset.weighted_sq_le_card_mul_sum Sf
      (ρ := fun α => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b)
      (q := fun α => sumScalarSq g r s S α b)
      (a := 1) (v := Q) (C := Cmax)
      (Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) b)
      (by norm_num) hQ_nn h_bound

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem fiber_sq_le_comps
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g r s) (b : M),
      tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ≤
        C * ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
          ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
            (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx b) ^ 2 := by
  simpa only [sumScalarSq] using
    tensorInner_le_const_mul_sum_scalar_sq (E := E) (I := I) (M := M) g r s

section ScalarHelpers

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (S : SmoothCcTensor g r s) (α : M)
  (Idx : MIdxC E r) (Jdx : MIdxC E s)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponentScalar_memLp_two :
    MemLp (ChartComponent.tensorChartComponentScalar g r s S α Idx Jdx) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  exact (ChartComponent.tensorChartComponentScalar_contMDiff (I := I) (M := M)
      g r s S α Idx Jdx).continuous.memLp_of_hasCompactSupport (p := 2)
    (HasCompactSupport.of_compactSpace
      (ChartComponent.tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponentScalar_sq_integrable :
    Integrable (fun b : M =>
      (ChartComponent.tensorChartComponentScalar g r s S α Idx Jdx b) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hnorm := (tensorChartComponentScalar_memLp_two (E := E) g r s S α Idx Jdx
    ).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  convert hnorm using 1
  funext b
  rw [Real.norm_eq_abs, sq_abs]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponentScalar_integral_sq_eq_eLpNorm_toReal_sq :
    ∫ b, (ChartComponent.tensorChartComponentScalar g r s S α Idx Jdx b) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ((eLpNorm (ChartComponent.tensorChartComponentScalar g r s S α Idx Jdx) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)).toReal) ^ 2 := by
  classical
  set f : M → ℝ := ChartComponent.tensorChartComponentScalar g r s S α Idx Jdx
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  have h_eLp := (tensorChartComponentScalar_memLp_two (E := E) g r s S α Idx Jdx
    ).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
  rw [show ((2 : ℝ≥0∞)).toReal = 2 from rfl] at h_eLp
  rw [integral_congr_ae (Filter.Eventually.of_forall (fun b : M =>
    show (f b) ^ 2 = ‖f b‖ ^ (2 : ℝ) by
      rw [Real.norm_eq_abs, ← sq_abs, ← Real.rpow_natCast, Nat.cast_ofNat]))]
  have h_int_nn : 0 ≤ ∫ b, ‖f b‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [show (eLpNorm f 2 μ).toReal = (∫ b, ‖f b‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) from by
    rw [h_eLp]; exact ENNReal.toReal_ofReal (Real.rpow_nonneg h_int_nn _),
    ← Real.rpow_two, ← Real.rpow_mul h_int_nn]
  norm_num

end ScalarHelpers

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2Norm_sq_le_const_mul_sum_componentL2Norm_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s),
        (Integration.L2.Pairing.tensorL2Norm g r s S.toFun) ^ 2 ≤
          C *
            ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
              ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
                ((eLpNorm
                    (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                      g r s S α Idx Jdx) 2
                    (riemannianVolumeMeasure (I := I) (M := M) g)).toReal) ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_pt⟩ := tensorInner_le_const_mul_sum_scalar_sq g r s
  refine ⟨C, hC_nn, ?_⟩
  intro S
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  have h_inner_nn : 0 ≤ Integration.L2.Pairing.tensorL2Inner g r s S.toFun S.toFun :=
    integral_nonneg (fun b => tensorInnerPointwise_nonneg g r s b _)
  rw [show (Integration.L2.Pairing.tensorL2Norm g r s S.toFun) ^ 2 =
      Integration.L2.Pairing.tensorL2Inner g r s S.toFun S.toFun from by
    unfold Integration.L2.Pairing.tensorL2Norm; rw [sq, Real.mul_self_sqrt h_inner_nn]]
  have h_scalar_sq_int : ∀ α : M,
      Integrable (fun b : M => sumScalarSq g r s S α b) μ := fun α => by
    unfold sumScalarSq
    exact MeasureTheory.integrable_finsetSum _ (fun Idx _ =>
      MeasureTheory.integrable_finsetSum _ (fun Jdx _ =>
        tensorChartComponentScalar_sq_integrable g r s S α Idx Jdx))
  have h_int_mono :
      ∫ b, tensorInnerPointwise g r s b (S.toFun b) (S.toFun b) ∂μ ≤
      ∫ b, C *
        ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
          sumScalarSq g r s S α b ∂μ :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun b => tensorInnerPointwise_nonneg g r s b _))
      ((MeasureTheory.integrable_finsetSum _ (fun α _ => h_scalar_sq_int α)).const_mul C)
      (Filter.Eventually.of_forall (fun b => h_pt S b))
  rw [integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun α _ => h_scalar_sq_int α)]
    at h_int_mono
  have h_int_sumScalarSq : ∀ α : M,
      ∫ b, sumScalarSq g r s S α b ∂μ =
        ∑ Idx : MIdxC E r, ∑ Jdx : MIdxC E s,
          ((eLpNorm (ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                g r s S α Idx Jdx) 2 μ).toReal) ^ 2 := fun α => by
    unfold sumScalarSq
    rw [MeasureTheory.integral_finsetSum _ (fun Idx _ =>
      MeasureTheory.integrable_finsetSum _ (fun Jdx _ =>
        tensorChartComponentScalar_sq_integrable g r s S α Idx Jdx))]
    refine Finset.sum_congr rfl (fun Idx _ => ?_)
    rw [MeasureTheory.integral_finsetSum _ (fun Jdx _ =>
      tensorChartComponentScalar_sq_integrable g r s S α Idx Jdx)]
    exact Finset.sum_congr rfl (fun Jdx _ =>
      tensorChartComponentScalar_integral_sq_eq_eLpNorm_toReal_sq
        g r s S α Idx Jdx)
  rw [Finset.sum_congr rfl (fun α _ => h_int_sumScalarSq α)] at h_int_mono
  change Integration.L2.Pairing.tensorL2Inner g r s S.toFun S.toFun ≤ _
  unfold Integration.L2.Pairing.tensorL2Inner; exact h_int_mono




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2

end

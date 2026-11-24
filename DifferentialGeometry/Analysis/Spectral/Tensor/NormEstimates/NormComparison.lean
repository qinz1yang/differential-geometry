module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound

@[expose] public section

open DifferentialGeometry.TensorMetric
  (separableFormAt
    separableFormAt_apply
    tensorInnerPointwise)

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartJ_apply_chartBasisVecFiber_continuousOn
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun b : M => chartTrivializationLinearMap (I := I) (M := M) α b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have heq : ∀ b ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      chartTrivializationLinearMap (I := I) (M := M) α b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
    intro b hb
    unfold chartTrivializationLinearMap DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
    exact (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL hb
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
  refine ContinuousOn.congr ?_ (fun b hb => heq b hb)
  exact continuousOn_const

theorem metric_inner_chartBasisFibers_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun b : M =>
        g.inner b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α b i j)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g α i j
  have hcont : ContinuousOn (fun b : M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α b i j)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    hsmooth.continuousOn
  refine hcont.congr ?_
  intro b _
  exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply g α b i j).symm

theorem separableFormAt_chartBasisFibers_eval_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (r : ℕ)
    (Idx Jdx : Fin r → Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun b : M =>
        separableFormAt (I := I) (M := M) g b r
          (fun k : Fin r => tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b))
          (fun k : Fin r => tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have heq : ∀ b : M,
      separableFormAt (I := I) (M := M) g b r
          (fun k : Fin r => tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b))
          (fun k : Fin r => tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b)) =
        ∏ k : Fin r, g.inner b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b) := by
    intro b
    rw [separableFormAt_apply]
    apply Finset.prod_congr rfl
    intro k _
    simp
  refine ContinuousOn.congr ?_ (fun b _ => heq b)
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  exact metric_inner_chartBasisFibers_continuousOn (I := I) (M := M) g α
    (Idx k) (Jdx k)

omit [Module.Finite ℝ E] in
theorem triv_symm_apply_const_continuousOn_baseSet
    (α : M) (v : E) :
    ContinuousOn
      (fun b : M => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) b
        ((trivializationAt E (TangentSpace I) α).symm b v))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hsymm :
      ContinuousOn
        (fun z : M × E => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          z.1 ((trivializationAt E (TangentSpace I) α).symm z.1 z.2))
        ((trivializationAt E (TangentSpace I) α).baseSet ×ˢ Set.univ) :=
    (trivializationAt E (TangentSpace I) α).continuousOn_symm
  have hcomp : Continuous (fun b : M => (b, v)) :=
    continuous_id.prodMk continuous_const
  have hmaps :
      Set.MapsTo (fun b : M => (b, v))
        (trivializationAt E (TangentSpace I) α).baseSet
        ((trivializationAt E (TangentSpace I) α).baseSet ×ˢ Set.univ) := by
    intro b hb
    exact ⟨hb, Set.mem_univ _⟩
  exact hsymm.comp hcomp.continuousOn hmaps

theorem chartBasisVec_continuousOn_baseSet
    (α : M) (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α k)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  unfold DifferentialGeometry.Tensor.Coordinates.chartBasisVec DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
  refine ContinuousOn.congr
    (triv_symm_apply_const_continuousOn_baseSet (I := I) (M := M) α
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) ?_
  intro x hx
  change TotalSpace.mk' E x
      ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) α) x)
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) =
    TotalSpace.mk' E x
      ((trivializationAt E (TangentSpace I) α).symm x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))
  rw [Trivialization.symmL_apply _ hx]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] in
lemma continuousOn_g_inner
    (g : SmoothRiemannianMetric I M)
    {v w : ∀ x : M, TangentSpace I x} {s : Set M}
    (hv : ContinuousOn (fun x : M => TotalSpace.mk' E
      (E := (TangentSpace I : M → Type _)) x (v x)) s)
    (hw : ContinuousOn (fun x : M => TotalSpace.mk' E
      (E := (TangentSpace I : M → Type _)) x (w x)) s) :
    ContinuousOn (fun b : M => g.inner b (v b) (w b)) s := by
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  have h := ContinuousOn.inner_bundle (F := E) (B := M)
    (E := (TangentSpace I : M → Type _)) (b := fun x => x) (v := v) (w := w)
    (s := s) hv hw
  refine h.congr ?_
  intro b _
  rfl

theorem metric_inner_chartBasisFiber_trivSymm_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (v : E) :
    ContinuousOn
      (fun b : M =>
        g.inner b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
          ((trivializationAt E (TangentSpace I) α).symm b v))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hX : ContinuousOn (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α k)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    chartBasisVec_continuousOn_baseSet (I := I) (M := M) α k
  have hY : ContinuousOn
      (fun b : M => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) b
        ((trivializationAt E (TangentSpace I) α).symm b v))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    triv_symm_apply_const_continuousOn_baseSet (I := I) (M := M) α v
  have h := continuousOn_g_inner (I := I) (M := M) (E := E) g
    (v := fun b => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
    (w := fun b => (trivializationAt E (TangentSpace I) α).symm b v)
    (s := (trivializationAt E (TangentSpace I) α).baseSet) hX hY
  exact h

omit [Module.Finite ℝ E] in
theorem metric_inner_trivSymm_trivSymm_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (v w : E) :
    ContinuousOn
      (fun b : M =>
        g.inner b
          ((trivializationAt E (TangentSpace I) α).symm b v)
          ((trivializationAt E (TangentSpace I) α).symm b w))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hX : ContinuousOn
      (fun b : M => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) b
        ((trivializationAt E (TangentSpace I) α).symm b v))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    triv_symm_apply_const_continuousOn_baseSet (I := I) (M := M) α v
  have hY : ContinuousOn
      (fun b : M => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) b
        ((trivializationAt E (TangentSpace I) α).symm b w))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    triv_symm_apply_const_continuousOn_baseSet (I := I) (M := M) α w
  exact continuousOn_g_inner (I := I) (M := M) (E := E) g
    (v := fun b => (trivializationAt E (TangentSpace I) α).symm b v)
    (w := fun b => (trivializationAt E (TangentSpace I) α).symm b w)
    (s := (trivializationAt E (TangentSpace I) α).baseSet) hX hY

section HeadlineNormComparison

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M]
    [I.Boundaryless] in
lemma sq_norm_le_inv_eps_mul_chartTensorInnerPointwise_rs_model_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M}
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    {ε : ℝ} (hε : 0 < ε)
    (h_lb : ∀ b : M, b ∈ K_M →
      ∀ T : TensorRSModel r s ℝ E, ‖T‖ = 1 →
        ε ≤ chartTensorInnerPointwiseRsModel (I := I) (M := M)
          g r s α b T T) :
    ∀ b : M, b ∈ K_M →
      ∀ T : TensorRSModel r s ℝ E,
        ‖T‖ ^ 2 ≤ ε⁻¹ *
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T := by
  classical
  intro b hb T
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    hK_M_sub_baseSet hb
  have hQ_nn : 0 ≤ chartTensorInnerPointwiseRsModel
      (I := I) (M := M) g r s α b T T :=
    chartTensorInnerPointwise_rs_model_nonneg
      (I := I) (M := M) g r s α hb_base T
  by_cases hT0 : T = 0
  · subst hT0
    have h_left : ‖(0 : TensorRSModel r s ℝ E)‖ ^ 2 = 0 := by
      simp
    have h_right : chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b (0 : TensorRSModel r s ℝ E)
          (0 : TensorRSModel r s ℝ E) = 0 := by
      have h_zero_smul :
          chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b
              ((0 : ℝ) • (0 : TensorRSModel r s ℝ E))
              (0 : TensorRSModel r s ℝ E) =
          (0 : ℝ) *
            chartTensorInnerPointwiseRsModel
              (I := I) (M := M) g r s α b
                (0 : TensorRSModel r s ℝ E) (0 : TensorRSModel r s ℝ E) :=
        chartTensorInnerPointwise_rs_model_smul_left
          (I := I) (M := M) g r s α b 0 (0 : TensorRSModel r s ℝ E)
          (0 : TensorRSModel r s ℝ E)
      have h_eq : (0 : TensorRSModel r s ℝ E) =
          ((0 : ℝ) • (0 : TensorRSModel r s ℝ E)) := by rw [zero_smul]
      calc chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b
              (0 : TensorRSModel r s ℝ E) (0 : TensorRSModel r s ℝ E)
          = chartTensorInnerPointwiseRsModel
              (I := I) (M := M) g r s α b
                ((0 : ℝ) • (0 : TensorRSModel r s ℝ E))
                (0 : TensorRSModel r s ℝ E) := by rw [← h_eq]
        _ = (0 : ℝ) *
            chartTensorInnerPointwiseRsModel
              (I := I) (M := M) g r s α b
                (0 : TensorRSModel r s ℝ E) (0 : TensorRSModel r s ℝ E) :=
              h_zero_smul
        _ = 0 := by ring
    rw [h_left, h_right, mul_zero]
  · have hT_ne : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hT0
    have hT_pos : 0 < ‖T‖ := (norm_pos_iff).mpr hT0
    let _ : NormSMulClass ℝ (TensorRSModel r s ℝ E) :=
      NormedSpace.toNormSMulClass
    set T' : TensorRSModel r s ℝ E := ‖T‖⁻¹ • T with hT'_def
    have hT'_norm : ‖T'‖ = 1 := by
      rw [hT'_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT_pos]
      field_simp
    have h_T' : ε ≤ chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b T' T' :=
      h_lb b hb T' hT'_norm
    have h_bilin :
        chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T' T' =
          (‖T‖⁻¹ * ‖T‖⁻¹) *
            chartTensorInnerPointwiseRsModel
              (I := I) (M := M) g r s α b T T := by
      rw [hT'_def]
      rw [chartTensorInnerPointwise_rs_model_smul_left
        (I := I) (M := M) g r s α b ‖T‖⁻¹ T (‖T‖⁻¹ • T)]
      rw [chartTensorInnerPointwise_rs_model_smul_right
        (I := I) (M := M) g r s α b ‖T‖⁻¹ T T]
      ring
    rw [h_bilin] at h_T'
    have h_sq_pos : 0 < ‖T‖ ^ 2 := by positivity
    have h_mul : ε * ‖T‖ ^ 2 ≤
        ((‖T‖⁻¹ * ‖T‖⁻¹) *
          chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T T) * ‖T‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h_T' (le_of_lt h_sq_pos)
    have h_rhs :
        ((‖T‖⁻¹ * ‖T‖⁻¹) *
          chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T T) * ‖T‖ ^ 2 =
          chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T T := by
      have h_sq_eq : ‖T‖ ^ 2 = ‖T‖ * ‖T‖ := by ring
      rw [h_sq_eq]
      field_simp
    rw [h_rhs] at h_mul
    rw [show ε⁻¹ * chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b T T =
        chartTensorInnerPointwiseRsModel
          (I := I) (M := M) g r s α b T T / ε by
      rw [div_eq_inv_mul]]
    exact (le_div_iff₀ hε).mpr (by linarith [h_mul])

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ b : M, b ∈ K_M →
        ∀ T : TensorRSModel r s ℝ E,
          ‖T‖ ^ 2 ≤ K * chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T T := by
  classical
  obtain ⟨ε, hε_pos, h_lb⟩ :=
    exists_chartTensorInnerPointwise_rs_model_lower_bound_on_compact
      (I := I) (M := M) g r s α hK_M_compact hK_M_sub_baseSet
  refine ⟨ε⁻¹, le_of_lt (inv_pos.mpr hε_pos), ?_⟩
  exact sq_norm_le_inv_eps_mul_chartTensorInnerPointwise_rs_model_on_compact
    (I := I) (M := M) g r s α hK_M_sub_baseSet hε_pos h_lb

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E,
          ‖T‖ ^ 2 ≤ K * chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T T :=
  chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_compact
    (I := I) (M := M) g r s α
    (pouTsupport_isCompact (I := I) (M := M) α)
    (pouTsupport_subset_baseSet (I := I) (M := M) α)

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTrivializationNorm_le_const_mul_tensorInnerPointwise_chartRSTwist_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ b : M, b ∈ K_M →
        ∀ T : TensorRSModel r s ℝ E,
          ‖T‖ ^ 2 ≤ K * tensorInnerPointwise (I := I) (M := M) g r s b
            (chartRSTwist (I := I) (M := M) α b r s T)
            (chartRSTwist (I := I) (M := M) α b r s T) := by
  classical
  obtain ⟨K, hK_nn, h_chart⟩ :=
    chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_compact
      (I := I) (M := M) g r s α hK_M_compact hK_M_sub_baseSet
  refine ⟨K, hK_nn, ?_⟩
  intro b hb T
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    hK_M_sub_baseSet hb
  have h := h_chart b hb T
  rw [chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
      (I := I) (M := M) g r s α hb_base T T] at h
  exact h

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTrivializationNorm_le_const_mul_tensorInnerPointwise_chartRSTwist_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E,
          ‖T‖ ^ 2 ≤ K * tensorInnerPointwise (I := I) (M := M) g r s b
            (chartRSTwist (I := I) (M := M) α b r s T)
            (chartRSTwist (I := I) (M := M) α b r s T) :=
  chartTrivializationNorm_le_const_mul_tensorInnerPointwise_chartRSTwist_on_compact
    (I := I) (M := M) g r s α
    (pouTsupport_isCompact (I := I) (M := M) α)
    (pouTsupport_subset_baseSet (I := I) (M := M) α)

end HeadlineNormComparison

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end

open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise)

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section HeadlineGradientNormComparison

variable [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [InnerProductSpace ℝ E] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem
    chartTrivializationNorm_grad_le_const_mul_chartTensorInnerPointwise_rs_succ_model_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r (s + 1) ℝ E,
          ‖T‖ ^ 2 ≤ K * chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r (s + 1) α b T T :=
  chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_pouTsupport
    (I := I) (M := M) g r (s + 1) α

omit [InnerProductSpace ℝ E] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem
    chartTrivializationNorm_grad_le_const_mul_tensorInnerPointwise_chartRSTwist_succ_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r (s + 1) ℝ E,
          ‖T‖ ^ 2 ≤ K * tensorInnerPointwise (I := I) (M := M) g r (s + 1) b
            (chartRSTwist (I := I) (M := M) α b r (s + 1) T)
            (chartRSTwist (I := I) (M := M) α b r (s + 1) T) :=
  chartTrivializationNorm_le_const_mul_tensorInnerPointwise_chartRSTwist_on_pouTsupport
    (I := I) (M := M) g r (s + 1) α

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [CompactSpace M] [I.Boundaryless] in
lemma tensorInnerPointwise_chartRSTwist_succ_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (T : TensorRSModel r (s + 1) ℝ E) :
    0 ≤ tensorInnerPointwise (I := I) (M := M) g r (s + 1) b
      (chartRSTwist (I := I) (M := M) α b r (s + 1) T)
      (chartRSTwist (I := I) (M := M) α b r (s + 1) T) := by
  exact (chartTensorInnerPointwise_rs_model_nonneg
      (I := I) (M := M) g r (s + 1) α hb T).trans
    (le_of_eq (chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
      (I := I) (M := M) g r (s + 1) α hb T T))

end HeadlineGradientNormComparison

section CombinedGradient

variable [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [InnerProductSpace ℝ E] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem
    chartTrivializationNorm_section_grad_le_const_mul_chartTensorInner_rs_model_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E,
          ‖T‖ ^ 2 ≤ K * chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T T) ∧
      (∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r (s + 1) ℝ E,
          ‖T‖ ^ 2 ≤ K * chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r (s + 1) α b T T) := by
  classical
  obtain ⟨K₀, hK₀_nn, h₀⟩ :=
    chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_pouTsupport
      (I := I) (M := M) g r s α
  obtain ⟨K₁, hK₁_nn, h₁⟩ :=
    chartTrivializationNorm_grad_le_const_mul_chartTensorInnerPointwise_rs_succ_model_on_pouTsupport
      (I := I) (M := M) g r s α
  refine ⟨K₀ + K₁, add_nonneg hK₀_nn hK₁_nn, ?_, ?_⟩
  · intro b hb T
    have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
      pouTsupport_subset_baseSet (I := I) (M := M) α hb
    have hQ_nn : 0 ≤ chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b T T :=
      chartTensorInnerPointwise_rs_model_nonneg
        (I := I) (M := M) g r s α hb_base T
    exact (h₀ b hb T).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₁_nn) hQ_nn)
  · intro b hb T
    have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
      pouTsupport_subset_baseSet (I := I) (M := M) α hb
    have hQ_nn : 0 ≤ chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r (s + 1) α b T T :=
      chartTensorInnerPointwise_rs_model_nonneg
        (I := I) (M := M) g r (s + 1) α hb_base T
    exact (h₁ b hb T).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₀_nn) hQ_nn)

omit [InnerProductSpace ℝ E] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem
    chartTrivializationNorm_section_grad_le_const_mul_tensorInner_chartRSTwist_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E,
          ‖T‖ ^ 2 ≤ K * tensorInnerPointwise (I := I) (M := M) g r s b
            (chartRSTwist (I := I) (M := M) α b r s T)
            (chartRSTwist (I := I) (M := M) α b r s T)) ∧
      (∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r (s + 1) ℝ E,
          ‖T‖ ^ 2 ≤ K * tensorInnerPointwise (I := I) (M := M) g r (s + 1) b
            (chartRSTwist (I := I) (M := M) α b r (s + 1) T)
            (chartRSTwist (I := I) (M := M) α b r (s + 1) T)) := by
  classical
  obtain ⟨K, hK_nn, h_sec, h_grad⟩ :=
    chartTrivializationNorm_section_grad_le_const_mul_chartTensorInner_rs_model_on_pouTsupport
      (I := I) (M := M) g r s α
  refine ⟨K, hK_nn, ?_, ?_⟩
  · intro b hb T
    have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
      pouTsupport_subset_baseSet (I := I) (M := M) α hb
    exact (h_sec b hb T).trans
      (mul_le_mul_of_nonneg_left
        (le_of_eq (chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
          (I := I) (M := M) g r s α hb_base T T)) hK_nn)
  · intro b hb T
    have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
      pouTsupport_subset_baseSet (I := I) (M := M) α hb
    exact (h_grad b hb T).trans
      (mul_le_mul_of_nonneg_left
        (le_of_eq (chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
          (I := I) (M := M) g r (s + 1) α hb_base T T)) hK_nn)

end CombinedGradient

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end

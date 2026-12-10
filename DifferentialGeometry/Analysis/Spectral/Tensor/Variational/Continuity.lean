module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousOn
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.FrameInvariance
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.MetricLowering

@[expose] public section

section

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (tensorInnerPointwise_zero_left)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Variational




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma tensorCovDerivPointwiseInner_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) {x : M} (hx : x ∉ tsupport S.toFun) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x = 0 := by
  unfold tensorCovDerivPointwiseInner
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hSi : CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) = 0 :=
    CovariantGradient.tensorCovDerivAt_eq_zero_off_tsupport (I := I) (M := M) g r s S
      hx ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
  rw [hSi, TensorRSSpace.toModel_zero, tensorInnerPointwise_zero_left]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    HasCompactSupport
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) := by
  refine IsCompact.of_isClosed_subset S.hasCompactSupport (isClosed_tsupport _) ?_
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hx_notsupp
  exact hx (tensorCovDerivPointwiseInner_eq_zero_off_tsupport
    (I := I) (M := M) g r s S T hx_notsupp)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_tsupport_subset_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    tsupport (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) ⊆
      tsupport S.toFun := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hx_notsupp
  exact hx (tensorCovDerivPointwiseInner_eq_zero_off_tsupport
    (I := I) (M := M) g r s S T hx_notsupp)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_tsupport_subset_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    tsupport (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) ⊆
      tsupport T.toFun := by
  have hswap : tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T =
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s T S := by
    funext x
    exact tensorCovDerivPointwiseInner_symm (I := I) (M := M) g r s S T x
  rw [hswap]
  exact tensorCovDerivPointwiseInner_tsupport_subset_left
    (I := I) (M := M) g r s T S




end DifferentialGeometry.Analysis.Spectral.Tensor.Variational

end

end

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (lowerAllUpperIndices
    lowerAllUpperIndices_apply
    separableFormAt
    separableFormAt_apply
    tensorInnerPointwise)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Variational




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDeriv_chartBasis_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun b : M =>
        TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun y : M => TensorRSSpace r s I y) b
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  set covLC := tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
  have hcovLC_inst : CovariantDerivative.ContMDiffCovariantDerivative covLC ∞ :=
    inferInstance
  have hop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun b : M => (⟨b, covLC.toFun (fun y : M => S.toSection y) b⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
          fun b : M => TangentSpace I b →L[ℝ] TensorRSSpace r s I b)) Set.univ :=
    hcovLC_inst.contMDiff.contMDiff (σ := fun y : M => S.toSection y)
      (S.toSection.contMDiff.contMDiffOn)
  have hX_on : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    have := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α i
    exact this
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hcov_at : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun b : M => (⟨b, covLC.toFun (fun y : M => S.toSection y) b⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
          fun b : M => TangentSpace I b →L[ℝ] TensorRSSpace r s I b)) x₀ :=
    hop.contMDiffAt (Filter.univ_mem)
  have hX_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)) x₀ :=
    (hX_on x₀ hx₀).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx₀)
  exact hcov_at.clm_bundle_apply hX_at

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDeriv_chartBasis_trivImage_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))⟩).2)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hsection := tensorCovDeriv_chartBasis_contMDiffOn (I := I) (M := M) g r s S α i
  have hbase_eq : (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet =
        (trivializationAt E (TangentSpace I) α).baseSet := by
    change ((trivializationAt (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
        ((trivializationAt (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x) α).baseSet) =
          (trivializationAt E (TangentSpace I) α).baseSet
    change (trivializationAt E (TangentSpace I) α).baseSet ∩
          (trivializationAt E (TangentSpace I) α).baseSet =
            (trivializationAt E (TangentSpace I) α).baseSet
    exact Set.inter_self _
  rw [← hbase_eq]
  rw [← Bundle.Trivialization.contMDiffOn_section_baseSet_iff
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α)]
  rw [hbase_eq]
  exact hsection

private noncomputable def separableFormBundleSectionLocal
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (φ_first : Fin r → Fin (Module.finrank ℝ E)) :
    M → TotalSpace (Tensor0SModel r ℝ E) (fun y : M => Tensor0SSpace r I y) :=
  fun b => TotalSpace.mk' (Tensor0SModel r ℝ E)
    (E := fun y : M => Tensor0SSpace r I y) b
    (Tensor0SSpace.ofModel
      (separableFormAt (I := I) (M := M) g b r
        (fun k : Fin r =>
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
            (I := I) (M := M) α b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k)))))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem trivializationAt_separableFormBundleSectionLocal_eval_basis
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (φ_first : Fin r → Fin (Module.finrank ℝ E)) {b : M}
    (ψ : Fin r → Fin (Module.finrank ℝ E)) :
    (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α
        (separableFormBundleSectionLocal (I := I) (M := M) g r α φ_first b)).2
        (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)) =
      ∏ k : Fin r,
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b (φ_first k) (ψ k) := by
  unfold separableFormBundleSectionLocal
  change ((separableFormAt (I := I) (M := M) g b r
        (fun k : Fin r =>
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
            (I := I) (M := M) α b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k)))).compContinuousLinearMap
        (fun _ : Fin r =>
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
            (I := I) (M := M) α b))
      (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [separableFormAt_apply]
  refine Finset.prod_congr rfl ?_
  intro k _
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma contMDiffOn_separableFormBundleSectionLocal
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (φ_first : Fin r → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (separableFormBundleSectionLocal (I := I) (M := M) g r α φ_first)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  set e : Trivialization (Tensor0SModel r ℝ E)
    (Bundle.TotalSpace.proj :
      Bundle.TotalSpace (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) → M) :=
    trivializationAt (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) α
  have hbaseSet_eq : e.baseSet = (trivializationAt E (TangentSpace I) α).baseSet := rfl
  have h_iff := e.contMDiffOn_section_baseSet_iff (IB := I) (n := ∞)
    (s := fun b => Tensor0SSpace.ofModel
      (separableFormAt (I := I) (M := M) g b r
        (fun k : Fin r =>
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
            (I := I) (M := M) α b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k)))))
  rw [hbaseSet_eq] at h_iff
  refine h_iff.mpr ?_
  refine DifferentialGeometry.Geometry.Metric.Coordinates.contMDiffOn_into_tensor0SModel_of_eval_basisTuple
    (I := I) (M := M) _ ?_
  intro ψ
  have h_prod_smooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ∏ k : Fin r,
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b (φ_first k) (ψ k))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    refine contMDiffOn_finsetProd (fun k _ => ?_)
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g α (φ_first k) (ψ k)
  refine h_prod_smooth.congr (fun b _hb => ?_)
  exact trivializationAt_separableFormBundleSectionLocal_eval_basis
    (I := I) (M := M) g r α φ_first ψ

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma contMDiffOn_lower_chartCov_at_basis
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : Fin (Module.finrank ℝ E))
    (φ : Fin (r + s) → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => lowerAllUpperIndices (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))
        (fun j : Fin (r + s) =>
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
            (I := I) (M := M) α b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ j))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h_sep_smooth_at :
      ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
        (separableFormBundleSectionLocal (I := I) (M := M) g r α
          (fun k : Fin r => φ (Fin.castAdd s k)))
        x₀ :=
    (contMDiffOn_separableFormBundleSectionLocal (I := I) (M := M) g r α
      (fun k : Fin r => φ (Fin.castAdd s k))).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx₀)
  have h_S_smooth_on := tensorCovDeriv_chartBasis_contMDiffOn
    (I := I) (M := M) g r s S α i
  have h_S_smooth_at :
      ContMDiffAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun b : M =>
          TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun y : M => TensorRSSpace r s I y) b
            (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))) x₀ :=
    h_S_smooth_on.contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx₀)
  have h_applied : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun b : M =>
        TotalSpace.mk' (Tensor0SModel s ℝ E)
          (E := fun y : M => Tensor0SSpace s I y) b
          ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
              CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))
            (Tensor0SSpace.ofModel
              (separableFormAt (I := I) (M := M) g b r
                (fun k : Fin r =>
                  DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
                    (I := I) (M := M) α b
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ (Fin.castAdd s k)))))))) x₀ :=
    ContMDiffAt.clm_bundle_apply (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
      (F₁ := Tensor0SModel r ℝ E) (F₂ := Tensor0SModel s ℝ E)
      (E₁ := fun y : M => Tensor0SSpace r I y)
      (E₂ := fun y : M => Tensor0SSpace s I y)
      (IM := I) (IB := I)
      (b := id)
      (ϕ := fun b : M =>
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))
      (v := fun b : M =>
        Tensor0SSpace.ofModel
          (separableFormAt (I := I) (M := M) g b r
            (fun k : Fin r =>
              DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
                (I := I) (M := M) α b
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ (Fin.castAdd s k))))))
      h_S_smooth_at h_sep_smooth_at
  have h_tangent_smooth_at : ∀ j : Fin s,
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (φ (Fin.natAdd r j)) b)) x₀ := by
    intro j
    exact (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α (φ (Fin.natAdd r j))).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx₀)
  have h_eval := Multilinear.Bundle.contMDiffAt_section_apply (I := I) (M := M)
    (T := fun b : M =>
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))
        (Tensor0SSpace.ofModel
          (separableFormAt (I := I) (M := M) g b r
            (fun k : Fin r =>
              DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
                (I := I) (M := M) α b
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ (Fin.castAdd s k)))))))
    h_applied
    (v := fun (j : Fin s) (b : M) =>
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (φ (Fin.natAdd r j)) b)
    h_tangent_smooth_at
  refine h_eval.congr_of_eventuallyEq ?_
  filter_upwards with b
  rw [lowerAllUpperIndices_apply]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma contMDiffOn_loweredCompose_chartCov
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  refine DifferentialGeometry.Geometry.Metric.Coordinates.contMDiffOn_into_tensor0SModel_of_eval_basisTuple
    (I := I) (M := M) _ ?_
  intro φ
  refine ContMDiffOn.congr ?_ (fun b _ =>
    (DifferentialGeometry.Geometry.Metric.PointwiseInner.loweredCompose_chartModelBasis_eq_lowerAllUpperIndices
      (I := I) (M := M) g r s α b
      (TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))) φ).symm)
  exact contMDiffOn_lower_chartCov_at_basis (I := I) (M := M) g r s S α i φ

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma continuousOn_loweredCompose_chartCov
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
      (trivializationAt E (TangentSpace I) α).baseSet :=
  (contMDiffOn_loweredCompose_chartCov (I := I) (M := M) g r s S α i).continuousOn

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma continuousOn_tensorInnerPointwise_chartCov
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun b : M => tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hSα := continuousOn_loweredCompose_chartCov (I := I) (M := M) g r s S α i
  have hTα := continuousOn_loweredCompose_chartCov (I := I) (M := M) g r s T α j
  have hchart :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.chartTensorInnerPointwise_continuousOn
      (I := I) (M := M) g α r s
      (fun b : M => TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))
      (fun b : M => TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)))
      hSα hTα
  refine ContinuousOn.congr hchart ?_
  intro b hb
  exact tensorInnerPointwise_bridge_identity
    (I := I) (M := M) g α r s hb
    (TensorRSSpace.toModel
      (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))
    (TensorRSSpace.toModel
      (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma chartTensorCovDerivPointwiseInner_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    ContinuousOn
      (chartTensorCovDerivPointwiseInner (I := I) (M := M) g α r s S T)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  unfold chartTensorCovDerivPointwiseInner
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · exact (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart.chartGramMatrix_inv_entry_contMDiffOn (I := I) (M := M) g α i j).continuousOn
  · exact continuousOn_tensorInnerPointwise_chartCov (I := I) (M := M) g r s S T α i j

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    Continuous (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) x).baseSet :=
    (trivializationAt E (TangentSpace I) x).open_baseSet
  have h_chart_cont := chartTensorCovDerivPointwiseInner_continuousOn
    (I := I) (M := M) g r s S T x
  have h_cong : ∀ b ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T b =
        chartTensorCovDerivPointwiseInner (I := I) (M := M) g x r s S T b := by
    intro b hb
    exact (chartTensorCovDerivPointwiseInner_eq_tensorCovDerivPointwiseInner
      (I := I) (M := M) g x r s S T hb).symm
  have h_local : ContinuousOn
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T)
      (trivializationAt E (TangentSpace I) x).baseSet :=
    h_chart_cont.congr h_cong
  exact h_local.continuousAt (hOpen.mem_nhds hx_base)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorCovDerivPointwiseInner_integrable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    MeasureTheory.Integrable
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have : MeasureTheory.IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (tensorCovDerivPointwiseInner_continuous
      (I := I) (M := M) g r s S T).integrable_of_hasCompactSupport
    (tensorCovDerivPointwiseInner_hasCompactSupport
      (I := I) (M := M) g r s S T)




end DifferentialGeometry.Analysis.Spectral.Tensor.Variational

end

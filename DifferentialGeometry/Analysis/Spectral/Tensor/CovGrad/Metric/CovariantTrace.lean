module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
public import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.ContinuousLinearMap
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.FiberFromModel
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ)
    [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

noncomputable def contractCcTensor (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensor g (1 + r) (s + 1) → SmoothCcTensor g r s :=
  fun T =>
    { toSection :=
        DifferentialGeometry.Geometry.TensorField.Algebra.contractTensorRSField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          (n := ∞) r s T.toSection
      hasCompactSupport := by
        refine HasCompactSupport.of_support_subset_isCompact T.hasCompactSupport ?_
        intro x hx
        rw [Function.mem_support] at hx
        by_contra hxnot
        apply hx
        have hTzero : TensorRSSpace.toModel (T.toSection x) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y : M => TensorRSSpace.toModel (T.toSection y)) hxnot
        have hxz : T.toSection x = 0 := by
          have h0 := TensorRSSpace.toModel_zero (I := I) (r := 1 + r) (s := s + 1) (x := x)
          exact (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective (hTzero.trans h0.symm)
        change TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.TensorField.Algebra.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s x
              (T.toSection x)) = 0
        rw [hxz, ContinuousLinearMap.map_zero, TensorRSSpace.toModel_zero] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem contractCcTensor_toSection_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g (1 + r) (s + 1)) (x : M) :
    (contractCcTensor (I := I) (M := M) g r s T).toSection x =
      DifferentialGeometry.Geometry.TensorField.Algebra.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s x
        (T.toSection x) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
@[simp] theorem contractCcTensor_zero (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    contractCcTensor (I := I) (M := M) g r s (0 : SmoothCcTensor g (1 + r) (s + 1)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [contractCcTensor_toSection_apply, SmoothCcTensor.toSection_zero,
    ContMDiffSection.coe_zero, Pi.zero_apply, ContinuousLinearMap.map_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem contractCcTensor_add (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T₁ T₂ : SmoothCcTensor g (1 + r) (s + 1)) :
    contractCcTensor (I := I) (M := M) g r s (T₁ + T₂) =
      contractCcTensor (I := I) (M := M) g r s T₁ + contractCcTensor (I := I) (M := M) g r s
        T₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [contractCcTensor_toSection_apply, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply, ContinuousLinearMap.map_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem contractCcTensor_smul (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (T : SmoothCcTensor g (1 + r) (s + 1)) :
    contractCcTensor (I := I) (M := M) g r s (c • T) =
      c • contractCcTensor (I := I) (M := M) g r s T := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [contractCcTensor_toSection_apply, SmoothCcTensor.toSection_smul,
    ContMDiffSection.coe_smul, Pi.smul_apply, ContinuousLinearMap.map_smul]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency true in
private lemma riemannianFiberNormSq_eq_bundle_norm_sq_gen
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (z : TensorRSSpace r s I x) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    riemannianFiberNormSq (I := I) (M := M) g r s x z = ‖z‖ ^ 2 := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have h_inner :
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g r s x z z : ℝ) =
        riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM_apply]
    exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x z).symm
  have hself : (inner ℝ z z : ℝ) =
      riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [← h_inner]; rfl
  rw [← hself, real_inner_self_eq_norm_sq]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency true in
theorem riemannianFiberNormSq_tensorRS_clm_apply_le
    (g : SmoothRiemannianMetric I M) (r₁ s₁ r₂ s₂ : ℕ) (x : M)
    (φ : TensorRSSpace r₁ s₁ I x →L[ℝ] TensorRSSpace r₂ s₂ I x) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ v : TensorRSSpace r₁ s₁ I x,
      riemannianFiberNormSq (I := I) (M := M) g r₂ s₂ x (φ v) ≤
        Cφ * riemannianFiberNormSq (I := I) (M := M) g r₁ s₁ x v := by
  let instSource : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r₁ s₁ I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r₁ s₁
  let instTarget : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r₂ s₂ I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r₂ s₂
  obtain ⟨Cφ, hCφ, hbound⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.exists_norm_sq_clm_apply_le φ
  refine ⟨Cφ, hCφ, fun v => ?_⟩
  rw [riemannianFiberNormSq_eq_bundle_norm_sq_gen (I := I) (M := M) g r₂ s₂ x (φ v),
    riemannianFiberNormSq_eq_bundle_norm_sq_gen (I := I) (M := M) g r₁ s₁ x v]
  exact hbound v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
theorem riemannianFiberNormSq_contract_trace_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ T : TensorRSSpace (1 + r) (s + 1) I x,
      riemannianFiberNormSq (I := I) (M := M) g r s x
          (DifferentialGeometry.Geometry.TensorField.Algebra.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s x T) ≤
        Cφ * riemannianFiberNormSq (I := I) (M := M) g (1 + r) (s + 1) x T :=
  riemannianFiberNormSq_tensorRS_clm_apply_le (I := I) (M := M) g (1 + r) (s + 1) r s x
    (DifferentialGeometry.Geometry.TensorField.Algebra.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompleteSpace E] in
theorem riemannianFiberNormSq_contractCcTensor_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ T : SmoothCcTensor g (1 + r) (s + 1),
      riemannianFiberNormSq (I := I) (M := M) g r s x
          ((contractCcTensor (I := I) (M := M) g r s T).toSection x) ≤
        Cφ * riemannianFiberNormSq (I := I) (M := M) g (1 + r) (s + 1) x (T.toSection x) := by
  obtain ⟨Cφ, hCφ, hbound⟩ := riemannianFiberNormSq_contract_trace_le (I := I) (M := M) g r s x
  refine ⟨Cφ, hCφ, fun T => ?_⟩
  rw [contractCcTensor_toSection_apply]
  exact hbound (T.toSection x)

end Spectral
end Analysis
end DifferentialGeometry

end

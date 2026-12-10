module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.MetricLowering

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise)
open DifferentialGeometry

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry

private local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E] {n : ℕ} :
    NormedSpace ℝ (DifferentialGeometry.Geometry.TensorField.Tensor0SModel n ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensor0SModelNormedSpace n

namespace Tensor


open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance {n : ℕ} :
    NormedAddCommGroup (Tensor0SModel n ℝ E) := inferInstance

omit [IsManifold I ∞ M] in
lemma contMDiffOn_eval_basisTuple_of_into_tensor0SModel
    {n : ℕ} {U : Set M} {Φ : M → Tensor0SModel n ℝ E}
    (hΦ : ContMDiffOn I 𝓘(ℝ, Tensor0SModel n ℝ E) ∞ Φ U)
    (φ : Fin n → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => Φ b (fun k : Fin n => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k))) U := by
  set evalCLM :
      Tensor0SModel n ℝ E →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
      (fun k : Fin n => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)) with hevalCLM
  have heq : (fun b : M => Φ b (fun k : Fin n => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
      = fun b : M => evalCLM (Φ b) := by
    funext b
    rfl
  rw [heq]
  exact evalCLM.contMDiff.comp_contMDiffOn hΦ

theorem chartTensorInnerPointwise_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (r s : ℕ)
    (T S : M → TensorRSModel r s ℝ E)
    (hT : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b (T b))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hS : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b (S b))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.chartTensorInnerPointwise
        (I := I) (M := M) g α r s b (T b) (S b))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hsmooth :
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => chartTensorInnerPointwise0s
          (I := I) (M := M) (r + s) g α b
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b (T b))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b (S b)))
        (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.chartTensorInnerPointwise_0s_contMDiffOn_smooth_args
      (I := I) (M := M) g α (r + s)
      (fun b => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b (T b))
      (fun b => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b (S b))
      (fun φ => contMDiffOn_eval_basisTuple_of_into_tensor0SModel
        (I := I) (M := M) hT φ)
      (fun φ => contMDiffOn_eval_basisTuple_of_into_tensor0SModel
        (I := I) (M := M) hS φ)
  exact hsmooth

theorem chartLocal_contMDiff_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T S : ∀ y : M, TensorRSSpace r s I y) (α : M)
    (hTα : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b)))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hSα : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        tensorInnerPointwise (I := I) (M := M) g r s b
          (TensorRSSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
            (T b))
          (TensorRSSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
            (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hbridge : ∀ b ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b))
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.chartTensorInnerPointwise (I := I) (M := M) g α r s b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b))
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)) := by
    intro b hb
    exact DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorInnerPointwise_bridge_identity
      (I := I) (M := M) g α r s hb _ _
  refine ContMDiffOn.congr ?_ hbridge
  exact chartTensorInnerPointwise_contMDiffOn
    (I := I) (M := M) g α r s
    (fun b : M => TensorRSSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
        (T b))
    (fun b : M => TensorRSSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
        (S b))
    hTα hSα


end Tensor
end DifferentialGeometry

namespace TensorRSBundle

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T S : ∀ y : M, TensorRSSpace r s I y)
    (hT_charts : ∀ α : M, ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b)))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hS_charts : ∀ α : M, ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiff I 𝓘(ℝ) ∞ (fun b : M =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b))
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b))) := by
  intro b
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) b).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ b
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) b).baseSet :=
    (trivializationAt E (TangentSpace I) b).open_baseSet
  have hLocal :=
    DifferentialGeometry.Tensor.chartLocal_contMDiff_inner_of_smooth_sections
      (I := I) (M := M) g r s T S b (hT_charts b) (hS_charts b)
  exact hLocal.contMDiffAt (hOpen.mem_nhds hb_base)

end TensorRSBundle

namespace DifferentialGeometry
namespace Tensor

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensorInnerPointwise_contMDiff_of_mdiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
      (fun x : M => TensorRSSpace r s I x)⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (fun b : M =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel (T b))
        (TensorRSSpace.toModel (S b))) :=
  TensorRSBundle.contMDiff_inner_of_smooth_sections
    (I := I) (M := M) g r s
    (fun b : M => T b) (fun b : M => S b)
    (fun α : M =>
      DifferentialGeometry.Geometry.Metric.PointwiseInner.contMDiffOn_loweredCompose
        (I := I) (M := M) g r s T α)
    (fun α : M =>
      DifferentialGeometry.Geometry.Metric.PointwiseInner.contMDiffOn_loweredCompose
        (I := I) (M := M) g r s S α)

theorem tensorInnerPointwise_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    ContMDiff I 𝓘(ℝ) ∞ (fun b : M =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel (S.toSection b))
        (TensorRSSpace.toModel (T.toSection b))) :=
  tensorInnerPointwise_contMDiff_of_mdiff
    (I := I) (M := M) g r s S.toSection T.toSection

end Tensor
end DifferentialGeometry

end

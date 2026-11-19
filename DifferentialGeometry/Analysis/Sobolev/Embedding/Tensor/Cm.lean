module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ManifoldC0
public import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.FiberNorm.FiberNormRiemannianBridge
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.HigherOrder

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Analysis.Sobolev

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

noncomputable local instance tensorSobolevEmbeddingRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem tensorPouSobolevHilbert_embedding_Ck
    [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {r s k m : ℕ}
    (h_super : 2 * k > Module.finrank ℝ E + 2 * m) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : SmoothCcTensor g r s) (x : M),
        ‖T.toSection x‖ ≤
          C *
            ‖SmoothCcTensor.toHs (g := g) (r := r) (s := s) (2 * k) T‖ :=
  tensorPouSobolevHilbert_embedding_Ck_gNorm (I := I) (M := M) g r s k m h_super

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorFiberNorm_sq_le_chartCenterComponents
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (T : SmoothCcTensor g r s) (x : M) :
    ‖T.toSection x‖ ^ 2 ≤
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.midxPairCard
          (E := E) r s *
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorChartBasisNormConstant
          (E := E) r s) ^ 2 *
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorChartComponentRaw
              (I := I) (M := M) g r s T x Idx Jdx x) ^ 2 := by
  classical
  set Tmod : TensorRSModel r s ℝ E :=
    TensorRSSpace.toModel (𝕜 := ℝ) (I := I) (T.toSection x) with hTmod_def
  have h_norm_eq : ‖T.toSection x‖ = ‖Tmod‖ := rfl
  have h_raw_eq : ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
      (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorChartComponentProjection
          (E := E) r s Idx Jdx Tmod =
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorChartComponentRaw
          (I := I) (M := M) g r s T x Idx Jdx x := by
    intro Idx Jdx
    rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorChartComponentRaw_def]
    congr 1
    symm
    rw [hTmod_def]
    exact DifferentialGeometry.Analysis.Sobolev.HebeyBlock.triv_eq_toModel_at_chartCenter
      (I := I) r s x (T.toSection x)
  have h_alg :=
    Analysis.Parabolic.TensorSpectral.tensorRSModel_norm_sq_le_sum_projection_sq
      (E := E) r s Tmod
  rw [h_norm_eq]
  refine h_alg.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl (fun Idx _ => ?_)
  refine Finset.sum_congr rfl (fun Jdx _ => ?_)
  rw [h_raw_eq Idx Jdx]

end DifferentialGeometry.Analysis.Sobolev

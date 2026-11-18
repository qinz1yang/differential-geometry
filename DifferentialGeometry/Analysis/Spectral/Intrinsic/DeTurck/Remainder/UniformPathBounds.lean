module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.Basic
public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem deTurckSmoothN_zero (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ) {δ : ℝ}
    (hδ : δ < 1)
    (hb : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    deTurckSmoothN (I := I) (M := M) g₀ g_bg a (0 : SmoothCcTensor g₀ 0 2) hδ hb =
      smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
        (deTurckRHSSection (I := I) g_bg g₀) := by
  have hrem : smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
      (deTurckSmoothRemainder (I := I) g₀ g_bg (0 : SmoothCcTensor g₀ 0 2) hδ hb) =
      smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
        (deTurckRHSSection (I := I) g_bg g₀) := by
    have hzero : deTurckSmoothRemainder (I := I) g₀ g_bg (0 : SmoothCcTensor g₀ 0 2) hδ hb =
        deTurckRHSSection (I := I) g_bg g₀ := by
      have hg : tensorSectionRealizeMetric (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) hδ hb = g₀ := by
        refine SmoothRiemannianMetric.ext_inner (fun x v w => ?_)
        rw [tensorSectionRealizeMetric_inner, ccTensorBilinSymm_apply,
          ccTensorBilin_zero, ccTensorBilin_zero]
        ring
      have hlap :
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 (0 : SmoothCcTensor g₀ 0 2)).toSection = 0 := by
        rw [rawTensorConnLapSmooth_zero]
        rfl
      refine SmoothCcTensor.ext ?_
      change
        (deTurckRHSSection (I := I) g_bg
            (tensorSectionRealizeMetric (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)
              hδ hb)).toSection -
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 (0 : SmoothCcTensor g₀ 0 2)).toSection =
        (deTurckRHSSection (I := I) g_bg g₀).toSection
      rw [hlap, sub_zero]
      exact congrArg
        (fun h : SmoothRiemannianMetric I M => (deTurckRHSSection (I := I) g_bg h).toSection) hg
    rw [hzero]
  refine Eq.trans ?_ hrem
  exact TensorHs.ext (funext fun _ => rfl)

end DifferentialGeometry.Analysis.Spectral

namespace DifferentialGeometry.Analysis.Spectral

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal BigOperators
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem deTurckSmoothRemainder_zero (g₀ g_bg : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : δ < 1)
    (hb : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    deTurckSmoothRemainder (I := I) g₀ g_bg (0 : SmoothCcTensor g₀ 0 2) hδ hb =
      deTurckRHSSection (I := I) g_bg g₀ := by
  have hg := realizeMetric_zero (I := I) (M := M) g₀ hδ hb
  have hlap :
      (rawTensorConnLapSmooth (I := I) g₀ 0 2 (0 : SmoothCcTensor g₀ 0 2)).toSection = 0 := by
    rw [rawTensorConnLapSmooth_zero]
    rfl
  refine SmoothCcTensor.ext ?_
  change
    (deTurckRHSSection (I := I) g_bg
        (tensorSectionRealizeMetric (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)
          hδ hb)).toSection -
      (rawTensorConnLapSmooth (I := I) g₀ 0 2 (0 : SmoothCcTensor g₀ 0 2)).toSection =
    (deTurckRHSSection (I := I) g_bg g₀).toSection
  rw [hlap, sub_zero]
  exact congrArg
    (fun h : SmoothRiemannianMetric I M => (deTurckRHSSection (I := I) g_bg h).toSection) hg

end DifferentialGeometry.Analysis.Spectral

end

module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.Basic
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.Symmetrization
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

public section

noncomputable section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem rawConnLap_ccTensor02Symm
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) =
      ccTensor02Symm (I := I) (M := M) g₀ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) :=
  DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.rawTensorConnLapSmooth_ccTensor02Symm
    (I := I) (M := M) g₀ S

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem bilinSymm_sec_congr
    {g₁ g₂ : SmoothRiemannianMetric I M}
    (S₁ : SmoothCcTensor g₁ 0 2) (S₂ : SmoothCcTensor g₂ 0 2)
    (hsec : S₁.toSection = S₂.toSection)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g₁ S₁ x v w =
      ccTensorBilinSymm (I := I) g₂ S₂ x v w := by
  have hmodel : ∀ (a b : TangentSpace I x),
      MetricRealization.Reconstruction.ccTensorModel (I := I) g₁ S₁ x ![a, b] =
        MetricRealization.Reconstruction.ccTensorModel (I := I) g₂ S₂ x ![a, b] := by
    intro a b
    unfold MetricRealization.Reconstruction.ccTensorModel
    rw [DifferentialGeometry.Geometry.TensorField.Mixed.ccTensorMultilinear_apply, DifferentialGeometry.Geometry.TensorField.Mixed.ccTensorMultilinear_apply, hsec]
  rw [ccTensorBilinSymm_apply, ccTensorBilinSymm_apply,
    MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorBilin_apply,
    MetricRealization.Reconstruction.ccTensorBilin_apply, hmodel v w, hmodel w v]

omit [SigmaCompactSpace M] in
theorem deTurck_rem_repr
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ S) δ)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g₀
        (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
            (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
            (gFibreOpBound_ccTensor02Symm (I := I) (M := M) g₀ S hδ) +
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w =
      Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
        (tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ) x v w := by
  have hlap : ccTensorBilinSymm (I := I) g₀
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w =
      ccTensorBilinSymm (I := I) g₀
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
          (ccTensor02Symm (I := I) (M := M) g₀ S)) x v w := by
    rw [rawConnLap_ccTensor02Symm (I := I) (M := M) g₀ S,
      ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w]
  rw [DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.ccBilinSymm_add (I := I) (M := M) g₀
      (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
        (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
        (gFibreOpBound_ccTensor02Symm (I := I) (M := M) g₀ S hδ))
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w,
    hlap,
    ← DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.ccBilinSymm_add (I := I) (M := M) g₀
      (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
        (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
        (gFibreOpBound_ccTensor02Symm (I := I) (M := M) g₀ S hδ))
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
        (ccTensor02Symm (I := I) (M := M) g₀ S)) x v w]
  set gDT := tensorSectionRealizeMetric (I := I) g₀
    (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
    (gFibreOpBound_ccTensor02Symm (I := I) (M := M) g₀ S hδ) with hgDT_def
  set R : SmoothCcTensor g₀ 0 2 :=
    { toSection := (Parabolic.DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg gDT).toSection
      hasCompactSupport := (Parabolic.DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg gDT).hasCompactSupport }
    with hR_def
  have hsum_eq : deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
      (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
      (gFibreOpBound_ccTensor02Symm (I := I) (M := M) g₀ S hδ) +
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
        (ccTensor02Symm (I := I) (M := M) g₀ S) = R := by
    rw [deTurckSmoothRemainder, sub_add_cancel]
  rw [hsum_eq,
    bilinSymm_sec_congr R (Parabolic.DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) g_bg gDT)
      (by rw [hR_def, Parabolic.DeTurckRicci.RHS.deTurckRHSSectionBackground_toSection]) x v w]
  have hreal : gDT = tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ :=
    tensorSectionRealizeMetric_ccTensor02Symm_eq (I := I) g₀ S hδ_lt hδ hδ_lt
      (gFibreOpBound_ccTensor02Symm (I := I) (M := M) g₀ S hδ)
  rw [← hreal]
  exact Parabolic.DeTurckRicci.RHS.deTurckRHSSection_ccTensorBilinSymm_eq_deTurckRicciRHS
    (I := I) g_bg gDT x v w

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition

end

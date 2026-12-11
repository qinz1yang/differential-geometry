module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.PartialForcing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInjectivity

@[expose] public section

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

omit [BoundarylessManifold I M] in
theorem smoothHs_inj (g : SmoothRiemannianMetric I M) (σ : ℝ) :
    Function.Injective (smoothCcToTensorHs (I := I) (M := M) g σ) := by
  intro S T hST
  apply ccToHs_injective (I := I) (M := M) g 2 σ
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  have hi := congrArg (fun u => u.coeff i) hST
  simpa only [Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff, smoothCcToTensorHs_coeff] using hi

omit [BoundarylessManifold I M] in
theorem deTurckSmoothRemainderTensorHs_eq_of_smoothCcToTensorHs_eq
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ')
    (hTT' : smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T =
      smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T') :
    deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg a T hδ_lt hδ =
      deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg a T' hδ'_lt hδ' := by
  have hT : T = T' :=
    smoothHs_inj (I := I) (M := M) g₀ ((a : ℝ) + 2) hTT'
  subst T'
  have hg :
      tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ =
        tensorSectionRealizeMetric (I := I) g₀ T hδ'_lt hδ' := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [tensorSectionRealizeMetric_inner, tensorSectionRealizeMetric_inner]
  have hrem :
      deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ =
        deTurckSmoothRemainder (I := I) g₀ g_bg T hδ'_lt hδ' := by
    apply SmoothCcTensor.ext
    change
      (DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg
          (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)).toSection -
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T).toSection =
        (DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg
          (tensorSectionRealizeMetric (I := I) g₀ T hδ'_lt hδ')).toSection -
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T).toSection
    rw [hg]
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [deTurckSmoothN_coeff, deTurckSmoothN_coeff, hrem]

def smoothCore (g₀ : SmoothRiemannianMetric I M) (R : ℝ) :
    Set (lowerState (I := I) (M := M) g₀ 1 R) :=
  FunctionalAnalysis.lowerCore
    (Set.range (smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2)))
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)) R

omit [BoundarylessManifold I M] in
theorem zero_mem_smoothCore (g₀ : SmoothRiemannianMetric I M) {R : ℝ} (hR : 0 ≤ R) :
    (⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR⟩ :
        lowerState (I := I) (M := M) g₀ 1 R) ∈
      smoothCore (I := I) (M := M) g₀ R := by
  change (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) ∈
    Set.range (smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2))
  exact ⟨0, smoothCcToTensorHs_zero (I := I) (M := M) g₀ _⟩

omit [BoundarylessManifold I M] in
theorem smoothCore_dense (g₀ : SmoothRiemannianMetric I M)
    {R : ℝ} (hR : 0 < R) : Dense (smoothCore (I := I) (M := M) g₀ R) := by
  exact FunctionalAnalysis.dense_lowerCore
    (smoothCcToTensorHs_denseRange (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2))
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)) hR

def coreRep (g₀ : SmoothRiemannianMetric I M) {R : ℝ}
    (x : smoothCore (I := I) (M := M) g₀ R) : SmoothCcTensor g₀ 0 2 :=
  Classical.choose x.property

omit [BoundarylessManifold I M] in
theorem coreRep_spec (g₀ : SmoothRiemannianMetric I M) {R : ℝ}
    (x : smoothCore (I := I) (M := M) g₀ R) :
    smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) (coreRep g₀ x) =
      (x.1.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) :=
  Classical.choose_spec x.property

theorem coreSymm_h2 (g₀ : SmoothRiemannianMetric I M) {R : ℝ}
    (x : smoothCore (I := I) (M := M) g₀ R) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1)
      (ccTensor02Symm (I := I) (M := M) g₀ (coreRep g₀ x))‖ ≤ R := by
  have hsymm := norm_smoothCcToTensorHs_ccTensor02Symm_le
    (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) (coreRep g₀ x)
  have hincl := tensorHsInclusion_smoothCcToTensorHs
    (I := I) (M := M) g₀
      (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith) (coreRep g₀ x)
  have hxR :
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith) (x.1.1)‖ ≤ R :=
    x.1.2
  calc
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1)
        (ccTensor02Symm (I := I) (M := M) g₀ (coreRep g₀ x))‖ ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1)
          (coreRep g₀ x)‖ := hsymm
    _ = ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          (smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2)
            (coreRep g₀ x))‖ := by
      rw [hincl]
    _ = ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith) (x.1.1)‖ := by
      rw [coreRep_spec]
    _ ≤ R := hxR

def deTurckRemainderOnSmoothCore (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ} (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ) :
    smoothCore (I := I) (M := M) g₀ R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ) :=
  fun x => deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg (1 : ℕ)
    (ccTensor02Symm (I := I) (M := M) g₀ (coreRep g₀ x)) hδ
    (hreal _ (coreSymm_h2 (I := I) (M := M) g₀ x))

end DifferentialGeometry.Analysis.Spectral

end

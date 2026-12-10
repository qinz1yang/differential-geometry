module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Spectral.Synthesis
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.RemainderDifferenceBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.SpectralEigenSeriesJointGram.JointSmoothness
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem hasDerivWithinAt_tsum {α : Type*} {f : α → ℝ → ℝ} {f' : α → ℝ → ℝ}
    {u : α → ℝ} {s : Set ℝ}
    (hf : ∀ (i : α) (z : ℝ), z ∈ s → HasDerivWithinAt (f i) (f' i z) s z)
    (hf' : ∀ (i : α) (z : ℝ), z ∈ s → ‖f' i z‖ ≤ u i) (hu : Summable u) (hs : Convex ℝ s)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) (hf0 : Summable fun i => f i x₀) {x : ℝ} (hx : x ∈ s) :
    HasDerivWithinAt (fun y => ∑' i, f i y) (∑' i, f' i x) s x := by
  classical
  have hsumf' : Summable fun i => f' i x :=
    Summable.of_norm_bounded hu (fun i => hf' i x hx)
  have hF : ∀ (i : α) (z : ℝ), z ∈ s →
      HasFDerivWithinAt (f i) (ContinuousLinearMap.toSpanSingleton ℝ (f' i z)) s z :=
    fun i z hz => (hf i z hz).hasFDerivWithinAt
  have hFbd : ∀ (i : α) (z : ℝ), z ∈ s →
      ‖ContinuousLinearMap.toSpanSingleton ℝ (f' i z)‖ ≤ u i := by
    intro i z hz
    rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
    exact hf' i z hz
  have hkey := DifferentialGeometry.Analysis.hasFDerivWithinAt_tsum
    hF hFbd hu hs hx₀ hf0 hx
  have hderiv := hkey.hasDerivWithinAt
  have hsumF : Summable fun i => ContinuousLinearMap.toSpanSingleton ℝ (f' i x) := by
    refine Summable.of_norm_bounded hu (fun i => ?_)
    rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
    exact hf' i x hx
  have heval : (∑' i, ContinuousLinearMap.toSpanSingleton ℝ (f' i x)) (1 : ℝ) =
      ∑' i, f' i x := by
    rw [show (∑' i, ContinuousLinearMap.toSpanSingleton ℝ (f' i x)) (1 : ℝ) =
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
          (∑' i, ContinuousLinearMap.toSpanSingleton ℝ (f' i x)) from rfl,
      ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) hsumF]
    refine tsum_congr (fun i => ?_)
    simp [ContinuousLinearMap.apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rwa [heval] at hderiv

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_toSection_congr
    {g₁ g₂ : SmoothRiemannianMetric I M}
    (S₁ : SmoothCcTensor g₁ 0 2) (S₂ : SmoothCcTensor g₂ 0 2)
    (hsec : S₁.toSection = S₂.toSection)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g₁ S₁ x v w = ccTensorBilinSymm (I := I) g₂ S₂ x v w := by
  have hmodel : ∀ (a b : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g₁ S₁ x ![a, b] = Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g₂ S₂ x ![a, b] := by
    intro a b
    unfold Intrinsic.MetricRealization.Reconstruction.ccTensorModel
    rw [DifferentialGeometry.Geometry.TensorField.Mixed.ccTensorMultilinear_apply, DifferentialGeometry.Geometry.TensorField.Mixed.ccTensorMultilinear_apply, hsec]
  rw [ccTensorBilinSymm_apply, ccTensorBilinSymm_apply,
    Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply,
    hmodel v w, hmodel w v]

def eigenBilinScalar (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) : ℝ :=
  ccTensorBilinSymm (I := I) g (eigenSmooth (I := I) (M := M) g i) x v w

omit [BoundarylessManifold I M] in
theorem norm_smoothCcToTensorHs_eigenSmooth (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g σ (eigenSmooth (I := I) (M := M) g i)‖ =
      Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) := by
  classical
  have heq : smoothCcToTensorHs (I := I) (M := M) g σ (eigenSmooth (I := I) (M := M) g i) =
      Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M) (g := g) (r := 0) (s := 2) σ i := by
    refine Tensor.SobolevScale.TensorHs.ext ?_
    funext j
    rw [smoothCcToTensorHs_coeff, Tensor.SobolevScale.tensorHsBasisVec_coeff,
      show SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i) =
          (eigenSmooth (I := I) (M := M) g i : Integration.L2.Hilbert.TensorL2 0 2 g) from SmoothCcTensor.toL2_apply _,
      tensorL2Coeff_ofCompact_eigenSmooth (I := I) (M := M) g j i]
  rw [heq, norm_tensorHsBasisVec (I := I) (M := M) i]

theorem abs_eigenBilinScalar_le (g : SmoothRiemannianMetric I M) (m : ℕ)
    (h_lossy : 2 * Module.finrank ℝ E + 4 ≤ m)
    (x : M) (v w : TangentSpace I x) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      |eigenBilinScalar (I := I) g x v w i| ≤
        C * Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ)) *
          (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    ccTensorBilinSymm_metricCauchySchwarzBound_le_sobolevHsNorm_lossy_order (I := I) (M := M) g m
      h_lossy
  refine ⟨C, hC_pos, fun i => ?_⟩
  have hb := hC (eigenSmooth (I := I) (M := M) g i) x v w
  rw [norm_smoothCcToTensorHs_eigenSmooth (I := I) (M := M) g (m : ℝ) i] at hb
  calc |eigenBilinScalar (I := I) g x v w i|
      = |ccTensorBilinSymm (I := I) g (eigenSmooth (I := I) (M := M) g i) x v w| := rfl
    _ ≤ C * Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ)) *
          Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := hb
    _ = C * Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ)) *
          (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by ring

omit [BoundarylessManifold I M] in
theorem ccTensorBilinSymm_finiteEigenCombo_eq_sum_eigenBilinScalar
    (g : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g (finiteEigenCombo (I := I) (M := M) g F c) x v w =
      ∑ i ∈ F, c i * eigenBilinScalar (I := I) g x v w i := by
  classical
  rw [finiteEigenCombo_eq]
  induction F using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : SmoothCcTensor g 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g 0 2) := by
        rw [zero_smul]
      rw [h0, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul, zero_mul]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Parabolic.RicciLinearization.MetricPerturbationPath.ccTensorBilinSymm_add,
        Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul, ih]
      rfl

theorem ccTensorBilinSymm_eigenSeries_eq
    (g : SmoothRiemannianMetric I M) (u : Integration.L2.Hilbert.TensorL2 0 2 g)
    (hu : ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ vH : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ,
        Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) hσ vH = u)
    (Trep : SmoothCcTensor g 0 2) (hTrep : (Trep : Integration.L2.Hilbert.TensorL2 0 2 g) = u)
    (x : M) (v w : TangentSpace I x)
    (hsummable : Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 =>
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i *
        eigenBilinScalar (I := I) g x v w i)) :
    ccTensorBilinSymm (I := I) g Trep x v w =
      ∑' i, Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i *
        eigenBilinScalar (I := I) g x v w i := by
  classical
  have hpartial : ∀ n,
      ccTensorBilinSymm (I := I) g (spectralPartialSum (I := I) (M := M) g u n) x v w =
        ∑ i ∈ eigenIdxFinset (I := I) (M := M) g n,
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i *
            eigenBilinScalar (I := I) g x v w i := by
    intro n
    rw [spectralPartialSum, ccTensorBilinSymm_finiteEigenCombo_eq_sum_eigenBilinScalar]
  have htend_lhs : Filter.Tendsto
      (fun n => ∑ i ∈ eigenIdxFinset (I := I) (M := M) g n,
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i *
            eigenBilinScalar (I := I) g x v w i)
      Filter.atTop
      (𝓝 (ccTensorBilinSymm (I := I) g Trep x v w)) := by
    have h := tendsto_ccTensorBilinSymm_spectralPartialSum
      (I := I) (M := M) g u hu Trep hTrep x v w
    exact h.congr (fun n => hpartial n)
  have htend_tsum : Filter.Tendsto
      (fun n => ∑ i ∈ eigenIdxFinset (I := I) (M := M) g n,
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i *
            eigenBilinScalar (I := I) g x v w i)
      Filter.atTop
      (𝓝 (∑' i, Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i *
        eigenBilinScalar (I := I) g x v w i)) :=
    hsummable.hasSum.comp (tendsto_eigenIdxFinset_atTop (I := I) (M := M) g)
  exact tendsto_nhds_unique htend_lhs htend_tsum

end Spectral
end Analysis
end DifferentialGeometry

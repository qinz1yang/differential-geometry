module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
public import DifferentialGeometry.Analysis.Sobolev.Embedding.ConnectionLaplacian.OrderDropping
public import DifferentialGeometry.Analysis.InnerProductSpace.FiniteParseval
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTwoTensor.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def oneMinusConnLapSmooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    SmoothCcTensor g r s :=
  T - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma oneMinusConnLapSmooth_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s)
    (x : M) :
    (oneMinusConnLapSmooth (I := I) g r s T).toSection x =
      T.toSection x -
        rawTensorConnLap (I := I) g r s (fun z : M => T.toSection z) x := by
  unfold oneMinusConnLapSmooth
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply]

noncomputable def oneMinusConnLapSmoothIter
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ℕ → SmoothCcTensor g r s → SmoothCcTensor g r s
  | 0,     T => T
  | k + 1, T => oneMinusConnLapSmooth (I := I) g r s
                  (oneMinusConnLapSmoothIter g r s k T)

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
@[simp] theorem oneMinusConnLapSmoothIter_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s 0 T = T := rfl

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
@[simp] theorem oneMinusConnLapSmoothIter_succ
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (T : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s (k + 1) T =
      oneMinusConnLapSmooth (I := I) g r s
        (oneMinusConnLapSmoothIter (I := I) g r s k T) := rfl

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem oneMinusConnLapSmoothIter_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (q : ℕ)
    (A B : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s q (A - B) =
      oneMinusConnLapSmoothIter (I := I) g r s q A -
        oneMinusConnLapSmoothIter (I := I) g r s q B := by
  induction q with
  | zero => simp only [oneMinusConnLapSmoothIter_zero]
  | succ k ih =>
    rw [oneMinusConnLapSmoothIter_succ, oneMinusConnLapSmoothIter_succ,
      oneMinusConnLapSmoothIter_succ, ih]
    unfold oneMinusConnLapSmooth
    rw [DifferentialGeometry.Analysis.Sobolev.rawTensorConnLapSmooth_sub]
    abel

omit [BoundarylessManifold I M] in
theorem oneMinusConnLapSmooth_toL2_inner_eq_h1_two
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) :
    ⟪((oneMinusConnLapSmooth (I := I) g 0 2 T : SmoothCcTensor g 0 2) :
          Integration.L2.Hilbert.TensorL2 0 2 g),
        (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ =
      ⟪H1Compl.smoothToTensorH1Compl (I := I) (M := M) g 0 2 ⟨T⟩,
        H1Compl.smoothToTensorH1Compl (I := I) (M := M) g 0 2 ⟨v⟩⟫_ℝ := by
  have h_rhs :
      ⟪H1Compl.smoothToTensorH1Compl (I := I) (M := M) g 0 2 ⟨T⟩,
          H1Compl.smoothToTensorH1Compl (I := I) (M := M) g 0 2 ⟨v⟩⟫_ℝ =
        ⟪(T : Integration.L2.Hilbert.TensorL2 0 2 g), (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ +
          ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [smoothToTensorH1Compl_apply, smoothToTensorH1Compl_apply,
      UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def,
      tensorH1Inner_def]
    rw [show Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
            (⟨T⟩ : SmoothCcTensorH1 g 0 2).toCcTensor.toFun
            (⟨v⟩ : SmoothCcTensorH1 g 0 2).toCcTensor.toFun =
          ⟪(T : Integration.L2.Hilbert.TensorL2 0 2 g), (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ by
        rw [UniformSpace.Completion.inner_coe]
        exact (SmoothCcTensor.inner_def _ _).symm]
  rw [h_rhs]
  have h_dir :
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T).toFun
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 v).toFun :=
    (tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
      (I := I) (M := M) g 0 2 T v).symm
  have h_green :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T).toFun
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 v).toFun =
        - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun v.toFun :=
    green_first_covGrad_l2Inner_eq_neg_rawTensorConnLap_of_closed
      (I := I) (M := M) g T v
  have h_lhs :
      ⟪((oneMinusConnLapSmooth (I := I) g 0 2 T : SmoothCcTensor g 0 2) :
            Integration.L2.Hilbert.TensorL2 0 2 g),
          (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 T).toFun v.toFun := by
    rw [UniformSpace.Completion.inner_coe]
    exact SmoothCcTensor.inner_def _ _
  have h_l2_Tv :
      ⟪(T : Integration.L2.Hilbert.TensorL2 0 2 g), (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 T.toFun v.toFun := by
    rw [UniformSpace.Completion.inner_coe]
    exact SmoothCcTensor.inner_def _ _
  have h_split :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T).toFun v.toFun =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 T.toFun v.toFun -
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun v.toFun := by
    have h_coe :
        ⟪((oneMinusConnLapSmooth (I := I) g 0 2 T : SmoothCcTensor g 0 2) :
              Integration.L2.Hilbert.TensorL2 0 2 g),
            (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ =
          ⟪(T : Integration.L2.Hilbert.TensorL2 0 2 g), (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ -
            ⟪((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T : SmoothCcTensor g 0 2) :
                Integration.L2.Hilbert.TensorL2 0 2 g),
              (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ := by
      rw [show (oneMinusConnLapSmooth (I := I) g 0 2 T : SmoothCcTensor g 0 2) =
            T - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T from rfl,
        UniformSpace.Completion.coe_sub, inner_sub_left]
    rw [← h_lhs, h_coe]
    rw [show ⟪(T : Integration.L2.Hilbert.TensorL2 0 2 g), (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ =
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 T.toFun v.toFun by
        rw [UniformSpace.Completion.inner_coe]; exact SmoothCcTensor.inner_def _ _]
    rw [show ⟪((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T : SmoothCcTensor g 0 2) :
            Integration.L2.Hilbert.TensorL2 0 2 g), (v : Integration.L2.Hilbert.TensorL2 0 2 g)⟫_ℝ =
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun v.toFun by
        rw [UniformSpace.Completion.inner_coe]; exact SmoothCcTensor.inner_def _ _]
  rw [h_lhs, h_split, h_l2_Tv, h_dir, h_green]
  ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorParseval_l2Coeff_ofCompact_sq
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u : Integration.L2.Hilbert.TensorL2 r s g) :
    ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact u i) ^ 2 =
      ‖u‖ ^ 2 := by
  simpa only [Tensor.SobolevScale.tensorL2Coeff_eq_inner] using
    HilbertBasis.tsum_sq_inner_eq_norm_sq
      (Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M) h_compact) u

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem summable_tensorSobolevWeight_of_even
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    {a : ℝ} {k : ℕ} (hak : a ≤ (2 * k : ℕ))
    (h2k : Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      g r s =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 * k : ℕ) * (c i) ^ 2)) :
    Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r
      s =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a * (c i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) h2k
  · have hw : 0 ≤ Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a :=
      Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i a
    positivity
  · have hmono :
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a ≤
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 * k : ℕ) :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorSobolevWeight_mono (I := I) (M := M) i hak
    exact mul_le_mul_of_nonneg_right hmono (sq_nonneg _)

end Spectral
end Analysis
end DifferentialGeometry

end

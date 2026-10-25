import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Application
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.TensorAllOrdersRegularity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.BracketDivergenceForm
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.Forcing
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.LocallyLipschitzTruncation
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.L2BanachIsomorphism
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CometricSlotPairing
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.SlotInsertSelfAdjointPairing
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.SlotSwapPairingCalculus
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.HomFieldActionL2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.SobolevScaleSummability
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.IteratedApplication
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SelfAdjointDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.PartitionOfUnityNormComparison
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence.SecondOrderSpectralIterate
import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.EigenBasis
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.TensorIdentification
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.HomFieldJetDecomposition
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.BracketContraction
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.ContractionTerms
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.CurvatureTracePairing
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.RemainderDivergenceForm
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceIntertwining

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem termJet_iteratedCovGrad_operatorFieldApplication_le (g₀ : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g₀ b c) :
    ∃ Cf : ℕ → ℝ, (∀ q, 0 ≤ Cf q) ∧ ∀ (q : ℕ) (W : SmoothCcTensor g₀ 0 b),
      ‖iteratedCovGrad (I := I) g₀ 0 c q (operatorFieldApply (I := I) (M := M) g₀ b c Φ W)‖ ≤
        Cf q * ∑ k ∈ Finset.range (q + 1), ‖iteratedCovGrad (I := I) g₀ 0 b k W‖ := by
  classical
  choose CC hCC_nn hCC using fun (q k : ℕ) =>
    exists_operatorFieldComposition_l2_norm_le (I := I) (M := M) g₀ (b + k) (c + q)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ q k)
  refine ⟨fun q => ∑ k ∈ Finset.range (q + 1), CC q k,
    fun q => Finset.sum_nonneg (fun k _ => hCC_nn q k), fun q W => ?_⟩
  rw [iteratedCovGrad_operatorFieldApply_eq (I := I) (M := M) g₀ b c Φ W q]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ k ∈ Finset.range (q + 1),
      ‖ccOperatorFieldComp (I := I) (M := M) g₀ 0 (b + k) (c + q)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ q k)
          (iteratedCovGrad (I := I) g₀ 0 b k W)‖ ≤
        CC q k * ∑ j ∈ Finset.range (q + 1), ‖iteratedCovGrad (I := I) g₀ 0 b j W‖ := by
    intro k hk
    refine le_trans (hCC q k (iteratedCovGrad (I := I) g₀ 0 b k W)) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCC_nn q k)
    exact Finset.single_le_sum
      (f := fun j => ‖iteratedCovGrad (I := I) g₀ 0 b j W‖)
      (fun j _ => norm_nonneg _) hk
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]

theorem termJet_iteratedCovGrad_iterL_le (g₀ : SmoothRiemannianMetric I M) (s a : ℕ) :
    ∃ Cf : ℕ → ℝ, (∀ p, 0 ≤ Cf p) ∧ ∀ (p : ℕ) (v : SmoothCcTensor g₀ 0 s),
      ‖iteratedCovGrad (I := I) g₀ 0 s p (oneMinusConnLapSmoothIter (I := I) g₀ 0 s a v)‖ ≤
        Cf p * ∑ q ∈ Finset.range (p + 2 * a + 1), ‖iteratedCovGrad (I := I) g₀ 0 s q v‖ := by
  classical
  induction a with
  | zero =>
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun p v => ?_⟩
    rw [oneMinusConnLapSmoothIter_zero, one_mul]
    refine Finset.single_le_sum
      (f := fun q => ‖iteratedCovGrad (I := I) g₀ 0 s q v‖)
      (fun q _ => norm_nonneg _) ?_
    rw [Finset.mem_range]
    omega
  | succ a ih =>
    obtain ⟨Cf, hCf_nn, hCf⟩ := ih
    choose C5 hC5_nn hC5 using fun p => exists_iteratedCovGrad_rawConnLap_l2Norm_le_local (I := I) (M := M) g₀ p s
    refine ⟨fun p => Cf p + C5 p * ∑ b ∈ Finset.range (p + 3), Cf b, fun p => ?_, fun p v => ?_⟩
    · exact add_nonneg (hCf_nn p)
        (mul_nonneg (hC5_nn p) (Finset.sum_nonneg (fun b _ => hCf_nn b)))
    · set X : SmoothCcTensor g₀ 0 s := oneMinusConnLapSmoothIter (I := I) g₀ 0 s a v with hX_def
      let JT : (Y : SmoothCcTensor g₀ 0 s) → (q : ℕ) → SmoothCcTensor g₀ 0 (s + q) :=
        fun Y q => iteratedCovGrad (I := I) g₀ 0 s q Y
      let LX : SmoothCcTensor g₀ 0 s := rawTensorConnLapSmooth (I := I) g₀ 0 s X
      have hsucc : oneMinusConnLapSmoothIter (I := I) g₀ 0 s (a + 1) v = X - LX := by
        rw [oneMinusConnLapSmoothIter_succ]
        rfl
      rw [hsucc, iteratedCovGrad_sub (I := I) (M := M) g₀ 0 s p]
      refine le_trans (norm_sub_le _ _) ?_
      set SFULL : ℝ := ∑ q ∈ Finset.range (p + 2 * (a + 1) + 1),
        ‖JT v q‖ with hSFULL
      have hSFULL_nn : 0 ≤ SFULL := Finset.sum_nonneg (fun q _ => norm_nonneg _)
      have hmono : ∀ {m : ℕ}, m ≤ p + 2 * (a + 1) + 1 →
          ∑ q ∈ Finset.range m, ‖JT v q‖ ≤ SFULL := by
        intro m hm
        rw [hSFULL]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => norm_nonneg _)
        exact Finset.range_subset_range.mpr hm
      have h1 : ‖JT X p‖ ≤ Cf p * SFULL := by
        refine le_trans (hCf p v) ?_
        exact mul_le_mul_of_nonneg_left (hmono (by omega)) (hCf_nn p)
      have h2 : ‖JT LX p‖ ≤
          C5 p * ((∑ b ∈ Finset.range (p + 3), Cf b) * SFULL) := by
        refine le_trans (hC5 p X) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hC5_nn p)
        have hb : ∀ b ∈ Finset.range (p + 3),
            ‖JT X b‖ ≤ Cf b * SFULL := by
          intro b hb
          rw [Finset.mem_range] at hb
          refine le_trans (hCf b v) ?_
          exact mul_le_mul_of_nonneg_left (hmono (by omega)) (hCf_nn b)
        refine le_trans (Finset.sum_le_sum hb) ?_
        rw [← Finset.sum_mul]
      calc ‖JT X p‖ + ‖JT LX p‖
          ≤ Cf p * SFULL + C5 p * ((∑ b ∈ Finset.range (p + 3), Cf b) * SFULL) :=
            add_le_add h1 h2
        _ = (Cf p + C5 p * ∑ b ∈ Finset.range (p + 3), Cf b) * SFULL := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem termJet_abs_pairing_le (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : SmoothCcTensor g₀ 0 s) :
    |tensorL2Inner (I := I) (M := M) g₀ 0 s A.toFun B.toFun| ≤ ‖A‖ * ‖B‖ := by
  have h := SmoothCcTensor.inner_def (I := I) (M := M) A B
  rw [← h]
  exact abs_real_inner_le_norm A B

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem termJet_jetSum_mono (g₀ : SmoothRiemannianMetric I M) (s : ℕ) {m m' : ℕ}
    (h : m ≤ m') (v : SmoothCcTensor g₀ 0 s) :
    ∑ q ∈ Finset.range m, ‖iteratedCovGrad (I := I) g₀ 0 s q v‖ ≤
      ∑ q ∈ Finset.range m', ‖iteratedCovGrad (I := I) g₀ 0 s q v‖ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun _ _ _ => norm_nonneg _)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem termJet_jetSum_covGrad_le (g₀ : SmoothRiemannianMetric I M) (s m : ℕ)
    (v : SmoothCcTensor g₀ 0 s) :
    ∑ q ∈ Finset.range m,
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) q (covGrad (I := I) (M := M) g₀ 0 s v)‖ ≤
      ∑ q ∈ Finset.range (m + 1), ‖iteratedCovGrad (I := I) g₀ 0 s q v‖ := by
  have hterm : ∀ q : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) q (covGrad (I := I) (M := M) g₀ 0 s v)‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 s (q + 1) v‖ := by
    intro q
    have h0 : covGrad (I := I) (M := M) g₀ 0 s v = iteratedCovGrad (I := I) g₀ 0 s 1 v := rfl
    rw [h0, iteratedCovGrad_comp_norm (I := I) (M := M) g₀ s 1 q v]
    exact norm_iteratedCovGrad_order_eq (I := I) (M := M) g₀ s (by omega) v
  rw [Finset.sum_congr rfl (fun q _ => hterm q)]
  have h := Finset.sum_range_succ' (fun q => ‖iteratedCovGrad (I := I) g₀ 0 s q v‖) m
  have h0 : 0 ≤ ‖iteratedCovGrad (I := I) g₀ 0 s 0 v‖ := norm_nonneg _
  linarith [h]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem termJet_jetProduct_le (g₀ : SmoothRiemannianMetric I M) (n p q : ℕ)
    (hp : p ≤ n + 2) (hq : q ≤ n + 2) (hpq : p + q ≤ 2 * n + 3)
    (u₀ : SmoothCcTensor g₀ 0 2) :
    (∑ j ∈ Finset.range p, ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
      (∑ j ∈ Finset.range q, ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) ≤
    (∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
      (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) := by
  have hnn : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range m, ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ :=
    fun m => Finset.sum_nonneg (fun j _ => norm_nonneg _)
  rcases le_total p q with hle | hle
  · have hp' : p ≤ n + 1 := by omega
    exact mul_le_mul (termJet_jetSum_mono (I := I) (M := M) g₀ 2 hp' u₀)
      (termJet_jetSum_mono (I := I) (M := M) g₀ 2 hq u₀) (hnn q) (hnn (n + 1))
  · have hq' : q ≤ n + 1 := by omega
    calc (∑ j ∈ Finset.range p, ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
          (∑ j ∈ Finset.range q, ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)
        = (∑ j ∈ Finset.range q, ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
          (∑ j ∈ Finset.range p, ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) := mul_comm _ _
      _ ≤ (∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
          (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) :=
        mul_le_mul (termJet_jetSum_mono (I := I) (M := M) g₀ 2 hq' u₀)
          (termJet_jetSum_mono (I := I) (M := M) g₀ 2 hp u₀) (hnn p) (hnn (n + 1))

end Spectral
end Analysis
end DifferentialGeometry

end

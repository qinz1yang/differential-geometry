import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Section
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.LocallyLipschitzTruncation
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ManifoldC0
import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.PartitionOfUnityNormComparison
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.Basic
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.CoefficientDifference
import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.SlotSwapEquivariance

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


theorem ccTensorContract_l2_twoTerm_mixed_orderUniform_le
    (g₀ : SmoothRiemannianMetric I M) (b₀ s₀ a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ), q ≤ a →
      ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (ΛΦ ΛW : ℝ),
        0 ≤ ΛΦ → 0 ≤ ΛW →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ b₀ s₀ x (Φ.toSection x) ≤ ΛΦ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 b₀ x (W.toSection x) ≤ ΛW ^ 2) →
        ‖iteratedCovGrad (I := I) g₀ 0 s₀ q
            (operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          C * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
                ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) := by
  classical
  set Kf : ℕ → ℝ := fun k => (ccTensorContract_topOrder_l2_twoTerm_mixed_ballUniform (I := I) g₀ b₀
    s₀ k).choose
    with hKf_def
  have hKf_nn : ∀ k, 0 ≤ Kf k := fun k =>
    (ccTensorContract_topOrder_l2_twoTerm_mixed_ballUniform (I := I) g₀ b₀ s₀ k).choose_spec.1
  have hKf_spec : ∀ k, ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (ΛΦ ΛW : ℝ),
        0 ≤ ΛΦ → 0 ≤ ΛW →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ b₀ s₀ x (Φ.toSection x) ≤ ΛΦ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 b₀ x (W.toSection x) ≤ ΛW ^ 2) →
        ‖iteratedCovGrad (I := I) g₀ 0 s₀ k
            (operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          Kf k * (ΛW ^ 2 * ∑ i ∈ Finset.range (k + 1),
                ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (k + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) := fun k =>
    (ccTensorContract_topOrder_l2_twoTerm_mixed_ballUniform (I := I) g₀ b₀ s₀ k).choose_spec.2
  refine ⟨(Finset.range (a + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero a)) Kf,
    le_trans (hKf_nn 0) (Finset.le_sup' Kf (Finset.mem_range.mpr (Nat.succ_pos a))), ?_⟩
  intro q hq Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup
  have hqmem : q ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
  have hKq_le : Kf q ≤
      (Finset.range (a + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero a)) Kf :=
    Finset.le_sup' Kf hqmem
  refine le_trans (hKf_spec q Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup) ?_
  refine mul_le_mul_of_nonneg_right hKq_le ?_
  have h1 : 0 ≤ ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2 := by positivity
  have h2 : 0 ≤ ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 := by positivity
  linarith

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem ccTensorBilinSymm_metricCauchySchwarzBound_le_sobolevHsNorm_lossy_order
    (g₀ : SmoothRiemannianMetric I M) (m : ℕ)
    (h_lossy : 2 * Module.finrank ℝ E + 4 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : SmoothCcTensor g₀ 0 2),
      metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
        (C * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T‖) := by
  classical
  set kE : ℕ := Module.finrank ℝ E / 2 + 1 with hkE_def
  have hkE_super : 2 * kE > Module.finrank ℝ E + 2 * 0 := by
    rw [hkE_def]; omega
  have h4kEm : (4 * kE : ℕ) ≤ m := by
    rw [hkE_def]; omega
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    DifferentialGeometry.Analysis.Sobolev.tensorPouSobolevHilbert_embedding_Ck_gNorm
      (I := I) (M := M) g₀ 0 2 kE 0 hkE_super
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    tensorPouSobolevHsNorm_le_ccSpectralEmbed (I := I) (M := M) g₀ (2 * kE)
  refine ⟨C₁ * (C₂ + 1), by positivity, fun T => ?_⟩
  let : Bundle.RiemannianBundle
      (fun b : M => Tensor0SBundle.TensorRSSpace 0 2 I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 2
  have hupper : C₁ * ‖DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensor.toHs
        (g := g₀) (r := 0) (s := 2) (2 * kE) T‖ ≤
      (C₁ * (C₂ + 1)) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T‖ := by
    have hstep2 : ‖DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensor.toHs
          (g := g₀) (r := 0) (s := 2) (2 * kE) T‖ =
        (DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm (I := I) (M := M) g₀
          (2 * kE) T).toReal :=
      DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.tensorPouSobolevHilbert_norm_eq
        (I := I) (M := M) g₀ (2 * kE) T
    have hstep3 : (DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm (I := I)
      (M := M) g₀ (2 * kE) T).toReal ≤
        C₂ * ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖ := hC₂ T
    have hstep4 : ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖ ≤
        ‖ccSpectralEmbed (I := I) (M := M) g₀ (m : ℝ) T‖ := by
      refine ccSpectralEmbed_norm_mono (I := I) (M := M) g₀ ?_ T
      have : (2 * (2 * kE) : ℕ) ≤ m := by omega
      exact_mod_cast this
    have hembed_eq : ccSpectralEmbed (I := I) (M := M) g₀ (m : ℝ) T =
        smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T :=
      TensorHs.ext (funext (fun i => rfl))
    set Nm : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) T‖ with hNm_def
    have hNm_nn : 0 ≤ Nm := norm_nonneg _
    have hspec_le : ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖ ≤ Nm := by
      rw [hNm_def, ← hembed_eq]; exact hstep4
    calc C₁ * ‖DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensor.toHs
            (g := g₀) (r := 0) (s := 2) (2 * kE) T‖
        = C₁ * (DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm (I := I)
          (M := M) g₀ (2 * kE) T).toReal := by rw [hstep2]
      _ ≤ C₁ * (C₂ * ‖ccSpectralEmbed (I := I) (M := M) g₀ ((2 * (2 * kE) : ℕ) : ℝ) T‖) :=
          mul_le_mul_of_nonneg_left hstep3 hC₁_pos.le
      _ ≤ C₁ * (C₂ * Nm) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hspec_le hC₂_nn) hC₁_pos.le
      _ ≤ (C₁ * (C₂ + 1)) * Nm := by nlinarith [hNm_nn, hC₁_pos.le, hC₂_nn]
  have hfibre := fun x : M => le_trans (hC₁ T x) hupper
  intro x v w
  have hcs := ccTensorBilin_abs_le_fibreNorm_mul_sqrt (I := I) (M := M) g₀ T x
  have hsv_nn : 0 ≤ Real.sqrt (g₀.inner x v v) := Real.sqrt_nonneg _
  have hsw_nn : 0 ≤ Real.sqrt (g₀.inner x w w) := Real.sqrt_nonneg _
  have hmul_nn : 0 ≤ Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) :=
    mul_nonneg hsv_nn hsw_nn
  have hvw := hcs v w
  have hwv := hcs w v
  have hfx := hfibre x
  rw [ccTensorBilinSymm_apply]
  have habs : |(1 / 2 : ℝ) *
      (smoothCcTensorBilinForm (I := I) g₀ T x v w + smoothCcTensorBilinForm (I := I) g₀ T x w v)| ≤
      (1 / 2 : ℝ) * (|smoothCcTensorBilinForm (I := I) g₀ T x v w| +
        |smoothCcTensorBilinForm (I := I) g₀ T x w v|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  refine habs.trans ?_
  nlinarith [hvw, hwv, hfx, hsv_nn, hsw_nn, hmul_nn, mul_nonneg hsw_nn hsv_nn,
    mul_le_mul_of_nonneg_right hfx hmul_nn,
    mul_le_mul_of_nonneg_right hfx (mul_nonneg hsw_nn hsv_nn)]

theorem deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_dataWeighted_ballUniform_of_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (hδ₀_nn : 0 ≤ δ₀) :
    ∃ ΛC Γ : ℝ, 0 ≤ ΛC ∧ 0 ≤ Γ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w
            v),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∃ (C₀ : SmoothCcTensor g₀ 2 2) (C₁ : SmoothCcTensor g₀ 3 2) (C₂ : SmoothCcTensor g₀ 4 2),
          (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
              deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ') =
            (operatorFieldApply (I := I) (M := M) g₀ 2 2 C₀
              (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
              operatorFieldApply (I := I) (M := M) g₀ 3 2 C₁
                (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
              operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
                (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x (C₀.toSection x) ≤ ΛC ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x (C₁.toSection x) ≤ ΛC ^ 2) ∧
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (C₂.toSection x) ≤
            (ΛC * max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                 ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖) ^ 2) ∧
          (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2) ≤ Γ ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 3 2 i C₁‖ ^ 2) ≤ Γ ^ 2 ∧
          (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 4 2 i C₂‖ ^ 2) ≤ Γ ^ 2 := by
  classical
  obtain ⟨Ksob, hKsob_pos, hKsob⟩ :=
    ccTensorBilinSymm_metricCauchySchwarzBound_le_sobolevHsNorm_lossy_order (I := I) (M := M) g₀
      (a + 1)
      (by omega)
  obtain ⟨ΛC, Γ, hΛC_nn, hΓ_nn, hfib⟩ :=
    deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_fibreWeighted_ballUniform_of_symm
      (I := I) g₀ g_bg a ha_super hR hδ₀ hδ₀_nn
  refine ⟨ΛC * (Ksob + 1), Γ, by positivity, hΓ_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball
  set βT : ℝ := Ksob * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a + 1 : ℕ) : ℝ) T‖ with hβT_def
  set βT' : ℝ := Ksob * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a + 1 : ℕ) : ℝ) T'‖ with hβT'_def
  have hβT_nn : 0 ≤ βT := by rw [hβT_def]; positivity
  have hβT'_nn : 0 ≤ βT' := by rw [hβT'_def]; positivity
  have hcastord : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
  have hβTfib : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
    βT := by
    rw [hβT_def]; exact hKsob T
  have hβT'fib : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
    βT' := by
    rw [hβT'_def]; exact hKsob T'
  obtain ⟨C₀, C₁, C₂, hid, hC₀sup, hC₁sup, hC₂sup, hC₀jet, hC₁jet, hC₂jet⟩ :=
    hfib T T' hδ_le hδ hδ'_le hδ' hTsymm hT'symm hβT_nn hβT'_nn hβTfib hβT'fib hTball hT'ball
  set Dm : ℝ := max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖ with hDm_def
  have hDm_nn : 0 ≤ Dm := le_trans (norm_nonneg _) (le_max_left _ _)
  have hΛle : ΛC ^ 2 ≤ (ΛC * (Ksob + 1)) ^ 2 := by
    refine pow_le_pow_left₀ hΛC_nn ?_ 2
    nlinarith only [hΛC_nn, hKsob_pos.le]
  have hβmax_eq : max βT βT' = Ksob * Dm := by
    rw [hβT_def, hβT'_def, hDm_def, hcastord, mul_max_of_nonneg _ _ hKsob_pos.le]
  refine ⟨C₀, C₁, C₂, hid, fun x => le_trans (hC₀sup x) hΛle,
    fun x => le_trans (hC₁sup x) hΛle, ?_, hC₀jet, hC₁jet, hC₂jet⟩
  intro x
  refine le_trans (hC₂sup x) ?_
  rw [hβmax_eq]
  refine pow_le_pow_left₀ (mul_nonneg hΛC_nn (mul_nonneg hKsob_pos.le hDm_nn)) ?_ 2
  nlinarith only [hΛC_nn, hKsob_pos.le, hDm_nn, mul_nonneg hKsob_pos.le hDm_nn]

private lemma sq_mul_sq_add_sq_le_augmented (x y z : ℝ) :
    x ^ 2 * y ^ 2 + z ^ 2 ≤ (x ^ 2 + 1) * (y ^ 2 + z ^ 2 + 1) := by
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z,
    mul_nonneg (sq_nonneg x) (sq_nonneg z)]

private lemma three_term_sqrt_bound {b s t d : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    b * s + b * s + b * (s + d * t) ≤ 3 * b * (d * t + s) := by
  nlinarith [mul_nonneg hb ht, mul_nonneg hd ht,
    mul_nonneg hb (mul_nonneg hd ht)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem deTurckRemainderDiff_lowTerm_bound
    (g₀ : SmoothRiemannianMetric I M) (a q m : ℕ) (hq : q ≤ a)
    (T T' : SmoothCcTensor g₀ 0 2) (Cm : SmoothCcTensor g₀ (2 + m) 2)
    (Km Kmax Cemb1 Γ ΛC base S₁ : ℝ)
    (hKm_le : Km ≤ Kmax) (hKmax_nn : 0 ≤ Kmax) (hΛC_nn : 0 ≤ ΛC)
    (hS₁_nn : 0 ≤ S₁)
    (hbase_def : base = Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1)))
    (hKm : ∀ (Φ : SmoothCcTensor g₀ (2 + m) 2) (W : SmoothCcTensor g₀ 0 (2 + m))
        (ΛΦ ΛW : ℝ), 0 ≤ ΛΦ → 0 ≤ ΛW →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x
          (Φ.toSection x) ≤ ΛΦ ^ 2) →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
          (W.toSection x) ≤ ΛW ^ 2) →
      ‖iteratedCovGrad (I := I) g₀ 0 2 q
          (operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Φ W)‖ ^ 2 ≤
        Km * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Φ‖ ^ 2
            + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l W‖ ^ 2))
    (hCmsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x
      (Cm.toSection x) ≤ ΛC ^ 2)
    (hCmjet : ∑ i ∈ Finset.range (a + 1),
      ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2 ≤ Γ ^ 2)
    (hWsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
      ((iteratedCovGrad (I := I) g₀ 0 2 m (T - T')).toSection x) ≤
        (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2)
    (hWjet : ∑ l ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 ≤ S₁) :
    ‖iteratedCovGrad (I := I) g₀ 0 2 q
        (operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
          (iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ≤
      Real.sqrt (base * S₁) := by
  have htame := hKm Cm (iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))
    ΛC (Real.sqrt (Cemb1 ^ 2 * S₁)) hΛC_nn (Real.sqrt_nonneg _) hCmsup hWsup
  have hΛWsq : (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2 = Cemb1 ^ 2 * S₁ :=
    Real.sq_sqrt (by positivity)
  have hcjet : (∑ i ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ Γ ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => sq_nonneg _)) hCmjet
  have hsq : ‖iteratedCovGrad (I := I) g₀ 0 2 q
      (operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
        (iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ^ 2 ≤ base * S₁ := by
    refine le_trans htame ?_
    rw [hΛWsq]
    have ha1 : (Cemb1 ^ 2 * S₁) * ∑ i ∈ Finset.range (q + 1),
          ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2 ≤
        (Cemb1 ^ 2 * S₁) * Γ ^ 2 :=
      mul_le_mul_of_nonneg_left hcjet (by positivity)
    have ha2 : ΛC ^ 2 * ∑ l ∈ Finset.range (q + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 ≤ ΛC ^ 2 * S₁ :=
      mul_le_mul_of_nonneg_left hWjet (sq_nonneg _)
    have hsum_le : (Cemb1 ^ 2 * S₁) * Γ ^ 2 + ΛC ^ 2 * S₁ ≤
        (Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1) * S₁ := by
      rw [show (Cemb1 ^ 2 * S₁) * Γ ^ 2 + ΛC ^ 2 * S₁ =
        (Cemb1 ^ 2 * Γ ^ 2 + ΛC ^ 2) * S₁ by ring]
      exact mul_le_mul_of_nonneg_right
        (sq_mul_sq_add_sq_le_augmented Cemb1 Γ ΛC) hS₁_nn
    have hinner := (add_le_add ha1 ha2).trans hsum_le
    have hinner_nn : 0 ≤ (Cemb1 ^ 2 * S₁) * ∑ i ∈ Finset.range (q + 1),
          ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2
        + ΛC ^ 2 * ∑ l ∈ Finset.range (q + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 :=
      add_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg Cemb1) hS₁_nn)
          (Finset.sum_nonneg fun i _ => sq_nonneg _))
        (mul_nonneg (sq_nonneg ΛC) (Finset.sum_nonneg fun l _ => sq_nonneg _))
    calc Km * ((Cemb1 ^ 2 * S₁) * ∑ i ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2
            + ΛC ^ 2 * ∑ l ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
                (iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2)
        ≤ Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1) * S₁) :=
          mul_le_mul hKm_le hinner hinner_nn hKmax_nn
      _ = base * S₁ := by rw [hbase_def]; ring
  rw [show ‖iteratedCovGrad (I := I) g₀ 0 2 q
        (operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
          (iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ =
      Real.sqrt (‖iteratedCovGrad (I := I) g₀ 0 2 q
        (operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
          (iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ^ 2) from
    (Real.sqrt_sq (norm_nonneg _)).symm]
  exact Real.sqrt_le_sqrt hsq

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma iteratedCovGrad_comp_norm_sq
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (m l : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g₀ 0 2 (m + l) T‖ ^ 2 := by
  have hbridgeL : ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + m) + l) x
        ((iteratedCovGrad (I := I) g₀ 0 (2 + m) l
          (iteratedCovGrad (I := I) g₀ 0 2 m T)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀
      ((2 + m) + l)
      (iteratedCovGrad (I := I) g₀ 0 (2 + m) l (iteratedCovGrad (I := I) g₀ 0 2 m T))
  have hbridgeR : ‖iteratedCovGrad (I := I) g₀ 0 2 (m + l) T‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + l)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (m + l) T).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀
      (2 + (m + l)) (iteratedCovGrad (I := I) g₀ 0 2 (m + l) T)
  rw [hbridgeL, hbridgeR]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simpa only [Nat.add_assoc] using
    riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 m l T x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma iteratedCovGrad_comp_sum_sq_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (a q m : ℕ) (hq : q ≤ a) :
    (∑ l ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (a + m + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 i T‖ ^ 2 := by
  classical
  rw [show (∑ l ∈ Finset.range (q + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
          (iteratedCovGrad (I := I) g₀ 0 2 m T)‖ ^ 2) =
      ∑ l ∈ Finset.range (q + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 (m + l) T‖ ^ 2 from
    Finset.sum_congr rfl (fun l _ => iteratedCovGrad_comp_norm_sq g₀ T m l)]
  set f : ℕ → ℝ := fun i => ‖iteratedCovGrad (I := I) g₀ 0 2 i T‖ ^ 2
  have himg : (Finset.range (q + 1)).image (fun l => m + l) ⊆ Finset.range (a + m + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨l, hl, rfl⟩ := hi
    rw [Finset.mem_range] at hl ⊢
    omega
  have hinj : ∀ l₁ ∈ Finset.range (q + 1), ∀ l₂ ∈ Finset.range (q + 1),
      m + l₁ = m + l₂ → l₁ = l₂ := fun l₁ _ l₂ _ h => Nat.add_left_cancel h
  calc (∑ l ∈ Finset.range (q + 1), f (m + l))
      = ∑ i ∈ (Finset.range (q + 1)).image (fun l => m + l), f i :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (a + m + 1), f i :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => sq_nonneg _)

private lemma sqrt_weighted_sq_sum_le {b s t d : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    Real.sqrt (b * (s + d ^ 2 * t)) ≤
      Real.sqrt b * (Real.sqrt s + d * Real.sqrt t) := by
  have hrhs_nn : 0 ≤ Real.sqrt b * (Real.sqrt s + d * Real.sqrt t) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hd (Real.sqrt_nonneg _)))
  have hsq_rhs : (Real.sqrt b * (Real.sqrt s + d * Real.sqrt t)) ^ 2 =
      b * (s + d ^ 2 * t + 2 * d * (Real.sqrt s * Real.sqrt t)) := by
    rw [mul_pow, Real.sq_sqrt hb, add_sq, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt ht]
    ring
  have hcross_nn : 0 ≤ 2 * d * (Real.sqrt s * Real.sqrt t) :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hle_sq : b * (s + d ^ 2 * t) ≤
      (Real.sqrt b * (Real.sqrt s + d * Real.sqrt t)) ^ 2 := by
    rw [hsq_rhs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcross_nn) hb
  calc Real.sqrt (b * (s + d ^ 2 * t))
      ≤ Real.sqrt ((Real.sqrt b * (Real.sqrt s + d * Real.sqrt t)) ^ 2) :=
        Real.sqrt_le_sqrt hle_sq
    _ = Real.sqrt b * (Real.sqrt s + d * Real.sqrt t) := Real.sqrt_sq hrhs_nn

private lemma augmented_coeff_two_weights_le (c gamma lam d s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (c ^ 2 * s) * gamma ^ 2 + (lam * d) ^ 2 * t ≤
      (c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) * (s + d ^ 2 * t) := by
  set B : ℝ := (c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) with hB_def
  have hcoeff_le : c ^ 2 * gamma ^ 2 ≤ B := by
    rw [hB_def]
    exact (le_add_of_nonneg_right (sq_nonneg lam)).trans
      (sq_mul_sq_add_sq_le_augmented c gamma lam)
  have hlam_le : lam ^ 2 ≤ B := by
    rw [hB_def]
    exact (le_add_of_nonneg_left (mul_nonneg (sq_nonneg c) (sq_nonneg gamma))).trans
      (sq_mul_sq_add_sq_le_augmented c gamma lam)
  have hterm1 : (c ^ 2 * s) * gamma ^ 2 ≤ B * s := by
    rw [show (c ^ 2 * s) * gamma ^ 2 = (c ^ 2 * gamma ^ 2) * s from
      mul_right_comm _ _ _]
    exact mul_le_mul_of_nonneg_right hcoeff_le hs
  have hterm2 : (lam * d) ^ 2 * t ≤ B * (d ^ 2 * t) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right hlam_le (mul_nonneg (sq_nonneg d) ht)
  calc (c ^ 2 * s) * gamma ^ 2 + (lam * d) ^ 2 * t
      ≤ B * s + B * (d ^ 2 * t) := add_le_add hterm1 hterm2
    _ = B * (s + d ^ 2 * t) := by rw [mul_add]

private lemma mixed_two_term_norm_bound
    (x v w Km Kmax c gamma lam d base s t : ℝ)
    (hx_nn : 0 ≤ x) (hv_nn : 0 ≤ v) (hw_nn : 0 ≤ w)
    (hKm_le : Km ≤ Kmax) (hKmax_nn : 0 ≤ Kmax)
    (hd_nn : 0 ≤ d) (hs_nn : 0 ≤ s) (ht_nn : 0 ≤ t)
    (hbase_def : base = Kmax * ((c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1)))
    (htame : x ^ 2 ≤ Km * ((c ^ 2 * s) * v + (lam * d) ^ 2 * w))
    (hv : v ≤ gamma ^ 2) (hw : w ≤ t) :
    x ≤ Real.sqrt base * (Real.sqrt s + d * Real.sqrt t) := by
  have hinner : (c ^ 2 * s) * v + (lam * d) ^ 2 * w ≤
      (c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) * (s + d ^ 2 * t) :=
    (add_le_add (mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg c) hs_nn))
      (mul_le_mul_of_nonneg_left hw (sq_nonneg (lam * d)))).trans
        (augmented_coeff_two_weights_le c gamma lam d s t hs_nn ht_nn)
  have hinner_nn : 0 ≤ (c ^ 2 * s) * v + (lam * d) ^ 2 * w :=
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hs_nn) hv_nn)
      (mul_nonneg (sq_nonneg (lam * d)) hw_nn)
  have hsq : x ^ 2 ≤ base * (s + d ^ 2 * t) := by
    refine htame.trans ?_
    calc Km * ((c ^ 2 * s) * v + (lam * d) ^ 2 * w)
        ≤ Kmax * ((c ^ 2 + 1) * (gamma ^ 2 + lam ^ 2 + 1) * (s + d ^ 2 * t)) :=
          mul_le_mul hKm_le hinner hinner_nn hKmax_nn
      _ = base * (s + d ^ 2 * t) := by
        rw [hbase_def]
        exact (mul_assoc _ _ _).symm
  have hbase_nn : 0 ≤ base := by
    rw [hbase_def]
    exact mul_nonneg hKmax_nn (mul_nonneg (add_nonneg (sq_nonneg _) zero_le_one)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one))
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_nn).symm
    _ ≤ Real.sqrt (base * (s + d ^ 2 * t)) := Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt base * (Real.sqrt s + d * Real.sqrt t) :=
        sqrt_weighted_sq_sum_le hbase_nn hs_nn ht_nn hd_nn

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem deTurckRemainderDiff_topTerm_bound
    (g₀ : SmoothRiemannianMetric I M) (q : ℕ)
    (T : SmoothCcTensor g₀ 0 2) (C₂ : SmoothCcTensor g₀ 4 2)
    (K₂ Kmax Cemb1 Γ ΛC base Dm S₁ S₂ : ℝ)
    (hK₂_le : K₂ ≤ Kmax) (hKmax_nn : 0 ≤ Kmax)
    (hΛC_nn : 0 ≤ ΛC) (hDm_nn : 0 ≤ Dm) (hS₁_nn : 0 ≤ S₁) (hS₂_nn : 0 ≤ S₂)
    (hbase_def : base = Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1)))
    (hK₂ : ∀ (Φ : SmoothCcTensor g₀ 4 2) (W : SmoothCcTensor g₀ 0 4) (ΛΦ ΛW : ℝ),
      0 ≤ ΛΦ → 0 ≤ ΛW →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Φ.toSection x) ≤ ΛΦ ^ 2) →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x (W.toSection x) ≤ ΛW ^ 2) →
      ‖iteratedCovGrad (I := I) g₀ 0 2 q
          (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ W)‖ ^ 2 ≤
        K₂ * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 4 2 i Φ‖ ^ 2
            + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 4 l W‖ ^ 2))
    (hC₂sup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      (C₂.toSection x) ≤ (ΛC * Dm) ^ 2)
    (hC₂jet : ∑ i ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 4 2 i C₂‖ ^ 2 ≤ Γ ^ 2)
    (hWsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x) ≤
        (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2)
    (hWjet : ∑ l ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 4 l (iteratedCovGrad (I := I) g₀ 0 2 2 T)‖ ^ 2 ≤ S₂) :
    ‖iteratedCovGrad (I := I) g₀ 0 2 q
        (operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 T))‖ ≤
      Real.sqrt base * (Real.sqrt S₁ + Dm * Real.sqrt S₂) := by
  have htame := hK₂ C₂ (iteratedCovGrad (I := I) g₀ 0 2 2 T)
    (ΛC * Dm) (Real.sqrt (Cemb1 ^ 2 * S₁)) (mul_nonneg hΛC_nn hDm_nn)
    (Real.sqrt_nonneg _) hC₂sup hWsup
  have hΛWsq : (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2 = Cemb1 ^ 2 * S₁ :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg Cemb1) hS₁_nn)
  rw [hΛWsq] at htame
  exact mixed_two_term_norm_bound
    ‖iteratedCovGrad (I := I) g₀ 0 2 q
      (operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 T))‖
    (∑ i ∈ Finset.range (q + 1), ‖iteratedCovGrad (I := I) g₀ 4 2 i C₂‖ ^ 2)
    (∑ l ∈ Finset.range (q + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 4 l (iteratedCovGrad (I := I) g₀ 0 2 2 T)‖ ^ 2)
    K₂ Kmax Cemb1 Γ ΛC Dm base S₁ S₂
    (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Finset.sum_nonneg fun l _ => sq_nonneg _)
    hK₂_le hKmax_nn hDm_nn hS₁_nn hS₂_nn hbase_def htame hC₂jet hWjet

theorem deTurckSmoothRemainderDiff_iteratedCovGrad_l2_dataWeighted_ballUniform_of_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w
            v),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ q : ℕ, q ≤ a →
          ‖iteratedCovGrad (I := I) g₀ 0 2 q
              (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
                deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ')‖ ≤
            C * (max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                     ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖
                   * Real.sqrt (∑ i ∈ Finset.range (a + 2 + 1),
                       ‖iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2) +
              Real.sqrt (∑ i ∈ Finset.range (a + 1 + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2)) := by
  classical
  by_cases hδ₀_nn : 0 ≤ δ₀
  · obtain ⟨ΛC, Γ, hΛC_nn, hΓ_nn, hcoeff⟩ :=
      deTurckSmoothRemainderDiff_covariantJet_coeffC0_jetL2_dataWeighted_ballUniform_of_symm
        (I := I) g₀ g_bg a ha_super hR hδ₀ hδ₀_nn
    obtain ⟨K₀, hK₀_nn, hK₀⟩ := ccTensorContract_l2_twoTerm_mixed_orderUniform_le (I := I) g₀ 2 2 a
    obtain ⟨K₁, hK₁_nn, hK₁⟩ := ccTensorContract_l2_twoTerm_mixed_orderUniform_le (I := I) g₀ 3 2 a
    obtain ⟨K₂, hK₂_nn, hK₂⟩ := ccTensorContract_l2_twoTerm_mixed_orderUniform_le (I := I) g₀ 4 2 a
    obtain ⟨Cemb1, hCemb1_nn, hemb1⟩ :=
      deTurckTermDiff_supercritical_pointwise_jet_le_lowerWindow (I := I) g₀ a ha_super
    set Kmax : ℝ := max K₀ (max K₁ K₂) with hKmax_def
    have hKmax_nn : 0 ≤ Kmax := le_trans hK₀_nn (le_max_left _ _)
    have hK₀_le : K₀ ≤ Kmax := le_max_left _ _
    have hK₁_le : K₁ ≤ Kmax := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK₂_le : K₂ ≤ Kmax := le_trans (le_max_right _ _) (le_max_right _ _)
    set base : ℝ := Kmax * ((Cemb1 ^ 2 + 1) * (Γ ^ 2 + ΛC ^ 2 + 1)) with hbase_def
    have hbase_nn : 0 ≤ base := by
      rw [hbase_def]
      exact mul_nonneg hKmax_nn (mul_nonneg (add_nonneg (sq_nonneg _) zero_le_one)
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one))
    refine ⟨3 * Real.sqrt base, mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball q hq
    set Dm : ℝ := max ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T‖
                      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 1) T'‖ with hDm_def
    have hDm_nn : 0 ≤ Dm := le_trans (norm_nonneg _) (le_max_left _ _)
    set S₂ : ℝ := ∑ i ∈ Finset.range (a + 2 + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2 with hS₂_def
    set S₁ : ℝ := ∑ i ∈ Finset.range (a + 1 + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2 with hS₁_def
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => sq_nonneg _
    obtain ⟨C₀, C₁, C₂, hid, hC₀sup, hC₁sup, hC₂sup, hC₀jet, hC₁jet, hC₂jet⟩ :=
      hcoeff T T' hδ_le hδ hδ'_le hδ' hTsymm hT'symm hTball hT'ball
    set A₀ := operatorFieldApply (I := I) (M := M) g₀ 2 2 C₀
      (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) with hA₀
    set A₁ := operatorFieldApply (I := I) (M := M) g₀ 3 2 C₁
      (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) with hA₁
    set A₂ := operatorFieldApply (I := I) (M := M) g₀ 4 2 C₂
      (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) with hA₂
    have hN_split : deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
        deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ' =
          A₀ + A₁ + A₂ := by
      rw [hA₀, hA₁, hA₂]; exact hid
    have hWsup1 : ∀ (m : ℕ), m ≤ 2 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 m (T - T')).toSection x) ≤
          (Real.sqrt (Cemb1 ^ 2 * S₁)) ^ 2 := by
      intro m hm x
      rw [Real.sq_sqrt (mul_nonneg (sq_nonneg Cemb1) hS₁_nn)]
      have hembx := hemb1 (T - T') x
      rw [hS₁_def]
      have hmem : m ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
      refine le_trans (Finset.single_le_sum
        (f := fun qq => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + qq) x
          ((iteratedCovGrad (I := I) g₀ 0 2 qq (T - T')).toSection x))
        (fun qq _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + qq) x _) hmem) ?_
      exact hembx
    have hWjet : ∀ (m : ℕ), m ≤ 2 →
        (∑ l ∈ Finset.range (q + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2) ≤
          ∑ i ∈ Finset.range (a + m + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 i (T - T')‖ ^ 2 := by
      intro m hm
      exact iteratedCovGrad_comp_sum_sq_le (I := I) (M := M) g₀ (T - T') a q m hq
    have hcoeffjet_le : ∀ (m : ℕ) (Cm : SmoothCcTensor g₀ (2 + m) 2) (bnd : ℝ),
        0 ≤ bnd →
        (∑ i ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ bnd →
        (∑ i ∈ Finset.range (q + 1), ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ bnd := by
      intro m Cm bnd hbnd_nn hjet
      refine le_trans ?_ hjet
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sq_nonneg _)
      exact Finset.range_mono (by omega)
    have harmTop : ‖iteratedCovGrad (I := I) g₀ 0 2 q A₂‖ ≤
        Real.sqrt base * (Real.sqrt S₁ + Dm * Real.sqrt S₂) := by
      rw [hA₂]
      refine deTurckRemainderDiff_topTerm_bound
        (I := I) (M := M) g₀ q (T - T') C₂ K₂ Kmax Cemb1 Γ ΛC base Dm S₁ S₂
        hK₂_le hKmax_nn hΛC_nn hDm_nn hS₁_nn hS₂_nn hbase_def (hK₂ q hq) hC₂sup
        (hcoeffjet_le 2 C₂ (Γ ^ 2) (sq_nonneg _) hC₂jet) (hWsup1 2 (by norm_num)) ?_
      rw [hS₂_def]
      exact hWjet 2 (by norm_num)
    have harmLow : ∀ (m : ℕ) (hm : m ≤ 1) (Cm : SmoothCcTensor g₀ (2 + m) 2) (Km : ℝ)
        (hKm_le : Km ≤ Kmax)
        (hKm : ∀ (Φ : SmoothCcTensor g₀ (2 + m) 2) (W : SmoothCcTensor g₀ 0 (2 + m)) (ΛΦ ΛW : ℝ),
          0 ≤ ΛΦ → 0 ≤ ΛW →
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x (Φ.toSection x) ≤ ΛΦ ^ 2)
            →
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x (W.toSection x) ≤ ΛW ^ 2)
            →
          ‖iteratedCovGrad (I := I) g₀ 0 2 q
            (operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Φ W)‖ ^ 2 ≤
            Km * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
                  ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Φ‖ ^ 2
                + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
                  ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l W‖ ^ 2))
        (hCmsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + m) 2 x (Cm.toSection x) ≤
          ΛC ^ 2)
        (hCmjet : (∑ i ∈ Finset.range (a + 1),
            ‖iteratedCovGrad (I := I) g₀ (2 + m) 2 i Cm‖ ^ 2) ≤ Γ ^ 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 q
            (operatorFieldApply (I := I) (M := M) g₀ (2 + m) 2 Cm
              (iteratedCovGrad (I := I) g₀ 0 2 m (T - T')))‖ ≤ Real.sqrt (base * S₁) := by
      intro m hm Cm Km hKm_le hKm hCmsup hCmjet
      have hWjetLow : ∑ l ∈ Finset.range (q + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + m) l
            (iteratedCovGrad (I := I) g₀ 0 2 m (T - T'))‖ ^ 2 ≤ S₁ := by
        refine (hWjet m (by omega)).trans ?_
        rw [hS₁_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun i _ _ => sq_nonneg _)
      exact deTurckRemainderDiff_lowTerm_bound
        (I := I) (M := M) g₀ a q m hq T T' Cm Km Kmax Cemb1 Γ ΛC base S₁
        hKm_le hKmax_nn hΛC_nn hS₁_nn hbase_def hKm hCmsup hCmjet
        (hWsup1 m (by omega)) hWjetLow
    have ha0 := harmLow 0 (by norm_num) C₀ K₀ hK₀_le (hK₀ q hq) hC₀sup hC₀jet
    have ha1 := harmLow 1 (by norm_num) C₁ K₁ hK₁_le (hK₁ q hq) hC₁sup hC₁jet
    have hnorm0 : ‖iteratedCovGrad (I := I) g₀ 0 2 q A₀‖ ≤ Real.sqrt (base * S₁) := by
      rw [hA₀]; exact ha0
    have hnorm1 : ‖iteratedCovGrad (I := I) g₀ 0 2 q A₁‖ ≤ Real.sqrt (base * S₁) := by
      rw [hA₁]; exact ha1
    have hgoal : ‖iteratedCovGrad (I := I) g₀ 0 2 q
        (deTurckSmoothRemainder (I := I) g₀ g_bg T (lt_of_le_of_lt hδ_le hδ₀) hδ -
          deTurckSmoothRemainder (I := I) g₀ g_bg T' (lt_of_le_of_lt hδ'_le hδ₀) hδ')‖ ≤
        3 * Real.sqrt base * (Dm * Real.sqrt S₂ + Real.sqrt S₁) := by
      rw [hN_split, iteratedCovGrad_add (I := I) g₀ 0 2 q (A₀ + A₁) A₂,
        iteratedCovGrad_add (I := I) g₀ 0 2 q A₀ A₁]
      have hsqrt_lowfac : Real.sqrt (base * S₁) = Real.sqrt base * Real.sqrt S₁ :=
        Real.sqrt_mul hbase_nn S₁
      have htri : ‖iteratedCovGrad (I := I) g₀ 0 2 q A₀ +
            iteratedCovGrad (I := I) g₀ 0 2 q A₁ +
            iteratedCovGrad (I := I) g₀ 0 2 q A₂‖ ≤
          Real.sqrt (base * S₁) + Real.sqrt (base * S₁) +
            Real.sqrt base * (Real.sqrt S₁ + Dm * Real.sqrt S₂) := by
        refine le_trans (norm_add_le _ _) ?_
        refine add_le_add (le_trans (norm_add_le _ _) (add_le_add hnorm0 hnorm1)) harmTop
      refine htri.trans ?_
      rw [hsqrt_lowfac]
      have hsb_nn : 0 ≤ Real.sqrt base := Real.sqrt_nonneg _
      have hs1_nn : 0 ≤ Real.sqrt S₁ := Real.sqrt_nonneg _
      have hs2_nn : 0 ≤ Real.sqrt S₂ := Real.sqrt_nonneg _
      exact three_term_sqrt_bound hsb_nn hs2_nn hDm_nn
    refine hgoal.trans (le_of_eq ?_)
    rw [hS₂_def, hS₁_def]
  · refine ⟨0, le_refl 0, ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTsymm hT'symm hTball hT'ball q hq
    have hδ₀_neg : δ₀ < 0 := lt_of_not_ge hδ₀_nn
    have hδ_neg : δ < 0 := lt_of_le_of_lt hδ_le hδ₀_neg
    by_cases hM : Nonempty M
    · obtain ⟨x₀⟩ := hM
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [this]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ T x₀ v v| := abs_nonneg _
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hδ_neg hsqrt_pos) hsqrt_pos
      exact (not_lt_of_ge (habs_nn.trans hbound) hrhs_neg).elim
    · rw [not_nonempty_iff] at hM
      have hzero : ∀ (r s : ℕ) (P : SmoothCcTensor g₀ r s), ‖P‖ = 0 := by
        intro r s P
        rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
          MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
      rw [zero_mul]
      exact le_of_eq (hzero _ _ _)

end DifferentialGeometry.Analysis.Spectral

end

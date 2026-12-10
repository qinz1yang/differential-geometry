module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.IteratedCovGradJetBounds
public import DifferentialGeometry.Analysis.Estimates.WindowSums
public import DifferentialGeometry.Analysis.InnerProductSpace.SelfAdjoint
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.LinearMap
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.EnergyPairing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.SobolevScaleSummability
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.BalancedPairingBounds

public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private theorem term_g0Term_operatorField_abs_le_jetProduct
    (g₀ : SmoothRiemannianMetric I M) (n : ℕ)
    (Gf : SmoothCcTensor g₀ (2 + 1) (2 + 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₀ : SmoothCcTensor g₀ 0 2,
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2
          (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 n u₀).toFun
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 0) Gf
            (covGrad (I := I) (M := M) g₀ 0 2 u₀)).toFun| ≤
      C * ((∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
        (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)) := by
  classical
  set a : ℕ := n / 2 with ha_def
  set b : ℕ := n - n / 2 with hb_def
  have hab : a + b = n := by omega
  have hjet := termJet_jetProduct_le (I := I) (M := M) g₀ n (2 * b + 1) (2 * a + 2)
    (by omega) (by omega) (by omega)
  obtain ⟨CfL, hCfL_nn, hCfL⟩ := termJet_iteratedCovGrad_iterL_le (I := I) (M := M) g₀ 2 b
  obtain ⟨CfR, hCfR_nn, hCfR⟩ := termJet_iteratedCovGrad_iterL_le (I := I) (M := M) g₀ 2 a
  obtain ⟨CfG, hCfG_nn, hCfG⟩ :=
    termJet_iteratedCovGrad_operatorFieldApplication_le (I := I) (M := M) g₀ (2 + 1) (2 + 0) Gf
  let SC : ℝ := ∑ q ∈ Finset.range (2 * a + 1), CfG q
  let K : ℝ := CfL 0 * (CfR 0 * SC)
  refine ⟨K, ?_, fun u₀ => ?_⟩
  · exact mul_nonneg (hCfL_nn 0)
      (mul_nonneg (hCfR_nn 0) (Finset.sum_nonneg (fun q _ => hCfG_nn q)))
  · let SB : ℝ := ∑ q ∈ Finset.range (2 * b + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 q u₀‖
    let SA : ℝ := ∑ k ∈ Finset.range (2 * a + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 k u₀‖
    let SJ1 : ℝ := ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖
    let SJ2 : ℝ := ∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖
    set GT : SmoothCcTensor g₀ 0 (2 + 0) :=
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 0) Gf
        (covGrad (I := I) (M := M) g₀ 0 2 u₀)
    have hsym := oneMinusConnLapSmoothIter_l2Inner_sym_split (I := I) (M := M) g₀ 0 2 a b u₀ GT
    rw [hab] at hsym
    refine (congrArg abs hsym).le.trans ?_
    have hL : ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 2 b u₀‖ ≤ CfL 0 * SB := by
      have h := hCfL 0 u₀
      simpa only [Nat.zero_add, iteratedCovGrad_zero] using h
    have hR : ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 2 a GT‖ ≤ CfR 0 * (SC * SA) := by
      have h0 := hCfR 0 GT
      simp only [Nat.zero_add] at h0
      refine le_trans h0 ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCfR_nn 0)
      have hq : ∀ q ∈ Finset.range (2 * a + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 2 q GT‖ ≤ CfG q * SA := by
        intro q hqmem
        rw [Finset.mem_range] at hqmem
        have hstep := hCfG q (covGrad (I := I) (M := M) g₀ 0 2 u₀)
        refine le_trans hstep ?_
        refine mul_le_mul_of_nonneg_left ?_ (hCfG_nn q)
        refine le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (s := Finset.range (q + 1)) (t := Finset.range (2 * a + 1))
            (f := fun j => ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) j
              (covGrad (I := I) (M := M) g₀ 0 2 u₀)‖)
            (Finset.range_subset_range.mpr (Nat.succ_le_of_lt hqmem))
            (fun _ _ _ => norm_nonneg _)) ?_
        exact termJet_jetSum_covGrad_le (I := I) (M := M) g₀ 2 (2 * a + 1) u₀
      refine le_trans (Finset.sum_le_sum hq) ?_
      rw [← Finset.sum_mul]
    have habs := termJet_abs_pairing_le (I := I) (M := M) g₀ 2
      (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 b u₀)
      (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 a GT)
    refine le_trans habs ?_
    have hLnn : 0 ≤ CfL 0 * SB :=
      mul_nonneg (hCfL_nn 0) (Finset.sum_nonneg (fun q _ => norm_nonneg _))
    calc ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 2 b u₀‖ *
          ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 2 a GT‖
        ≤ (CfL 0 * SB) * (CfR 0 * (SC * SA)) :=
          mul_le_mul hL hR (norm_nonneg _) hLnn
      _ = (CfL 0 * (CfR 0 * SC)) * (SB * SA) := by
          simpa only [mul_assoc] using
            (mul_mul_mul_comm (CfL 0) SB (CfR 0 * SC) SA)
      _ ≤ K * (SJ1 * SJ2) := by
          refine mul_le_mul_of_nonneg_left ?_ ?_
          · exact hjet u₀
          · exact mul_nonneg (hCfL_nn 0)
              (mul_nonneg (hCfR_nn 0) (Finset.sum_nonneg (fun q _ => hCfG_nn q)))

theorem term_g0Term_abs_le_jetProduct (g₀ g₁ : SmoothRiemannianMetric I M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₀ : SmoothCcTensor g₀ 0 2,
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2
          (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 n u₀).toFun
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 0)
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ (2 + 1) ((2 + 1) + 1) (2 + 0)
              (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
              (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))))
            (covGrad (I := I) (M := M) g₀ 0 2 u₀)).toFun| ≤
      C * ((∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
        (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)) := by
  exact term_g0Term_operatorField_abs_le_jetProduct (I := I) (M := M) g₀ n
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ (2 + 1) ((2 + 1) + 1) (2 + 0)
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
      (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))))

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem termLadder_pairing_transport (g : SmoothRiemannianMetric I M) (σ a r : ℕ)
    (hr : r ≤ a) (X Y : SmoothCcTensor g 0 σ) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ
        (oneMinusConnLapSmoothIter (I := I) g 0 σ a X).toFun Y.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ
        (oneMinusConnLapSmoothIter (I := I) g 0 σ (a - r) X).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 σ r Y).toFun := by
  let L : SmoothCcTensor g 0 σ →ₗ[ℝ] SmoothCcTensor g 0 σ :=
    1 - rawConnLapLin (I := I) g 0 σ
  have hL : ∀ T : SmoothCcTensor g 0 σ,
      L T = oneMinusConnLapSmooth (I := I) g 0 σ T := by
    intro T
    change T - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 σ T =
      T - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 σ T
    rfl
  have hiter : ∀ n (T : SmoothCcTensor g 0 σ),
      (L ^ n) T = oneMinusConnLapSmoothIter (I := I) g 0 σ n T := by
    intro n
    induction n with
    | zero =>
        intro T
        simp
    | succ k ih =>
        intro T
        rw [pow_succ', mul_apply_eq_comp, ih, hL, oneMinusConnLapSmoothIter_succ]
  have hLsa : ∀ X Y : SmoothCcTensor g 0 σ, inner ℝ (L X) Y = inner ℝ X (L Y) := by
    intro X Y
    rw [hL X, hL Y]
    change Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ
        (oneMinusConnLapSmooth (I := I) g 0 σ X).toFun Y.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ X.toFun
        (oneMinusConnLapSmooth (I := I) g 0 σ Y).toFun
    exact oneMinusConnLapSmooth_l2Inner_selfAdjoint (I := I) (M := M) g 0 σ X Y
  have h :=
    DifferentialGeometry.Analysis.InnerProductSpace.inner_pow_eq_inner_pow_sub_mul_pow
      L hLsa hr X Y
  rw [hiter a X, hiter (a - r) X, hiter r Y] at h
  simpa only [SmoothCcTensor.inner_def] using h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem termAsm_l2Inner_zero_left (g : SmoothRiemannianMetric I M) (σ : ℕ)
    (Z : SmoothCcTensor g 0 σ) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ (0 : SmoothCcTensor g 0 σ).toFun Z.toFun = 0 := by
  rw [SmoothCcTensor.toFun_zero]
  exact Integration.L2.Pairing.tensorL2Inner_zero_left (I := I) (M := M) g 0 σ Z.toFun

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem termAsm_l2Inner_zero_right (g : SmoothRiemannianMetric I M) (σ : ℕ)
    (Z : SmoothCcTensor g 0 σ) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ Z.toFun (0 : SmoothCcTensor g 0 σ).toFun = 0 := by
  rw [SmoothCcTensor.toFun_zero]
  exact Integration.L2.Pairing.tensorL2Inner_zero_right (I := I) (M := M) g 0 σ Z.toFun

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem termAsm_l2Inner_add_left (g : SmoothRiemannianMetric I M) (σ : ℕ)
    (A B Z : SmoothCcTensor g 0 σ) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ (A + B).toFun Z.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ A.toFun Z.toFun +
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ B.toFun Z.toFun := by
  have hAB : A + B = A - (0 - B) := by abel
  rw [hAB, SmoothCcTensor.toFun_sub,
    tensorL2Inner_sub_left_smoothCc (I := I) (M := M) g 0 σ A (0 - B) Z,
    SmoothCcTensor.toFun_sub,
    tensorL2Inner_sub_left_smoothCc (I := I) (M := M) g 0 σ 0 B Z,
    termAsm_l2Inner_zero_left (I := I) (M := M) g σ Z]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem termAsm_l2Inner_add_right (g : SmoothRiemannianMetric I M) (σ : ℕ)
    (Z A B : SmoothCcTensor g 0 σ) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ Z.toFun (A + B).toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ Z.toFun A.toFun +
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ Z.toFun B.toFun := by
  have hAB : A + B = A - (0 - B) := by abel
  rw [hAB, SmoothCcTensor.toFun_sub,
    tensorL2Inner_sub_right_smoothCc (I := I) (M := M) g 0 σ Z A (0 - B),
    SmoothCcTensor.toFun_sub,
    tensorL2Inner_sub_right_smoothCc (I := I) (M := M) g 0 σ Z 0 B,
    termAsm_l2Inner_zero_right (I := I) (M := M) g σ Z]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem termAsm_l2Inner_sum_left (g : SmoothRiemannianMetric I M) (σ c : ℕ)
    (f : ℕ → SmoothCcTensor g 0 σ) (Z : SmoothCcTensor g 0 σ) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ (∑ i ∈ Finset.range c, f i).toFun Z.toFun =
      ∑ i ∈ Finset.range c, Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 σ (f i).toFun Z.toFun := by
  induction c with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
    exact termAsm_l2Inner_zero_left (I := I) (M := M) g σ Z
  | succ d ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      termAsm_l2Inner_add_left (I := I) (M := M) g σ (∑ i ∈ Finset.range d, f i) (f d) Z, ih]

theorem termAsm_sum_window_le (P w : ℕ) (φ A B : ℕ → ℝ)
    (hφ_nn : ∀ c, 0 ≤ φ c) (hB_nn : ∀ e, 0 ≤ B e)
    (h : ∀ c, c < P → A c ≤ φ c * ∑ e ∈ Finset.range (c + w + 1), B e) :
    ∑ c ∈ Finset.range P, A c ≤
      (∑ c ∈ Finset.range P, φ c) * ∑ e ∈ Finset.range (P + w), B e := by
  exact DifferentialGeometry.Analysis.Estimates.sum_range_le_mul_sum_range_of_le_window
    P w φ A B hφ_nn hB_nn h

theorem termAsm_iterL_norm_le (g₀ : SmoothRiemannianMetric I M) (σ a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SmoothCcTensor g₀ 0 σ,
      ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 σ a v‖ ≤
        C * ∑ q ∈ Finset.range (2 * a + 1), ‖iteratedCovGrad (I := I) g₀ 0 σ q v‖ := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := termJet_iteratedCovGrad_iterL_le (I := I) (M := M) g₀ σ a
  refine ⟨Cf 0, hCf_nn 0, fun v => ?_⟩
  have h := hCf 0 v
  simpa only [Nat.zero_add, iteratedCovGrad_zero] using h

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem termAsm_shifted_jetSum_le (g₀ : SmoothRiemannianMetric I M) (base c : ℕ)
    (u₀ : SmoothCcTensor g₀ 0 2) :
    ∑ a ∈ Finset.range c,
        ‖iteratedCovGrad (I := I) g₀ 0 (2 + base) a
          (iteratedCovGrad (I := I) g₀ 0 2 base u₀)‖ ≤
      ∑ j ∈ Finset.range (c + base), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ := by
  have hterm : ∀ a ∈ Finset.range c,
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + base) a
          (iteratedCovGrad (I := I) g₀ 0 2 base u₀)‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (base + a) u₀‖ :=
    fun a _ => iteratedCovGrad_comp_norm (I := I) (M := M) g₀ 2 base a u₀
  rw [Finset.sum_congr rfl hterm]
  have hIco : ∑ a ∈ Finset.range c, ‖iteratedCovGrad (I := I) g₀ 0 2 (base + a) u₀‖ =
      ∑ b ∈ Finset.Ico base (base + c), ‖iteratedCovGrad (I := I) g₀ 0 2 b u₀‖ := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr ?_ (fun a _ => rfl)
    congr 1
    omega
  rw [hIco]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
  intro b hb
  rw [Finset.mem_Ico] at hb
  rw [Finset.mem_range]
  omega

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem termAsm_operatorFieldApplication_jet_window (g₀ : SmoothRiemannianMetric I M) (base c : ℕ)
    (Φ : SmoothCcTensor g₀ (2 + base) c) :
    ∃ cc : ℕ → ℝ, (∀ p, 0 ≤ cc p) ∧ ∀ (u₀ : SmoothCcTensor g₀ 0 2) (p : ℕ),
      ‖iteratedCovGrad (I := I) g₀ 0 c p
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + base) c Φ
            (iteratedCovGrad (I := I) g₀ 0 2 base u₀))‖ ≤
        cc p * ∑ j ∈ Finset.range (p + base + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := termJet_iteratedCovGrad_operatorFieldApplication_le (I := I) (M := M) g₀ (2 + base) c Φ
  refine ⟨Cf, hCf_nn, fun u₀ p => ?_⟩
  refine le_trans (hCf p (iteratedCovGrad (I := I) g₀ 0 2 base u₀)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hCf_nn p)
  have hsh := termAsm_shifted_jetSum_le (I := I) (M := M) g₀ base (p + 1) u₀
  rw [show p + 1 + base = p + base + 1 from by omega] at hsh
  exact hsh

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_homTensorRSFieldApply_iteratedCovGrad_shiftedJetWindow_bound (g₀ : SmoothRiemannianMetric I M)
    (base c : ℕ)
    (Q : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (2 + base) c I) :
    ∃ cc : ℕ → ℝ, (∀ p, 0 ≤ cc p) ∧ ∀ (u₀ : SmoothCcTensor g₀ 0 2) (p : ℕ),
      ‖iteratedCovGrad (I := I) g₀ 0 c p
          (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g₀ 0 (2 + base) c Q
            (iteratedCovGrad (I := I) g₀ 0 2 base u₀))‖ ≤
        cc p * ∑ j ∈ Finset.range (p + base + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ := by
  obtain ⟨cq, hcq_nn, hcq⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_l2_window_bound (I := I) (M := M) g₀ 0 (2 + base) c Q
  refine ⟨cq, hcq_nn, fun u₀ p => ?_⟩
  refine le_trans (hcq (iteratedCovGrad (I := I) g₀ 0 2 base u₀) p) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hcq_nn p)
  have hsh := termAsm_shifted_jetSum_le (I := I) (M := M) g₀ base (p + 1) u₀
  rw [show p + 1 + base = p + base + 1 from by omega] at hsh
  exact hsh

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_operatorFieldApplication_homTensorRSFieldApply_iteratedCovGrad_jetWindow_bound (g₀ : SmoothRiemannianMetric I M)
    (base b2 c2 : ℕ) (Q : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (2 + base) b2 I)
    (Φ : SmoothCcTensor g₀ b2 c2) :
    ∃ cc : ℕ → ℝ, (∀ p, 0 ≤ cc p) ∧ ∀ (u₀ : SmoothCcTensor g₀ 0 2) (p : ℕ),
      ‖iteratedCovGrad (I := I) g₀ 0 c2 p
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b2 c2 Φ
            (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g₀ 0 (2 + base) b2 Q
              (iteratedCovGrad (I := I) g₀ 0 2 base u₀)))‖ ≤
        cc p * ∑ j ∈ Finset.range (p + base + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := termJet_iteratedCovGrad_operatorFieldApplication_le (I := I) (M := M) g₀ b2 c2 Φ
  obtain ⟨cq, hcq_nn, hcq⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_shiftedJetWindow_bound (I := I) (M := M) g₀ base b2 Q
  refine ⟨fun p => Cf p * ∑ e ∈ Finset.range (p + 1), cq e,
    fun p => mul_nonneg (hCf_nn p) (Finset.sum_nonneg fun e _ => hcq_nn e),
    fun u₀ p => ?_⟩
  refine le_trans (hCf p (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g₀ 0 (2 + base) b2 Q
    (iteratedCovGrad (I := I) g₀ 0 2 base u₀))) ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hCf_nn p)
  have hwin := termAsm_sum_window_le (p + 1) base cq
    (fun e => ‖iteratedCovGrad (I := I) g₀ 0 b2 e
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g₀ 0 (2 + base) b2 Q
        (iteratedCovGrad (I := I) g₀ 0 2 base u₀))‖)
    (fun j => ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)
    hcq_nn (fun _ => norm_nonneg _) (fun e _ => hcq u₀ e)
  rw [show p + 1 + base = p + base + 1 from by omega] at hwin
  exact hwin

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem termAsm_covGrad_operatorFieldApplication_jet_window (g₀ : SmoothRiemannianMetric I M) (base : ℕ)
    (Φ : SmoothCcTensor g₀ (2 + base) (2 + base)) :
    ∃ cc : ℕ → ℝ, (∀ p, 0 ≤ cc p) ∧ ∀ (u₀ : SmoothCcTensor g₀ 0 2) (p : ℕ),
      ‖iteratedCovGrad (I := I) g₀ 0 ((2 + base) + 1) p
          (covGrad (I := I) (M := M) g₀ 0 (2 + base)
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + base) (2 + base) Φ
              (iteratedCovGrad (I := I) g₀ 0 2 base u₀)))‖ ≤
        cc p * ∑ j ∈ Finset.range (p + base + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ := by
  obtain ⟨Cf, hCf_nn, hCf⟩ :=
    termJet_iteratedCovGrad_operatorFieldApplication_le (I := I) (M := M) g₀ (2 + base) (2 + base) Φ
  refine ⟨fun p => Cf (1 + p), fun p => hCf_nn (1 + p), fun u₀ p => ?_⟩
  have hnc : ‖iteratedCovGrad (I := I) g₀ 0 ((2 + base) + 1) p
      (covGrad (I := I) (M := M) g₀ 0 (2 + base)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + base) (2 + base) Φ
          (iteratedCovGrad (I := I) g₀ 0 2 base u₀)))‖ =
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + base) (1 + p)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + base) (2 + base) Φ
          (iteratedCovGrad (I := I) g₀ 0 2 base u₀))‖ :=
    iteratedCovGrad_comp_norm (I := I) (M := M) g₀ (2 + base) 1 p
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + base) (2 + base) Φ
        (iteratedCovGrad (I := I) g₀ 0 2 base u₀))
  rw [hnc]
  refine le_trans (hCf (1 + p) (iteratedCovGrad (I := I) g₀ 0 2 base u₀)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hCf_nn (1 + p))
  have hsh := termAsm_shifted_jetSum_le (I := I) (M := M) g₀ base (1 + p + 1) u₀
  rw [show 1 + p + 1 + base = p + base + 2 from by omega] at hsh
  exact hsh

theorem termAsm_abs_add4_sub_le (a b c d e : ℝ) :
    |a + b + c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
  calc |a + b + c + d - e| = |a + b + c + d + -e| := by rw [sub_eq_add_neg]
    _ ≤ |a + b + c + d| + |-e| := abs_add_le _ _
    _ ≤ |a + b + c| + |d| + |-e| := add_le_add_left (abs_add_le _ _) _
    _ ≤ |a + b| + |c| + |d| + |-e| :=
        add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
    _ ≤ |a| + |b| + |c| + |d| + |-e| :=
        add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _
    _ = |a| + |b| + |c| + |d| + |e| := by rw [abs_neg]

theorem termAsm_transport_pairing_jet_le (g₀ : SmoothRiemannianMetric I M)
    (σ a r dX dY NA NB : ℕ) (hr : r ≤ a)
    (hNA : 2 * (a - r) + dX ≤ NA) (hNB : 2 * r + dY ≤ NB)
    (cX cY : ℕ → ℝ) (hcX_nn : ∀ p, 0 ≤ cX p) (hcY_nn : ∀ p, 0 ≤ cY p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u₀ : SmoothCcTensor g₀ 0 2) (X Y : SmoothCcTensor g₀ 0 σ),
      (∀ p, ‖iteratedCovGrad (I := I) g₀ 0 σ p X‖ ≤
        cX p * ∑ j ∈ Finset.range (p + dX + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) →
      (∀ p, ‖iteratedCovGrad (I := I) g₀ 0 σ p Y‖ ≤
        cY p * ∑ j ∈ Finset.range (p + dY + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) →
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 σ
          (oneMinusConnLapSmoothIter (I := I) g₀ 0 σ a X).toFun Y.toFun| ≤
        C * ((∑ j ∈ Finset.range (NA + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
          (∑ j ∈ Finset.range (NB + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)) := by
  classical
  obtain ⟨CL, hCL_nn, hCL⟩ := termAsm_iterL_norm_le (I := I) (M := M) g₀ σ (a - r)
  obtain ⟨CR, hCR_nn, hCR⟩ := termAsm_iterL_norm_le (I := I) (M := M) g₀ σ r
  refine ⟨(CL * ∑ p ∈ Finset.range (2 * (a - r) + 1), cX p) *
      (CR * ∑ p ∈ Finset.range (2 * r + 1), cY p),
    mul_nonneg (mul_nonneg hCL_nn (Finset.sum_nonneg fun p _ => hcX_nn p))
      (mul_nonneg hCR_nn (Finset.sum_nonneg fun p _ => hcY_nn p)),
    fun u₀ X Y hX hY => ?_⟩
  have hXb : ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 σ (a - r) X‖ ≤
      (CL * ∑ p ∈ Finset.range (2 * (a - r) + 1), cX p) *
        ∑ j ∈ Finset.range (NA + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ := by
    refine le_trans (hCL X) ?_
    have h1 : ∑ p ∈ Finset.range (2 * (a - r) + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 σ p X‖ ≤
        (∑ p ∈ Finset.range (2 * (a - r) + 1), cX p) *
          ∑ j ∈ Finset.range (2 * (a - r) + 1 + dX),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ :=
      termAsm_sum_window_le (2 * (a - r) + 1) dX cX
        (fun p => ‖iteratedCovGrad (I := I) g₀ 0 σ p X‖)
        (fun j => ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)
        hcX_nn (fun _ => norm_nonneg _) (fun p _ => hX p)
    refine le_trans (mul_le_mul_of_nonneg_left h1 hCL_nn) ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hCL_nn (Finset.sum_nonneg fun p _ => hcX_nn p))
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => norm_nonneg _))
  have hYb : ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 σ r Y‖ ≤
      (CR * ∑ p ∈ Finset.range (2 * r + 1), cY p) *
        ∑ j ∈ Finset.range (NB + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ := by
    refine le_trans (hCR Y) ?_
    have h1 : ∑ p ∈ Finset.range (2 * r + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 σ p Y‖ ≤
        (∑ p ∈ Finset.range (2 * r + 1), cY p) *
          ∑ j ∈ Finset.range (2 * r + 1 + dY),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖ :=
      termAsm_sum_window_le (2 * r + 1) dY cY
        (fun p => ‖iteratedCovGrad (I := I) g₀ 0 σ p Y‖)
        (fun j => ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)
        hcY_nn (fun _ => norm_nonneg _) (fun p _ => hY p)
    refine le_trans (mul_le_mul_of_nonneg_left h1 hCR_nn) ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hCR_nn (Finset.sum_nonneg fun p _ => hcY_nn p))
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => norm_nonneg _))
  refine le_trans
    (iterL_pair_le (I := I) (M := M) g₀ σ a r hr X Y) ?_
  calc ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 σ (a - r) X‖ *
        ‖oneMinusConnLapSmoothIter (I := I) g₀ 0 σ r Y‖
      ≤ ((CL * ∑ p ∈ Finset.range (2 * (a - r) + 1), cX p) *
          ∑ j ∈ Finset.range (NA + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
        ((CR * ∑ p ∈ Finset.range (2 * r + 1), cY p) *
          ∑ j ∈ Finset.range (NB + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) :=
        mul_le_mul hXb hYb (norm_nonneg _) (le_trans (norm_nonneg _) hXb)
    _ = (CL * ∑ p ∈ Finset.range (2 * (a - r) + 1), cX p) *
          (CR * ∑ p ∈ Finset.range (2 * r + 1), cY p) *
        ((∑ j ∈ Finset.range (NA + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖) *
          (∑ j ∈ Finset.range (NB + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j u₀‖)) := by
        ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem termSwap_oneMinusConnLapSmooth_comm (g : SmoothRiemannianMetric I M) (t : ℕ)
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (t + 2) (t + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (t + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (w : Fin t → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from
            (show TensorRSSpace 0 (t + 2) I x →L[ℝ] TensorRSSpace 0 (t + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b w)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
          (Fin.cons b (Fin.cons a w)))
    (U : SmoothCcTensor g 0 (t + 2)) :
    oneMinusConnLapSmooth (I := I) g 0 (t + 2)
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) =
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F
        (oneMinusConnLapSmooth (I := I) g 0 (t + 2) U) := by
  unfold oneMinusConnLapSmooth
  rw [homTensorRSFieldApply_swap_rawConnLap_comm (I := I) (M := M) g t F hF U,
    homTensorRSFieldApply_sub_right (I := I) (M := M) g t F U
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (t + 2) U)]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem termSwap_iterL_comm (g : SmoothRiemannianMetric I M) (t : ℕ)
    (F : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 (t + 2) (t + 2) I)
    (hF : ∀ (x : M) (T : TensorRSSpace 0 (t + 2) I x) (D : Tensor0SSpace 0 I x)
      (a b : TangentSpace I x) (w : Fin t → TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from
            (show TensorRSSpace 0 (t + 2) I x →L[ℝ] TensorRSSpace 0 (t + 2) I x from F x) T) D)
          (Fin.cons a (Fin.cons b w)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
          (Fin.cons b (Fin.cons a w)))
    (k : ℕ) (U : SmoothCcTensor g 0 (t + 2)) :
    oneMinusConnLapSmoothIter (I := I) g 0 (t + 2) k
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F U) =
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (t + 2) (t + 2) F
        (oneMinusConnLapSmoothIter (I := I) g 0 (t + 2) k U) := by
  induction k with
  | zero => simp only [oneMinusConnLapSmoothIter_zero]
  | succ d ih =>
    rw [oneMinusConnLapSmoothIter_succ, ih,
      termSwap_oneMinusConnLapSmooth_comm (I := I) (M := M) g t F hF
        (oneMinusConnLapSmoothIter (I := I) g 0 (t + 2) d U),
      oneMinusConnLapSmoothIter_succ]

end Spectral
end Analysis
end DifferentialGeometry

end

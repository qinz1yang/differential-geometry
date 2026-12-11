module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.OperatorFieldApplication

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open
    DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma coeffContraction_secondCovGrad_sub (g₀ : SmoothRiemannianMetric I M)
    (C : SmoothCcTensor g₀ (2 + 2) 2) (u v : SmoothCcTensor g₀ 0 2) :
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C (iteratedCovGrad (I := I) g₀ 0 2 2 (u - v))
      =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C (iteratedCovGrad (I := I) g₀ 0 2 2 u) -
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C
          (iteratedCovGrad (I := I) g₀ 0 2 2 v) := by
  rw [iteratedCovGrad_sub, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_sub_right]

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma rawTensorConnLapSmooth_oneMinusConnLapSmooth_comm (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (oneMinusConnLapSmooth (I := I) g₀ 0 2 S) =
      oneMinusConnLapSmooth (I := I) g₀ 0 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) := by
  rw [oneMinusConnLapSmooth, oneMinusConnLapSmooth, rawTensorConnLapSmooth_sub]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma coeffContraction_slotExtend_l2_le_of_pointwise (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ)
    (Φ : SmoothCcTensor g₀ r s) {B : ℝ} (hB_nn : 0 ≤ B)
    (hC : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (Φ.toSection x) ≤ B ^ 2)
    (W : SmoothCcTensor g₀ 0 (r + 1)) :
    ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) W‖ ≤ B * ‖W‖ := by
  classical
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 1) x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (r + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) W).toSection x) ≤
        B ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (r + 1) x (W.toSection x) := by
    intro x
    refine le_trans (riemannianFiberNormSq_comp_slotExtend_le (I := I) (M := M) g₀ r s Φ W x) ?_
    exact mul_le_mul_of_nonneg_right (hC x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (r + 1) x _)
  have hFint : MeasureTheory.Integrable
      (fun x => B ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (r + 1) x (W.toSection x))
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (r + 1) W).const_mul _
  have hsq : ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) W‖ ^ 2 ≤ B ^ 2 * ‖W‖ ^ 2 := by
    have h1 := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g₀ 0 (s + 1)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) W) _ hFint hpt
    rw [MeasureTheory.integral_const_mul] at h1
    have hbridge := Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 0 (r + 1) W
    rw [← hbridge, ← SmoothCcTensor.norm_def (I := I) (M := M)] at h1
    exact h1
  have hrhs_nn : 0 ≤ B * ‖W‖ := mul_nonneg hB_nn (norm_nonneg _)
  refine le_of_sq_le_sq ?_ hrhs_nn
  rw [mul_pow]
  exact hsq

omit [BoundarylessManifold I M] in
private lemma jet_fibreNormSq_sup_le_sharp (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ Cemb : ℕ → ℝ, (∀ l, 0 ≤ Cemb l) ∧ ∀ (Ψ : SmoothCcTensor g₀ r s) (l : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + l) x
          ((iteratedCovGrad (I := I) g₀ r s l Ψ).toSection x) ≤
        Cemb l * ∑ m ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g₀ r s (l + m) Ψ‖ ^ 2 := by
  classical
  have hstep : ∀ l : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (Ψ : SmoothCcTensor g₀ r s) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + l) x
          ((iteratedCovGrad (I := I) g₀ r s l Ψ).toSection x) ≤
        c * ∑ m ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g₀ r s (l + m) Ψ‖ ^ 2 := by
    intro l
    obtain ⟨Csh, hCsh_nn, hCsh⟩ :=
      exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
        (I := I) (M := M) g₀ r (s + l)
    refine ⟨Csh ^ 2, sq_nonneg _, fun Ψ x => ?_⟩
    refine le_trans (hCsh (iteratedCovGrad (I := I) g₀ r s l Ψ) x) ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Csh)
    refine le_of_eq (Finset.sum_congr rfl (fun m _ => ?_))
    rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := r) s l m Ψ]
  choose Cemb hCemb_nn hCemb using hstep
  exact ⟨Cemb, hCemb_nn, fun Ψ l x => hCemb l Ψ x⟩

private lemma master_operatorFieldApplication_jet_le_sharp
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (b₀ s₀ dc dd t : ℕ) (hdc : dc ≤ 3) (hdd : dd ≤ 3)
    (ht1 : t + Module.finrank ℝ E / 2 + 1 + dc ≤ a + 2)
    (ht2 : Module.finrank ℝ E / 2 + 1 + dd ≤ t + 4)
    (Kc : ℕ → ℝ)
    (Kw : ℕ → ℝ) :
    ∃ Cm : ℕ → ℝ, (∀ q, 0 ≤ Cm q) ∧
      ∀ {R₀ : ℝ} (p : ℕ) (T₀ : SmoothCcTensor g₀ 0 2)
        (_hball : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀)
        (Φ : SmoothCcTensor g₀ b₀ s₀)
        (_hΦ : ∀ i, ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ≤
          Kc i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + dc : ℕ) : ℝ) T₀‖))
        (W : SmoothCcTensor g₀ 0 b₀)
        (_hW : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ≤
          Kw l * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + dd : ℕ) : ℝ)
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g₀ 0 s₀ q (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ≤
          Cm q * (1 + R₀) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((q + 3 : ℕ) : ℝ)
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖ := by
  classical
  set n := Module.finrank ℝ E with hn
  set w := n / 2 + 2 with hwdef
  obtain ⟨CembΦ, hCembΦ_nn, hCembΦ⟩ := jet_fibreNormSq_sup_le_sharp (I := I) (M := M) g₀ b₀ s₀
  obtain ⟨CembW, hCembW_nn, hCembW⟩ := jet_fibreNormSq_sup_le_sharp (I := I) (M := M) g₀ 0 b₀
  set KballΦ : ℕ → ℝ := fun i => CembΦ i *
    ∑ m ∈ Finset.range w, (Kc (i + m)) ^ 2 with hKballΦ
  have hKballΦ_nn : ∀ i, 0 ≤ KballΦ i := fun i => mul_nonneg (hCembΦ_nn i)
    (Finset.sum_nonneg (fun m _ => sq_nonneg _))
  set DW : ℕ → ℝ := fun k => ∑ l ∈ Finset.range (k + 1),
    CembW l * ∑ m ∈ Finset.range w, (Kw (l + m)) ^ 2 with hDW
  have hDW_nn : ∀ k, 0 ≤ DW k := fun k => Finset.sum_nonneg
    (fun l _ => mul_nonneg (hCembW_nn l) (Finset.sum_nonneg (fun m _ => sq_nonneg _)))
  set S1 : ℕ → ℝ := fun q => ∑ i ∈ (Finset.range (q + 1)).filter (· ≤ t),
    KballΦ i * ∑ l ∈ Finset.range (q + 1 - i), (Kw l) ^ 2 with hS1
  set S2 : ℕ → ℝ := fun q => ∑ i ∈ (Finset.range (q + 1)).filter (fun i => ¬ i ≤ t),
    DW (q - i) * (Kc i) ^ 2 with hS2
  have hS1_nn : ∀ q, 0 ≤ S1 q := fun q => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hKballΦ_nn i) (Finset.sum_nonneg (fun l _ => sq_nonneg _)))
  have hS2_nn : ∀ q, 0 ≤ S2 q := fun q => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hDW_nn _) (sq_nonneg _))
  refine ⟨fun q => Real.sqrt (diagonalGridGrowthFactor (E := E) q * (S1 q + S2 q)),
    fun q => Real.sqrt_nonneg _, ?_⟩
  intro R₀ p T₀ hball Φ hΦ W hW q
  have hR₀ : 0 ≤ R₀ := (norm_nonneg _).trans hball
  set f : ℕ → ℝ := fun k => ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((k : ℕ) : ℝ) T₀‖ with hf
  have hf_nn : ∀ k, 0 ≤ f k := fun k => norm_nonneg _
  have hlc : ∀ k, f (k + 1) ^ 2 ≤ f (k + 2) * f k := fun k => hs_logConvex (I := I) (M := M) g₀ T₀ k
  have hmono : ∀ {k k' : ℕ}, k ≤ k' → f k ≤ f k' := by
    intro k k' hk
    exact smoothCcToTensorHs_norm_mono (I := I) (M := M) g₀ (by exact_mod_cast hk) T₀
  have hballf : ∀ k, k ≤ a + 2 → f k ≤ R₀ := by
    intro k hk
    refine le_trans (smoothCcToTensorHs_norm_mono (I := I) (M := M) g₀
      (show ((k : ℕ) : ℝ) ≤ (a : ℝ) + 2 by exact_mod_cast hk) T₀) hball
  have hfam : ∀ σ : ℕ, ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((σ : ℕ) : ℝ)
      (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖ = f (σ + 2 * p) :=
    fun σ => hs_norm_family_shift (I := I) (M := M) g₀ T₀ p σ
  set supΦsq : ℕ → ℝ := fun i => CembΦ i *
    ∑ m ∈ Finset.range w, ‖iteratedCovGrad (I := I) g₀ b₀ s₀ (i + m) Φ‖ ^ 2 with hsupΦsq
  set supWsq : ℕ → ℝ := fun l => CembW l *
    ∑ m ∈ Finset.range w, ‖iteratedCovGrad (I := I) g₀ 0 b₀ (l + m) W‖ ^ 2 with hsupWsq
  have hsupWsq_nn : ∀ l, 0 ≤ supWsq l := fun l => mul_nonneg (hCembW_nn l)
    (Finset.sum_nonneg (fun m _ => sq_nonneg _))
  have hΦpt : ∀ i x, riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
      ((iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x) ≤ supΦsq i := hCembΦ Φ
  have hWpt : ∀ l x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (b₀ + l) x
      ((iteratedCovGrad (I := I) g₀ 0 b₀ l W).toSection x) ≤ supWsq l := hCembW W
  have hWl2 : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 ≤
      (Kw l) ^ 2 * f (l + dd + 2 * p) ^ 2 := by
    intro l
    have h := hW l
    rw [hfam (l + dd)] at h
    have : ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 ≤ (Kw l * f (l + dd + 2 * p)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [this]
  have hΦl2 : ∀ i, ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2 ≤
      (Kc i) ^ 2 * (1 + f (i + dc)) ^ 2 := by
    intro i
    have : ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2 ≤ (Kc i * (1 + f (i + dc))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hΦ i) 2
    nlinarith only [this]
  have hsupΦ_region1 : ∀ i, i ≤ t → supΦsq i ≤ KballΦ i * (1 + R₀) ^ 2 := by
    intro i hi
    rw [hsupΦsq, hKballΦ]
    calc CembΦ i * ∑ m ∈ Finset.range w,
          ‖iteratedCovGrad (I := I) g₀ b₀ s₀ (i + m) Φ‖ ^ 2
        ≤ CembΦ i * ∑ m ∈ Finset.range w,
            (Kc (i + m)) ^ 2 * (1 + R₀) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m hm => ?_))
            (hCembΦ_nn i)
          have hmw : m ≤ w - 1 := by
            have := Finset.mem_range.mp hm; omega
          have hbound : i + m + dc ≤ a + 2 := by omega
          have hfle : f (i + m + dc) ≤ R₀ := hballf _ hbound
          refine le_trans (hΦl2 (i + m)) ?_
          have hone : (1 + f (i + m + dc)) ^ 2 ≤ (1 + R₀) ^ 2 := by
            have h1 : 0 ≤ 1 + f (i + m + dc) := by linarith [hf_nn (i + m + dc)]
            exact pow_le_pow_left₀ h1 (by linarith [hfle]) 2
          exact mul_le_mul_of_nonneg_left hone (sq_nonneg _)
      _ = (CembΦ i * ∑ m ∈ Finset.range w, (Kc (i + m)) ^ 2) *
            (1 + R₀) ^ 2 := by rw [← Finset.sum_mul]; ring
  have hsupWsum_region2 : ∀ (q' i : ℕ), t < i →
      (∑ l ∈ Finset.range (q' + 1 - i), supWsq l) ≤
        DW (q' - i) * f (q' - i + (w - 1) + dd + 2 * p) ^ 2 := by
    intro q' i hi
    rw [hDW, Finset.sum_mul]
    by_cases hle : i ≤ q'
    · have hrange : q' + 1 - i = (q' - i) + 1 := by omega
      rw [hrange]
      refine Finset.sum_le_sum (fun l hl => ?_)
      have hlqi : l ≤ q' - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [hsupWsq]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hCembW_nn l)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hmw : m ≤ w - 1 := by
        have := Finset.mem_range.mp hm; omega
      refine le_trans (hWl2 (l + m)) ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine pow_le_pow_left₀ (hf_nn _) (hmono ?_) 2
      omega
    · have : q' + 1 - i = 0 := by omega
      rw [this, Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_nonneg (fun l _ =>
        mul_nonneg (mul_nonneg (hCembW_nn l)
          (Finset.sum_nonneg (fun m _ => sq_nonneg _))) (sq_nonneg _))
  have hintW : ∀ l, ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (b₀ + l) x
      ((iteratedCovGrad (I := I) g₀ 0 b₀ l W).toSection x)
      ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀) =
      ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 := by
    intro l
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 0 (b₀ + l)]
  have hintΦ : ∀ i, ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
      ((iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x)
      ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀) =
      ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2 := by
    intro i
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ b₀ (s₀ + i)]
  rw [hfam (q + 3)]
  set μ := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀ with
    hμ
  have hG_nn : 0 ≤ diagonalGridGrowthFactor (E := E) q := operatorFieldApplicationGdiag_nonneg (E := E) q
  set flt1 := (Finset.range (q + 1)).filter (· ≤ t) with hflt1
  set flt2 := (Finset.range (q + 1)).filter (fun i => ¬ i ≤ t) with hflt2
  set FW : M → ℝ := fun x => diagonalGridGrowthFactor (E := E) q *
    ((∑ i ∈ flt1, supΦsq i * ∑ l ∈ Finset.range (q + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (b₀ + l) x
          ((iteratedCovGrad (I := I) g₀ 0 b₀ l W).toSection x)) +
      (∑ i ∈ flt2, (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
        riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
          ((iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x))) with hFW
  have hpt : ∀ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s₀ + q) x
      ((iteratedCovGrad (I := I) g₀ 0 s₀ q
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)).toSection x) ≤
        FW x := by
    intro x
    refine le_trans (DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le (I := I)
      (M := M) g₀ b₀ s₀ Φ W q x) ?_
    simp only [hFW]
    refine mul_le_mul_of_nonneg_left ?_ hG_nn
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (q + 1)) (· ≤ t)]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hΦpt i x)
        (Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (b₀ + l) x _)))
    · refine Finset.sum_le_sum (fun i _ => ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun l _ => hWpt l x))
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ b₀ (s₀ + i) x _)
  have hint1 : MeasureTheory.Integrable (fun x => ∑ i ∈ flt1, supΦsq i *
      ∑ l ∈ Finset.range (q + 1 - i), riemannianFiberNormSq (I := I) (M := M) g₀ 0 (b₀ + l) x
        ((iteratedCovGrad (I := I) g₀ 0 b₀ l W).toSection x)) μ :=
    MeasureTheory.integrable_finsetSum _ (fun i _ =>
      (MeasureTheory.integrable_finsetSum _ (fun l _ =>
        Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (b₀ + l)
          (iteratedCovGrad (I := I) g₀ 0 b₀ l W))).const_mul _)
  have hint2 : MeasureTheory.Integrable (fun x => ∑ i ∈ flt2,
      (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
      riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
        ((iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x)) μ :=
    MeasureTheory.integrable_finsetSum _ (fun i _ =>
      (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ b₀ (s₀ + i)
        (iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ)).const_mul _)
  have hFint : MeasureTheory.Integrable FW μ := by
    simp only [hFW]; exact (hint1.add hint2).const_mul _
  have hnormsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 0 (s₀ + q)
    (iteratedCovGrad (I := I) g₀ 0 s₀ q (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)) FW
      hFint hpt
  have hF1eq : (∫ x, (∑ i ∈ flt1, supΦsq i * ∑ l ∈ Finset.range (q + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (b₀ + l) x
          ((iteratedCovGrad (I := I) g₀ 0 b₀ l W).toSection x)) ∂μ) =
      ∑ i ∈ flt1, supΦsq i * ∑ l ∈ Finset.range (q + 1 - i),
        ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 := by
    rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
      (MeasureTheory.integrable_finsetSum _ (fun l _ =>
        Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (b₀ + l)
          (iteratedCovGrad (I := I) g₀ 0 b₀ l W))).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ (fun l _ =>
      Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (b₀ + l)
        (iteratedCovGrad (I := I) g₀ 0 b₀ l W))]
    exact congrArg _ (Finset.sum_congr rfl (fun l _ => hintW l))
  have hF2eq : (∫ x, (∑ i ∈ flt2, (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
        riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
          ((iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x)) ∂μ) =
      ∑ i ∈ flt2, (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
        ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2 := by
    rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
      (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ b₀ (s₀ + i)
        (iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ)).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul, hintΦ i]
  have hintFW : ∫ x, FW x ∂μ = diagonalGridGrowthFactor (E := E) q *
      ((∑ i ∈ flt1, supΦsq i *
          ∑ l ∈ Finset.range (q + 1 - i), ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) +
       (∑ i ∈ flt2, (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
          ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2)) := by
    simp only [hFW]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint1 hint2, hF1eq, hF2eq]
  have hRegularity1 : (∑ i ∈ flt1, supΦsq i * ∑ l ∈ Finset.range (q + 1 - i),
        ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) ≤
      S1 q * (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by
    rw [hflt1, hS1]
    have hsum : (∑ i ∈ Finset.filter (fun i => i ≤ t) (Finset.range (q + 1)),
          supΦsq i * ∑ l ∈ Finset.range (q + 1 - i),
            ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) ≤
        ∑ i ∈ Finset.filter (fun i => i ≤ t) (Finset.range (q + 1)),
          KballΦ i * (∑ l ∈ Finset.range (q + 1 - i), (Kw l) ^ 2) *
            (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hit : i ≤ t := (Finset.mem_filter.mp hi).2
      have hile : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hdata : (∑ l ∈ Finset.range (q + 1 - i), ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) ≤
          (∑ l ∈ Finset.range (q + 1 - i), (Kw l) ^ 2) * f (q + 3 + 2 * p) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun l hl => ?_)
        have hlle : l ≤ q - i := by have hlr := Finset.mem_range.mp hl; omega
        refine le_trans (hWl2 l) ?_
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf_nn _) (hmono ?_) 2) (sq_nonneg _)
        omega
      calc supΦsq i * ∑ l ∈ Finset.range (q + 1 - i), ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2
          ≤ (KballΦ i * (1 + R₀) ^ 2) *
              ((∑ l ∈ Finset.range (q + 1 - i), (Kw l) ^ 2) * f (q + 3 + 2 * p) ^ 2) := by
            refine mul_le_mul (hsupΦ_region1 i hit) hdata
              (Finset.sum_nonneg (fun l _ => sq_nonneg _))
              (mul_nonneg (hKballΦ_nn i) (sq_nonneg _))
        _ = KballΦ i * (∑ l ∈ Finset.range (q + 1 - i), (Kw l) ^ 2) *
              (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by ring
    simpa only [Finset.sum_mul] using hsum
  have hRegularity2 : (∑ i ∈ flt2, (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
        ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2) ≤
      S2 q * (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by
    rw [hflt2, hS2]
    have hsum : (∑ i ∈ Finset.filter (fun i => ¬i ≤ t) (Finset.range (q + 1)),
          (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
            ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2) ≤
        ∑ i ∈ Finset.filter (fun i => ¬i ≤ t) (Finset.range (q + 1)),
          DW (q - i) * (Kc i) ^ 2 * (1 + R₀) ^ 2 *
            f (q + 3 + 2 * p) ^ 2 := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hit : t < i := by
        have := (Finset.mem_filter.mp hi).2; omega
      have hile : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hβγ : q - i + (w - 1) + dd + 2 * p ≤ q + 3 + 2 * p := by omega
      have hαγ : i + dc ≤ q + 3 + 2 * p := by omega
      have hsum_ok : (i + dc) + (q - i + (w - 1) + dd + 2 * p) ≤ (a + 2) + (q + 3 + 2 * p) := by
        omega
      have hinterp : f (i + dc) * f (q - i + (w - 1) + dd + 2 * p) ≤ R₀ * f (q + 3 + 2 * p) :=
        hs_extreme_interp hf_nn hlc hmono hballf hαγ hβγ hsum_ok
      have hfβγ : f (q - i + (w - 1) + dd + 2 * p) ≤ f (q + 3 + 2 * p) := hmono hβγ
      have hexpand : (1 + f (i + dc)) ^ 2 * f (q - i + (w - 1) + dd + 2 * p) ^ 2 ≤
          (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by
        have hABB : f (i + dc) * f (q - i + (w - 1) + dd + 2 * p) *
            f (q - i + (w - 1) + dd + 2 * p) ≤
            R₀ * f (q + 3 + 2 * p) * f (q + 3 + 2 * p) :=
          mul_le_mul hinterp hfβγ (hf_nn _) (mul_nonneg hR₀ (hf_nn _))
        have hABAB : (f (i + dc) * f (q - i + (w - 1) + dd + 2 * p)) ^ 2 ≤
            (R₀ * f (q + 3 + 2 * p)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (hf_nn _) (hf_nn _)) hinterp 2
        have hBB : f (q - i + (w - 1) + dd + 2 * p) ^ 2 ≤ f (q + 3 + 2 * p) ^ 2 :=
          pow_le_pow_left₀ (hf_nn _) hfβγ 2
        nlinarith only [hABB, hABAB, hBB]
      calc (∑ l ∈ Finset.range (q + 1 - i), supWsq l) * ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
          ≤ (DW (q - i) * f (q - i + (w - 1) + dd + 2 * p) ^ 2) *
              ((Kc i) ^ 2 * (1 + f (i + dc)) ^ 2) := by
            refine mul_le_mul (hsupWsum_region2 q i hit) (hΦl2 i) (sq_nonneg _)
              (mul_nonneg (hDW_nn _) (sq_nonneg _))
        _ = DW (q - i) * (Kc i) ^ 2 *
              ((1 + f (i + dc)) ^ 2 * f (q - i + (w - 1) + dd + 2 * p) ^ 2) := by ring
        _ ≤ DW (q - i) * (Kc i) ^ 2 * ((1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2) :=
            mul_le_mul_of_nonneg_left hexpand (mul_nonneg (hDW_nn _) (sq_nonneg _))
        _ = DW (q - i) * (Kc i) ^ 2 * (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by ring
    simpa only [Finset.sum_mul] using hsum
  have hfinalsq : ‖iteratedCovGrad (I := I) g₀ 0 s₀ q
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
      (diagonalGridGrowthFactor (E := E) q * (S1 q + S2 q)) *
        (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by
    refine le_trans hnormsq (le_trans (le_of_eq hintFW) ?_)
    calc
      diagonalGridGrowthFactor (E := E) q *
          ((∑ i ∈ flt1, supΦsq i * ∑ l ∈ Finset.range (q + 1 - i),
          ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) +
          (∑ i ∈ flt2, (∑ l ∈ Finset.range (q + 1 - i), supWsq l) *
            ‖iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2))
          ≤ diagonalGridGrowthFactor (E := E) q *
              (S1 q * (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 +
                S2 q * (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hRegularity1 hRegularity2) hG_nn
      _ = (diagonalGridGrowthFactor (E := E) q * (S1 q + S2 q)) *
            (1 + R₀) ^ 2 * f (q + 3 + 2 * p) ^ 2 := by ring
  refine le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (hf_nn _))
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg hG_nn (add_nonneg (hS1_nn q) (hS2_nn q)))]
  ring_nf at hfinalsq ⊢
  exact hfinalsq

private lemma coeffContraction_Hs_bound_sharp
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (b₀ dc dd t : ℕ) (hdc : dc ≤ 3) (hdd : dd ≤ 3)
    (ht1 : t + Module.finrank ℝ E / 2 + 1 + dc ≤ a + 2)
    (ht2 : Module.finrank ℝ E / 2 + 1 + dd ≤ t + 4)
    (Kc : ℕ → ℝ)
    (Kw : ℕ → ℝ) :
    ∃ CE : ℕ → ℝ, (∀ j, 0 ≤ CE j) ∧
      ∀ {R₀ : ℝ} (p : ℕ) (T₀ : SmoothCcTensor g₀ 0 2)
        (_hball : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀)
        (Φ : SmoothCcTensor g₀ b₀ 2)
        (_hΦ : ∀ i, ‖iteratedCovGrad (I := I) g₀ b₀ 2 i Φ‖ ≤
          Kc i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + dc : ℕ) : ℝ) T₀‖))
        (W : SmoothCcTensor g₀ 0 b₀)
        (_hW : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ≤
          Kw l * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + dd : ℕ) : ℝ)
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖)
        (j : ℕ),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖ ≤
          CE j * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ)
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖ := by
  classical
  obtain ⟨Cm, hCm_nn, hCm⟩ :=
    master_operatorFieldApplication_jet_le_sharp (I := I) (M := M) g₀ a b₀ 2 dc dd t hdc hdd ht1 ht2
      Kc Kw
  have hstep : ∀ j, ∃ c, 0 ≤ c ∧ ∀ {R₀ : ℝ}
      (p : ℕ) (T₀ : SmoothCcTensor g₀ 0 2)
      (hball : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀)
      (Φ : SmoothCcTensor g₀ b₀ 2)
      (hΦ : ∀ i, ‖iteratedCovGrad (I := I) g₀ b₀ 2 i Φ‖ ≤
        Kc i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + dc : ℕ) : ℝ) T₀‖))
      (W : SmoothCcTensor g₀ 0 b₀)
      (hW : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ≤
        Kw l * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + dd : ℕ) : ℝ)
          (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖),
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖ ≤
        c * (1 + R₀) *
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ)
          (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖ := by
    intro j
    obtain ⟨C1, hC1_nn, hC1⟩ := exists_smoothCcToTensorHs_le_iteratedCovGrad_sum g₀ j
    refine ⟨C1 * ∑ q ∈ Finset.range (j + 1), Cm q,
      mul_nonneg hC1_nn (Finset.sum_nonneg (fun q _ => hCm_nn q)),
      fun {R₀} p T₀ hball Φ hΦ W hW => ?_⟩
    have hR₀ : 0 ≤ R₀ := (norm_nonneg _).trans hball
    have hjet := hCm p T₀ hball Φ hΦ W hW
    calc ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖
        ≤ C1 * ∑ q ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 q
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖ :=
          hC1 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)
      _ ≤ C1 * ∑ q ∈ Finset.range (j + 1), (Cm q * (1 + R₀)) *
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ)
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q hq => ?_)) hC1_nn
          have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          refine le_trans (hjet q) (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hCm_nn q) (by linarith)))
          exact smoothCcToTensorHs_norm_mono (I := I) (M := M) g₀
            (by exact_mod_cast (by omega : q + 3 ≤ j + 3)) _
      _ = (C1 * ∑ q ∈ Finset.range (j + 1), Cm q) * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ)
              (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀)‖ := by
          have hsum : (∑ q ∈ Finset.range (j + 1), Cm q * (1 + R₀)) =
              (∑ q ∈ Finset.range (j + 1), Cm q) * (1 + R₀) := by
            rw [Finset.sum_mul]
          rw [← Finset.sum_mul]
          rw [hsum]
          ring
  choose CE hCE_nn hCE using hstep
  exact ⟨CE, hCE_nn,
    fun {R₀} p T₀ hball Φ hΦ W hW j => hCE j p T₀ hball Φ hΦ W hW⟩

private lemma fixed_coeffContraction_Hs_of_jet_le
    (g₀ : SmoothRiemannianMetric I M) (b₀ : ℕ) (Φ : SmoothCcTensor g₀ b₀ 2)
    (Kw : ℕ → ℝ) (hKw_nn : ∀ l, 0 ≤ Kw l) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {R₀ : ℝ}, 0 ≤ R₀ → ∀ (W : SmoothCcTensor g₀ 0 b₀) (S : SmoothCcTensor g₀ 0 2),
        (∀ l, ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ≤
          Kw l * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 3 : ℕ) : ℝ) S‖) →
        ∀ j,
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖ ≤
            C j * (1 + R₀) *
              ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := by
  classical
  obtain ⟨Capp, hCapp_nn, hCapp⟩ :=
    exists_operatorFieldApplication_iteratedCovGrad_l2_window_bound (I := I) (M := M) g₀ b₀ 2 Φ
  choose Chs hChs_nn hChs using fun j : ℕ =>
    exists_smoothCcToTensorHs_le_iteratedCovGrad_sum
      (I := I) (M := M) g₀ j
  refine ⟨fun j => Chs j *
      ∑ q ∈ Finset.range (j + 1), Capp q * ∑ l ∈ Finset.range (q + 1), Kw l,
    fun j => mul_nonneg (hChs_nn j)
      (Finset.sum_nonneg (fun q _ => mul_nonneg (hCapp_nn q)
        (Finset.sum_nonneg (fun l _ => hKw_nn l)))), ?_⟩
  intro R₀ hR₀ W S hW j
  set Q := ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ with hQdef
  have hQ_nn : 0 ≤ Q := norm_nonneg _
  have hjet : ∀ q ∈ Finset.range (j + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 2 q
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖ ≤
        (Capp q * ∑ l ∈ Finset.range (q + 1), Kw l) * ((1 + R₀) * Q) := by
    intro q hq
    have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hinner :
        (∑ l ∈ Finset.range (q + 1), ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖) ≤
          (∑ l ∈ Finset.range (q + 1), Kw l) * ((1 + R₀) * Q) := by
      calc
        ∑ l ∈ Finset.range (q + 1), ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖
            ≤ ∑ l ∈ Finset.range (q + 1), Kw l * ((1 + R₀) * Q) := by
            refine Finset.sum_le_sum (fun l hl => ?_)
            have hlj : l ≤ j := by
              have hlq : l ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
              omega
            refine le_trans (hW l) ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hKw_nn l)
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact smoothCcToTensorHs_norm_mono (I := I) (M := M) g₀
              (by exact_mod_cast (by omega : l + 3 ≤ j + 3)) S
          _ = (∑ l ∈ Finset.range (q + 1), Kw l) * ((1 + R₀) * Q) := by
            rw [Finset.sum_mul]
    calc
      ‖iteratedCovGrad (I := I) g₀ 0 2 q
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖
          ≤ Capp q * ∑ l ∈ Finset.range (q + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ := hCapp W q
      _ ≤ Capp q * ((∑ l ∈ Finset.range (q + 1), Kw l) * ((1 + R₀) * Q)) :=
        mul_le_mul_of_nonneg_left hinner (hCapp_nn q)
      _ = (Capp q * ∑ l ∈ Finset.range (q + 1), Kw l) * ((1 + R₀) * Q) := by ring
  calc
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖
        ≤ Chs j * ∑ q ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 2 q
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)‖ :=
          hChs j (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ 2 Φ W)
    _ ≤ Chs j * ∑ q ∈ Finset.range (j + 1),
          (Capp q * ∑ l ∈ Finset.range (q + 1), Kw l) * ((1 + R₀) * Q) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hjet) (hChs_nn j)
    _ = (Chs j * ∑ q ∈ Finset.range (j + 1),
          Capp q * ∑ l ∈ Finset.range (q + 1), Kw l) * (1 + R₀) * Q := by
        rw [← Finset.sum_mul]
        ring

omit [BoundarylessManifold I M] in
private lemma coeff_jet_linear_of_sq (g₀ : SmoothRiemannianMetric I M)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i)
    (Cbr : ℕ → ℝ) (hCbr_nn : ∀ m, 0 ≤ Cbr m)
    (hCbr : ∀ (m : ℕ) (Z : SmoothCcTensor g₀ 0 2),
      ∑ j ∈ Finset.range (m + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j Z‖ ≤
        Cbr m * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) Z‖)
    (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2)
    (hjets : ∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
      Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2))
    (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ≤
      Real.sqrt (Kc i) * (1 + Cbr (i + 1)) *
        (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 1 : ℕ) : ℝ) T₀‖) := by
  set y : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 1 : ℕ) : ℝ) T₀‖ with hy_def
  set c : ℝ := Cbr (i + 1) with hc_def
  have hy_nn : 0 ≤ y := norm_nonneg _
  have hc_nn : 0 ≤ c := hCbr_nn (i + 1)
  have hA : (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤
      (c * y) ^ 2 := by
    have h1 : (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤
        (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
    have h2 : (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) ≤ c * y :=
      hCbr (i + 1) T₀
    refine le_trans h1 ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => norm_nonneg _)) h2 2
  have hsq : ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
      Kc i * ((1 + c) * (1 + y)) ^ 2 := by
    have hone : 1 + (∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤ ((1 + c) * (1 + y)) ^ 2 := by
      nlinarith only [hA, mul_nonneg hc_nn hy_nn, sq_nonneg (c * y), hc_nn, hy_nn,
        mul_nonneg (mul_nonneg hc_nn hy_nn) (mul_nonneg hc_nn hy_nn)]
    exact le_trans (hjets i) (mul_le_mul_of_nonneg_left hone (hKc_nn i))
  have hrhs_nn : 0 ≤ Real.sqrt (Kc i) * (1 + c) * (1 + y) := by positivity
  refine le_of_sq_le_sq ?_ hrhs_nn
  calc ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2
      ≤ Kc i * ((1 + c) * (1 + y)) ^ 2 := hsq
    _ = (Real.sqrt (Kc i) * (1 + c) * (1 + y)) ^ 2 := by
        rw [show (Real.sqrt (Kc i) * (1 + c) * (1 + y)) ^ 2 =
          Real.sqrt (Kc i) ^ 2 * ((1 + c) * (1 + y)) ^ 2 by ring,
          Real.sq_sqrt (hKc_nn i)]

private lemma sum_sq_le_add_sq {a b x y : ℝ}
    (ha : a ^ 2 ≤ x ^ 2) (hb : b ^ 2 ≤ y ^ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a ^ 2 + b ^ 2 ≤ (x + y) ^ 2 := by
  nlinarith only [ha, hb, mul_nonneg hx hy]

theorem exists_coeffContraction_covGrad_secondCovGrad_affine_l2_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ Cgrad : ℝ, 0 ≤ Cgrad ∧
      ∀ {R₀ : ℝ}, 0 ≤ R₀ → ∀
        (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
          Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2)) →
        ∀ S : SmoothCcTensor g₀ 0 2,
          ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 1)
              (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)
              (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ≤
            Cgrad * (1 + R₀) *
              ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ := by
  classical
  set w := Module.finrank ℝ E / 2 + 2 with hwdef
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ := jet_fibreNormSq_sup_le_sharp (I := I) (M := M) g₀ (2 + 2) 2
  obtain ⟨CbrA, hCbrA_nn, hCbrA⟩ :=
    exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ (a + 2)
  obtain ⟨Cj0, hCj0_nn, hCj0⟩ := iteratedCovGrad_le_connLap_add (I := I) (M := M) g₀ 0
  set BackgroundradSq : ℝ := Cemb 1 *
    ∑ m ∈ Finset.range w, Kc (1 + m) * (1 + CbrA ^ 2) with hBackgroundradSq_def
  have hBackgroundradSq_nn : 0 ≤ BackgroundradSq := mul_nonneg (hCemb_nn 1)
    (Finset.sum_nonneg (fun m _ => mul_nonneg (hKc_nn _)
      (by nlinarith only [sq_nonneg CbrA])))
  set Backgroundrad : ℝ := Real.sqrt BackgroundradSq with hBackgroundrad_def
  have hBackgroundrad_nn : 0 ≤ Backgroundrad := Real.sqrt_nonneg _
  refine ⟨Backgroundrad * (1 + Cj0), mul_nonneg hBackgroundrad_nn (by linarith [hCj0_nn]), ?_⟩
  intro R₀ hR₀ C₂ T₀ hball hjets S
  set Bsq : ℝ := (CbrA * R₀) ^ 2 with hBsq_def
  have hBsq_nn : 0 ≤ Bsq := sq_nonneg _
  have hballA : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a + 2 : ℕ) : ℝ) T₀‖ ≤ R₀ := by
    rw [norm_smoothCc_congr (I := I) (M := M) g₀
      (show ((a + 2 : ℕ) : ℝ) = (a : ℝ) + 2 by push_cast; ring) T₀]
    exact hball
  have hjetball : ∀ m : ℕ, m ≤ a →
      (∑ j ∈ Finset.range (m + 3), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤ Bsq := by
    intro m hm
    have hsub : (∑ j ∈ Finset.range (m + 3), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤
        ∑ j ∈ Finset.range (a + 2 + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => sq_nonneg _)
    have hsq : (∑ j ∈ Finset.range (a + 2 + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤
        (∑ j ∈ Finset.range (a + 2 + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
    have hbr := hCbrA T₀
    have hchain : (∑ j ∈ Finset.range (a + 2 + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) ≤
        CbrA * R₀ := by
      refine le_trans hbr ?_
      exact mul_le_mul_of_nonneg_left hballA hCbrA_nn
    refine le_trans hsub (le_trans hsq ?_)
    rw [hBsq_def]
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hchain 2
  have hcovGrad_eq : iteratedCovGrad (I := I) g₀ (2 + 2) 2 1 C₂ =
      covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂ := by
    rw [iteratedCovGrad_succ (I := I) (M := M) g₀ (2 + 2) 2 0 C₂,
      iteratedCovGrad_zero (I := I) (M := M) g₀ (2 + 2) 2 C₂]
  have hΦ : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) (2 + 1) x
      ((covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂).toSection x) ≤
        (Backgroundrad * (1 + R₀)) ^ 2 := by
    intro x
    rw [← hcovGrad_eq]
    refine le_trans (hCemb C₂ 1 x) ?_
    have hfactor : 1 + Bsq ≤ (1 + CbrA ^ 2) * (1 + R₀) ^ 2 := by
      rw [hBsq_def]
      nlinarith only [hCbrA_nn, hR₀, sq_nonneg CbrA, sq_nonneg R₀,
        mul_nonneg hCbrA_nn hR₀]
    have hsum : (∑ m ∈ Finset.range w,
        ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 (1 + m) C₂‖ ^ 2) ≤
        (∑ m ∈ Finset.range w, Kc (1 + m) * (1 + CbrA ^ 2)) *
          (1 + R₀) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hmw : m < w := Finset.mem_range.mp hm
      have hjet := hjets (1 + m)
      have hball_m : (∑ j ∈ Finset.range (1 + m + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤ Bsq := by
        have := hjetball m (by omega)
        rw [show (1 + m + 2 : ℕ) = m + 3 by omega]
        exact this
      have hone : 1 + (∑ j ∈ Finset.range (1 + m + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) ≤ 1 + Bsq := by
        linarith [hball_m]
      calc
        ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 (1 + m) C₂‖ ^ 2
            ≤ Kc (1 + m) * (1 + ∑ j ∈ Finset.range (1 + m + 2),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) := hjet
        _ ≤ Kc (1 + m) * (1 + Bsq) := mul_le_mul_of_nonneg_left hone (hKc_nn _)
        _ ≤ Kc (1 + m) * ((1 + CbrA ^ 2) * (1 + R₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hfactor (hKc_nn _)
        _ = (Kc (1 + m) * (1 + CbrA ^ 2)) * (1 + R₀) ^ 2 := by ring
    calc
      Cemb 1 * ∑ m ∈ Finset.range w,
          ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 (1 + m) C₂‖ ^ 2
          ≤ Cemb 1 * ((∑ m ∈ Finset.range w, Kc (1 + m) * (1 + CbrA ^ 2)) *
            (1 + R₀) ^ 2) := mul_le_mul_of_nonneg_left hsum (hCemb_nn 1)
      _ = (Backgroundrad * (1 + R₀)) ^ 2 := by
        rw [mul_pow, hBackgroundrad_def, Real.sq_sqrt hBackgroundradSq_nn, hBackgroundradSq_def]
        ring
  have hL2 : ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 1)
      (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)
      (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ≤
      (Backgroundrad * (1 + R₀)) * ‖iteratedCovGrad (I := I) g₀ 0 2 2 S‖ :=
    operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left (I := I) (M := M) g₀ (2 + 2)
      (2 + 1)
      (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)
      (iteratedCovGrad (I := I) g₀ 0 2 2 S) (Backgroundrad * (1 + R₀))
      (mul_nonneg hBackgroundrad_nn (by linarith)) hΦ
  have hjet := hCj0 S
  have hdrop := smoothCcToTensorHs_rawConnLap_order_le (I := I) (M := M) g₀ 0 S
  have hdrop_congr : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 2 : ℕ) : ℝ) S‖ =
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ :=
    norm_smoothCc_congr (I := I) (M := M) g₀ (by push_cast; ring) S
  have hmono : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 1 : ℕ) : ℝ) S‖ ≤
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ :=
    smoothCcToTensorHs_norm_mono (I := I) (M := M) g₀ (by push_cast; norm_num) S
  have hΔ0 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ ≤
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ := by
    rw [← hdrop_congr]; exact hdrop
  have h2jet : ‖iteratedCovGrad (I := I) g₀ 0 2 2 S‖ ≤
      (1 + Cj0) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ := by
    nlinarith only [hjet, hΔ0, hmono, hCj0_nn,
      norm_nonneg (smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S),
      mul_le_mul_of_nonneg_left hmono hCj0_nn]
  calc ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 1)
        (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)
        (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖
      ≤ (Backgroundrad * (1 + R₀)) * ‖iteratedCovGrad (I := I) g₀ 0 2 2 S‖ := hL2
    _ ≤ (Backgroundrad * (1 + R₀)) *
          ((1 + Cj0) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖) :=
        mul_le_mul_of_nonneg_left h2jet (mul_nonneg hBackgroundrad_nn (by linarith))
    _ = (Backgroundrad * (1 + Cj0)) * (1 + R₀) *
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ := by
        ring

theorem exists_coeffContraction_covGrad_secondCovGrad_l2_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ Cgrad : ℝ, 0 ≤ Cgrad ∧
      ∀ (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
          Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2)) →
        ∀ S : SmoothCcTensor g₀ 0 2,
          ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 1)
              (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)
              (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ≤
            Cgrad * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ := by
  obtain ⟨Cgrad, hCgrad_nn, hCgrad⟩ :=
    exists_coeffContraction_covGrad_secondCovGrad_affine_l2_le
      (I := I) (M := M) g₀ a ha Kc hKc_nn
  refine ⟨Cgrad * (1 + R₀), mul_nonneg hCgrad_nn (by linarith), ?_⟩
  intro C₂ T₀ hball hjets S
  exact hCgrad hR₀ C₂ T₀ hball hjets S

theorem exists_rawConnLap_coeffContraction_secondCovGrad_commutator_Hs_family_affine_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ CEcomm : ℕ → ℝ, (∀ j, 0 ≤ CEcomm j) ∧
      ∀ {R₀ : ℝ}, 0 ≤ R₀ → ∀ (j : ℕ)
        (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
          Kc i * (1 + ∑ j' ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j' T₀‖ ^ 2)) →
        ∀ (S : SmoothCcTensor g₀ 0 2),
        (∃ p : ℕ, S = oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀) →
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
                (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
                  (iteratedCovGrad (I := I) g₀ 0 2 2 S)) -
              DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
                (iteratedCovGrad (I := I) g₀ 0 2 2
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)))‖ ≤
          CEcomm j * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := by
  classical
  set Cbr : ℕ → ℝ := fun m =>
    (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ m).choose
    with hCbrdef
  have hCbr_nn : ∀ m, 0 ≤ Cbr m := fun m =>
    (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ m).choose_spec.1
  have hCbr : ∀ (m : ℕ) (Z : SmoothCcTensor g₀ 0 2),
      ∑ j ∈ Finset.range (m + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j Z‖ ≤
        Cbr m * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) Z‖ :=
    fun m Z =>
      (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs
        (I := I) (M := M) g₀ m).choose_spec.2 Z
  set KcLin : ℕ → ℝ := fun i => Real.sqrt (Kc i) * (1 + Cbr (i + 1)) with hKcLindef
  obtain ⟨Kptc2, hKptc2_nn, hKptc2⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g₀ 2
  obtain ⟨Kptc3, hKptc3_nn, hKptc3⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g₀ (2 + 1)
  obtain ⟨Cm4in, hCm4in_nn, hCm4in⟩ :=
    master_operatorFieldApplication_jet_le_sharp (I := I) (M := M) g₀ a (2 + 2) (2 + 2) 3 2
      (Module.finrank ℝ E / 2 - 1) (by omega) (by omega) (by omega) (by omega)
      (fun i => KcLin (i + 2)) (fun l => Cbr (l + 2))
  obtain ⟨Cm56in, hCm56in_nn, hCm56in⟩ :=
    master_operatorFieldApplication_jet_le_sharp (I := I) (M := M) g₀ a (2 + 2 + 1) (2 + 2) 2 3
      (Module.finrank ℝ E / 2) (by omega) (by omega) (by omega) (by omega)
      (fun i => Real.sqrt (Module.finrank ℝ E) * KcLin (i + 1))
      (fun l => Cbr (l + 3))
  obtain ⟨CE2, hCE2_nn, hCE2⟩ :=
    coeffContraction_Hs_bound_sharp (I := I) (M := M) g₀ a (2 + 2) 1 2
      (Module.finrank ℝ E / 2 - 1) (by omega) (by omega) (by omega) (by omega)
      KcLin (fun l => Kptc2 (1 + l) * Cbr (l + 2))
  obtain ⟨CE3, hCE3_nn, hCE3⟩ :=
    coeffContraction_Hs_bound_sharp (I := I) (M := M) g₀ a (2 + 2) 1 2
      (Module.finrank ℝ E / 2 - 1) (by omega) (by omega) (by omega) (by omega)
      KcLin (fun l => Kptc3 l * Cbr (l + 2))
  obtain ⟨CE4, hCE4_nn, hCE4⟩ :=
    fixed_coeffContraction_Hs_of_jet_le (I := I) (M := M) g₀ (2 + 2)
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2) Cm4in hCm4in_nn
  obtain ⟨CE56, hCE56_nn, hCE56⟩ :=
    fixed_coeffContraction_Hs_of_jet_le (I := I) (M := M) g₀ (2 + 2)
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2) Cm56in hCm56in_nn
  refine ⟨fun j => CE2 j + CE3 j + CE4 j + CE56 j + CE56 j,
    fun j => by
      have := hCE2_nn j; have := hCE3_nn j; have := hCE4_nn j; have := hCE56_nn j
      positivity, ?_⟩
  intro R₀ hR₀ j C₂ T₀ hball hjets S hSfam
  obtain ⟨p, rfl⟩ := hSfam
  set S := oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀ with hSdef
  set DT₂ := DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2 with hDT₂def
  have hCtame : ∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ≤
      KcLin i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 1 : ℕ) : ℝ) T₀‖) :=
    fun i => coeff_jet_linear_of_sq (I := I) (M := M) g₀ Kc hKc_nn Cbr hCbr_nn hCbr C₂ T₀ hjets i
  have hΦ4jet : ∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) (2 + 2) i
      (covGrad (I := I) (M := M) g₀ (2 + 2) (2 + 1)
        (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))‖ ≤
      KcLin (i + 2) *
        (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) T₀‖) := by
    intro i
    have hcomp : ‖iteratedCovGrad (I := I) g₀ (2 + 2) (2 + 2) i
        (covGrad (I := I) (M := M) g₀ (2 + 2) (2 + 1)
          (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))‖ =
        ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 (2 + i) C₂‖ :=
      DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := (2 + 2)) 2 2 i C₂
    rw [hcomp, show (2 + i : ℕ) = (i + 2 : ℕ) from by omega]
    have h := hCtame (i + 2)
    rw [show ((i + 2 + 1 : ℕ) : ℝ) = ((i + 3 : ℕ) : ℝ) from by push_cast; ring] at h
    exact h
  have hΦ5jet : ∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2 + 1) (2 + 2) i
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) (2 + 1)
        (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))‖ ≤
      Real.sqrt (Module.finrank ℝ E) * KcLin (i + 1) *
        (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 : ℕ) : ℝ) T₀‖) := by
    intro i
    have hcomp : ‖iteratedCovGrad (I := I) g₀ (2 + 2) (2 + 1) i
        (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)‖ =
        ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 (1 + i) C₂‖ :=
      DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := (2 + 2)) 2 1 i C₂
    refine le_trans (iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g₀ (2 + 2) (2 + 1) i
      (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)) ?_
    rw [hcomp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h := hCtame (1 + i)
    have hKeq : KcLin (1 + i) = KcLin (i + 1) := by rw [Nat.add_comm]
    have hHeq : ((1 + i + 1 : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hKeq, hHeq] at h
    exact h
  have hΦ6jet : ∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2 + 1) (2 + 2) i
      (covGrad (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂))‖ ≤
      Real.sqrt (Module.finrank ℝ E) * KcLin (i + 1) *
        (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 : ℕ) : ℝ) T₀‖) := by
    intro i
    have hcomp : ‖iteratedCovGrad (I := I) g₀ (2 + 2 + 1) (2 + 2) i
        (covGrad (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂))‖ =
        ‖iteratedCovGrad (I := I) g₀ (2 + 2 + 1) (2 + 1) (1 + i)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂)‖ :=
      DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := (2 + 2 + 1)) (2 + 1) 1 i
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂)
    rw [hcomp]
    have hslot := iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g₀ (2 + 2) 2 (1 + i) C₂
    refine le_trans hslot ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h := hCtame (1 + i)
    have hKeq : KcLin (1 + i) = KcLin (i + 1) := by rw [Nat.add_comm]
    have hHeq : ((1 + i + 1 : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hKeq, hHeq] at h
    exact h
  have hSjet : ∀ (m : ℕ), ‖iteratedCovGrad (I := I) g₀ 0 2 m S‖ ≤
      Cbr m * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) S‖ := by
    intro m
    refine le_trans ?_ (hCbr m S)
    exact Finset.single_le_sum (f := fun k => ‖iteratedCovGrad (I := I) g₀ 0 2 k S‖)
      (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hWdata : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
      (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ≤
      Cbr (l + 2) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 2 : ℕ) : ℝ) S‖ := by
    intro l
    have heq : ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
        (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (2 + l) S‖ :=
      DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := 0) 2 2 l S
    rw [heq, show (2 + l : ℕ) = (l + 2 : ℕ) from by omega]
    exact hSjet (l + 2)
  have hWdata3 : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2 + 1) l
      (covGrad (I := I) (M := M) g₀ 0 (2 + 2) (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤
      Cbr (l + 3) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 3 : ℕ) : ℝ) S‖ := by
    intro l
    have heq : ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2 + 1) l
        (covGrad (I := I) (M := M) g₀ 0 (2 + 2) (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (3 + l) S‖ :=
      DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := 0) 2 3 l S
    rw [heq, show (3 + l : ℕ) = (l + 3 : ℕ) from by omega]
    exact hSjet (l + 3)
  have hW2 : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
      (covGrad (I := I) (M := M) g₀ 0 (2 + 1) (pointwiseTensorCurv (I := I) (M := M) g₀ 2 S))‖ ≤
      (Kptc2 (1 + l) * Cbr (l + 2)) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 2 : ℕ) : ℝ) S‖ := by
    intro l
    have hcomp : ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
        (covGrad (I := I) (M := M) g₀ 0 (2 + 1)
          (pointwiseTensorCurv (I := I) (M := M) g₀ 2 S))‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) (1 + l)
          (pointwiseTensorCurv (I := I) (M := M) g₀ 2 S)‖ :=
      DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := 0) (2 + 1) 1 l
        (pointwiseTensorCurv (I := I) (M := M) g₀ 2 S)
    rw [hcomp]
    refine le_trans (hKptc2 (1 + l) S) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hKptc2_nn _)
    rw [show (1 + l + 2 : ℕ) = (l + 2) + 1 from by omega]
    exact hCbr (l + 2) S
  have hW3 : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
      (pointwiseTensorCurv (I := I) (M := M) g₀ (2 + 1)
        (covGrad (I := I) (M := M) g₀ 0 2 S))‖ ≤
      (Kptc3 l * Cbr (l + 2)) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 2 : ℕ) : ℝ) S‖ := by
    intro l
    refine le_trans (hKptc3 l (covGrad (I := I) (M := M) g₀ 0 2 S)) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hKptc3_nn _)
    have hstep : (∑ b ∈ Finset.range (l + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) b (covGrad (I := I) (M := M) g₀ 0 2 S)‖) ≤
        ∑ k ∈ Finset.range (l + 2 + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 k S‖ := by
      have heq : (∑ b ∈ Finset.range (l + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) b (covGrad (I := I) (M := M) g₀ 0 2 S)‖) =
          ∑ b ∈ Finset.range (l + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 (b + 1) S‖ := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have hac : ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) b
            (covGrad (I := I) (M := M) g₀ 0 2 S)‖ =
            ‖iteratedCovGrad (I := I) g₀ 0 2 (1 + b) S‖ :=
          DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g₀ (r := 0) 2 1 b S
        rw [hac, show (1 + b : ℕ) = (b + 1 : ℕ) from by omega]
      rw [heq]
      have hsr := Finset.sum_range_succ' (fun k => ‖iteratedCovGrad (I := I) g₀ 0 2 k S‖) (l + 2)
      have h0 : 0 ≤ ‖iteratedCovGrad (I := I) g₀ 0 2 0 S‖ := norm_nonneg _
      linarith [hsr, h0]
    refine le_trans hstep ?_
    exact hCbr (l + 2) S
  have hINNER4 : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 2)
          (covGrad (I := I) (M := M) g₀ (2 + 2) (2 + 1)
            (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))
          (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤
      (Cm4in l * (1 + R₀)) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 3 : ℕ) : ℝ) S‖ :=
    fun l => hCm4in p T₀ hball _ hΦ4jet _ hWdata l
  have hINNER5 : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) (2 + 1)
            (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))
          (covGrad (I := I) (M := M) g₀ 0 (2 + 2)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)))‖ ≤
      (Cm56in l * (1 + R₀)) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 3 : ℕ) : ℝ) S‖ :=
    fun l => hCm56in p T₀ hball _ hΦ5jet _ hWdata3 l
  have hINNER6 : ∀ l, ‖iteratedCovGrad (I := I) g₀ 0 (2 + 2) l
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 2)
          (covGrad (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂))
          (covGrad (I := I) (M := M) g₀ 0 (2 + 2)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)))‖ ≤
      (Cm56in l * (1 + R₀)) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 3 : ℕ) : ℝ) S‖ :=
    fun l => hCm56in p T₀ hball _ hΦ6jet _ hWdata3 l
  have hbt2 := hCE2 p T₀ hball C₂ hCtame _ hW2 j
  have hbt3 := hCE3 p T₀ hball C₂ hCtame _ hW3 j
  have hbt4 := hCE4 hR₀ _ S hINNER4 j
  have hbt5 := hCE56 hR₀ _ S hINNER5 j
  have hbt6 := hCE56 hR₀ _ S hINNER6 j
  have hcomm := rawConnLap_operatorFieldApplication_iteratedCovGrad_two_comm (I := I) g₀ 2 2 C₂ S
  have hdecomp : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂ (iteratedCovGrad (I := I) g₀ 0 2 2 S)) -
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (covGrad (I := I) (M := M) g₀ 0 (2 + 1)
            (pointwiseTensorCurv (I := I) (M := M) g₀ 2 S)) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (pointwiseTensorCurv (I := I) (M := M) g₀ (2 + 1)
            (covGrad (I := I) (M := M) g₀ 0 2 S)) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 DT₂
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 2)
            (covGrad (I := I) (M := M) g₀ (2 + 2) (2 + 1)
              (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 DT₂
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 2)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) (2 + 1)
              (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))
            (covGrad (I := I) (M := M) g₀ 0 (2 + 2)
              (iteratedCovGrad (I := I) g₀ 0 2 2 S))) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 DT₂
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 2)
            (covGrad (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂))
            (covGrad (I := I) (M := M) g₀ 0 (2 + 2)
              (iteratedCovGrad (I := I) g₀ 0 2 2 S))) := by
    rw [hcomm, hDT₂def]
    abel
  rw [hdecomp]
  have hQS_nn : 0 ≤ ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ :=
    norm_nonneg _
  set u2 := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
    (covGrad (I := I) (M := M) g₀ 0 (2 + 1)
      (pointwiseTensorCurv (I := I) (M := M) g₀ 2 S)) with hu2
  set u3 := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
    (pointwiseTensorCurv (I := I) (M := M) g₀ (2 + 1)
      (covGrad (I := I) (M := M) g₀ 0 2 S)) with hu3
  set u4 := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 DT₂
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 2)
      (covGrad (I := I) (M := M) g₀ (2 + 2) (2 + 1)
        (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))
      (iteratedCovGrad (I := I) g₀ 0 2 2 S)) with hu4
  set u5 := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 DT₂
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 2)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) (2 + 1)
        (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂))
      (covGrad (I := I) (M := M) g₀ 0 (2 + 2)
        (iteratedCovGrad (I := I) g₀ 0 2 2 S))) with hu5
  set u6 := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 DT₂
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 2)
      (covGrad (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂))
      (covGrad (I := I) (M := M) g₀ 0 (2 + 2)
        (iteratedCovGrad (I := I) g₀ 0 2 2 S))) with hu6
  have htri : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
      (u2 + u3 + u4 + u5 + u6)‖ ≤
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u2‖ +
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u3‖ +
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u4‖ +
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u5‖ +
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u6‖ := by
    rw [smoothCcToTensorHs_add, smoothCcToTensorHs_add, smoothCcToTensorHs_add,
      smoothCcToTensorHs_add]
    refine le_trans (norm_add_le _ _) ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans (norm_add_le _ _) ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans (norm_add_le _ _) ?_
    refine add_le_add ?_ (le_refl _)
    exact norm_add_le _ _
  refine le_trans htri ?_
  have e2 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u2‖ ≤
      CE2 j * (1 + R₀) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := hbt2
  have e3 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u3‖ ≤
      CE3 j * (1 + R₀) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := hbt3
  have e4 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u4‖ ≤
      CE4 j * (1 + R₀) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := hbt4
  have e5 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u5‖ ≤
      CE56 j * (1 + R₀) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := hbt5
  have e6 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u6‖ ≤
      CE56 j * (1 + R₀) *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := hbt6
  calc ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u2‖ +
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u3‖ +
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u4‖ +
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u5‖ +
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) u6‖
      ≤ CE2 j * (1 + R₀) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ +
          CE3 j * (1 + R₀) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ +
          CE4 j * (1 + R₀) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ +
          CE56 j * (1 + R₀) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ +
          CE56 j * (1 + R₀) * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ :=
        add_le_add (add_le_add (add_le_add (add_le_add e2 e3) e4) e5) e6
    _ = ((CE2 j + CE3 j + CE4 j + CE56 j + CE56 j) * (1 + R₀)) *
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := by ring

theorem exists_rawConnLap_coeffContraction_secondCovGrad_commutator_Hs_family_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ CEcomm : ℕ → ℝ, (∀ j, 0 ≤ CEcomm j) ∧
      ∀ (j : ℕ) (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
          Kc i * (1 + ∑ j' ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j' T₀‖ ^ 2)) →
        ∀ (S : SmoothCcTensor g₀ 0 2),
        (∃ p : ℕ, S = oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀) →
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
                (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
                  (iteratedCovGrad (I := I) g₀ 0 2 2 S)) -
              DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
                (iteratedCovGrad (I := I) g₀ 0 2 2
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)))‖ ≤
          CEcomm j * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 3 : ℕ) : ℝ) S‖ := by
  obtain ⟨CEcomm, hCEcomm_nn, hCEcomm⟩ :=
    exists_rawConnLap_coeffContraction_secondCovGrad_commutator_Hs_family_affine_le
      (I := I) (M := M) g₀ a ha Kc hKc_nn
  refine ⟨fun j => CEcomm j * (1 + R₀),
    fun j => mul_nonneg (hCEcomm_nn j) (by linarith), ?_⟩
  intro j C₂ T₀ hball hjets S hSfam
  exact hCEcomm hR₀ j C₂ T₀ hball hjets S hSfam

theorem exists_coeffContraction_secondCovGrad_smallFibreCoeff_Hs_family_affine_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a)
    (εC : ℝ) (hεC_nn : 0 ≤ εC) (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ Clower : ℕ → ℝ, (∀ j, 0 ≤ Clower j) ∧
      ∀ {R₀ : ℝ}, 0 ≤ R₀ → ∀
        (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x (C₂.toSection x) ≤ εC ^ 2) →
        (∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
          Kc i * (1 + ∑ j' ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j' T₀‖ ^ 2)) →
        ∀ (j : ℕ) (S : SmoothCcTensor g₀ 0 2),
        (∃ p : ℕ, S = oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀) →
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
              (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤
          εC * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ +
            Clower j * (1 + R₀) *
              ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 1 : ℕ) : ℝ) S‖ := by
  classical
  obtain ⟨CEcomm, hCEcomm_nn, hCEcomm⟩ :=
    exists_rawConnLap_coeffContraction_secondCovGrad_commutator_Hs_family_affine_le
      (I := I) (M := M) g₀ a ha Kc hKc_nn
  obtain ⟨Cgrad, hCgrad_nn, hCgrad⟩ :=
    exists_coeffContraction_covGrad_secondCovGrad_affine_l2_le
      (I := I) (M := M) g₀ a ha Kc hKc_nn
  obtain ⟨Cj0, hCj0_nn, hCj0⟩ := iteratedCovGrad_le_connLap_add (I := I) (M := M) g₀ 0
  obtain ⟨Cj1, hCj1_nn, hCj1⟩ := iteratedCovGrad_le_connLap_add (I := I) (M := M) g₀ 1
  set Mbase : ℝ := εC * (1 + Cj0) + (Cgrad + εC * Cj1) + εC * Cj0 + 1 with hMbase_def
  have hMbase_nn : 0 ≤ Mbase := by rw [hMbase_def]; positivity
  set ClowerFn : ℕ → ℝ := fun j => Mbase + ∑ i ∈ Finset.range j, CEcomm i with hClowerFn_def
  have hClowerFn_nn : ∀ j, 0 ≤ ClowerFn j := fun j => by
    rw [hClowerFn_def]
    exact add_nonneg hMbase_nn (Finset.sum_nonneg fun i _ => hCEcomm_nn i)
  refine ⟨ClowerFn, hClowerFn_nn, ?_⟩
  intro R₀ hR₀ C₂ T₀ hball hsup hjets
  have harm : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂ (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ≤
        εC * ‖iteratedCovGrad (I := I) g₀ 0 2 2 S‖ := fun S =>
    operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left (I := I) (M := M) g₀ (2 + 2) 2 C₂
      (iteratedCovGrad (I := I) g₀ 0 2 2 S) εC hεC_nn hsup
  have hG0 : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤
        εC * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ +
          ClowerFn 0 * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 1 : ℕ) : ℝ) S‖ := by
    intro S
    have hHs0 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ =
        ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ := by
      rw [show ((0 : ℕ) : ℝ) = (0 : ℝ) by norm_num, smoothCcToTensorHs_zero_norm_eq,
        SmoothCcTensor.norm_toL2]
    have hjet := hCj0 S
    have hP0_nn : 0 ≤ ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ := norm_nonneg _
    have hQ1_nn : 0 ≤ ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 1 : ℕ) : ℝ) S‖ :=
      norm_nonneg _
    rw [hHs0]
    have hClf0 : ClowerFn 0 = Mbase := by
      rw [hClowerFn_def]; simp
    rw [hClf0]
    have hstep : ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ≤
        εC * (‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ +
          Cj0 * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 1 : ℕ) : ℝ) S‖) :=
      le_trans (harm S) (mul_le_mul_of_nonneg_left hjet hεC_nn)
    have hMbase_ge : εC * Cj0 ≤ Mbase * (1 + R₀) := by
      have hbase : εC * Cj0 ≤ Mbase := by
        rw [hMbase_def]
        nlinarith only [hεC_nn, hCj0_nn, hCgrad_nn, hCj1_nn,
          mul_nonneg hεC_nn hCj0_nn, mul_nonneg hεC_nn hCj1_nn]
      nlinarith only [hbase, hMbase_nn, hR₀, mul_nonneg hMbase_nn hR₀]
    nlinarith only [hstep, hMbase_ge, hP0_nn, hQ1_nn, hεC_nn, hCj0_nn,
      mul_nonneg hQ1_nn hεC_nn]
  have hG1 : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤
        εC * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ +
          ClowerFn 1 * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 + 1 : ℕ) : ℝ) S‖ := by
    intro S
    set Q := ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 + 1 : ℕ) : ℝ) S‖ with hQ_def
    set P := ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ with hP_def
    have hQ_nn : 0 ≤ Q := norm_nonneg _
    have hP_nn : 0 ≤ P := norm_nonneg _
    let W : SmoothCcTensor g₀ 0 2 :=
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 S)
    have ha2 :
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 * 0 + 1 : ℕ) : ℝ) W‖ ^ 2 =
          ‖SmoothCcTensor.toL2
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 0 W)‖ ^ 2 +
          ‖SmoothCcTensor.toL2
            (covGrad (I := I) (M := M) g₀ 0 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 0 W))‖ ^ 2 := by
      exact smoothCcToTensorHs_odd_norm_sq_eq_toL2_iter_add_covGrad
        (E := E) (H := H) (I := I) (M := M) g₀ 0 W
    simp only [oneMinusConnLapSmoothIter_zero] at ha2
    norm_num at ha2
    dsimp only [W] at ha2
    have hA2jet := hCj0 S
    have hdrop := smoothCcToTensorHs_rawConnLap_order_le (I := I) (M := M) g₀ 0 S
    have hdrop_congr : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 2 : ℕ) : ℝ) S‖ = Q :=
      norm_smoothCc_congr (I := I) (M := M) g₀ (by push_cast; ring) S
    have hmono01 : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 1 : ℕ) : ℝ) S‖ ≤ Q :=
      smoothCcToTensorHs_norm_mono (I := I) (M := M) g₀ (by push_cast; norm_num) S
    have hΔ0_le : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ ≤ Q := by
      rw [← hdrop_congr]; exact hdrop
    have hA2_le : ‖iteratedCovGrad (I := I) g₀ 0 2 2 S‖ ≤ (1 + Cj0) * Q := by
      have h1 : ‖iteratedCovGrad (I := I) g₀ 0 2 2 S‖ ≤
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 : ℕ) : ℝ)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ +
            Cj0 * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((0 + 1 : ℕ) : ℝ) S‖ := hA2jet
      nlinarith only [h1, hΔ0_le, hmono01, hCj0_nn, hQ_nn,
        mul_le_mul_of_nonneg_left hmono01 hCj0_nn]
    have ha_bound : ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ≤ εC * (1 + Cj0) * Q := by
      calc ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
             (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖
          ≤ εC * ‖iteratedCovGrad (I := I) g₀ 0 2 2 S‖ := harm S
        _ ≤ εC * ((1 + Cj0) * Q) := mul_le_mul_of_nonneg_left hA2_le hεC_nn
        _ = εC * (1 + Cj0) * Q := by ring
    have hcov3 : covGrad (I := I) (M := M) g₀ 0 (2 + 2) (iteratedCovGrad (I := I) g₀ 0 2 2 S) =
        iteratedCovGrad (I := I) g₀ 0 2 3 S :=
      (iteratedCovGrad_succ (I := I) (M := M) g₀ 0 2 2 S).symm
    have hcov : covGrad (I := I) (M := M) g₀ 0 2
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)) =
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) (2 + 1)
            (covGrad (I := I) (M := M) g₀ (2 + 2) 2 C₂)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂)
            (iteratedCovGrad (I := I) g₀ 0 2 3 S) := by
      rw [DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g₀ (2 + 2) 2 C₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 S), hcov3]
    have hgrad := hCgrad hR₀ C₂ T₀ hball hjets S
    have hgrad_congr : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 : ℕ) : ℝ) S‖ = Q :=
      norm_smoothCc_congr (I := I) (M := M) g₀ (by push_cast; ring) S
    rw [hgrad_congr] at hgrad
    have hprinc := coeffContraction_slotExtend_l2_le_of_pointwise (I := I) (M := M) g₀ (2 + 2) 2 C₂
      hεC_nn hsup (iteratedCovGrad (I := I) g₀ 0 2 3 S)
    have hA3jet := hCj1 S
    have hA3_le : ‖iteratedCovGrad (I := I) g₀ 0 2 3 S‖ ≤ P + Cj1 * Q := hA3jet
    have hb_bound : ‖covGrad (I := I) (M := M) g₀ 0 2
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤
        εC * P + (Cgrad * (1 + R₀) + εC * Cj1) * Q := by
      rw [hcov]
      refine le_trans (norm_add_le _ _) ?_
      have hprinc' : ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂)
            (iteratedCovGrad (I := I) g₀ 0 2 3 S)‖ ≤ εC * P + εC * Cj1 * Q := by
        calc ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2 + 1) (2 + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (2 + 2) 2 C₂)
              (iteratedCovGrad (I := I) g₀ 0 2 3 S)‖
            ≤ εC * ‖iteratedCovGrad (I := I) g₀ 0 2 3 S‖ := hprinc
          _ ≤ εC * (P + Cj1 * Q) := mul_le_mul_of_nonneg_left hA3_le hεC_nn
          _ = εC * P + εC * Cj1 * Q := by ring
      have hdist : Cgrad * (1 + R₀) * Q + (εC * P + εC * Cj1 * Q) =
          εC * P + (Cgrad * (1 + R₀) + εC * Cj1) * Q := by ring
      linarith [hgrad, hprinc', hdist]
    have hClf1_base : εC * (1 + Cj0) + (Cgrad + εC * Cj1) ≤ ClowerFn 1 := by
      have h1 : Mbase ≤ ClowerFn 1 := by
        simp only [hClowerFn_def, Finset.sum_range_one]
        linarith [hCEcomm_nn 0]
      have h2 : εC * (1 + Cj0) + (Cgrad + εC * Cj1) ≤ Mbase := by
        rw [hMbase_def]; linarith [mul_nonneg hεC_nn hCj0_nn]
      linarith [h1, h2]
    have hClf1_ge : εC * (1 + Cj0) + (Cgrad * (1 + R₀) + εC * Cj1) ≤
        ClowerFn 1 * (1 + R₀) := by
      set A := εC * (1 + Cj0) + εC * Cj1 with hAdef
      have hA_nn : 0 ≤ A := by rw [hAdef]; positivity
      have hbase : A + Cgrad ≤ ClowerFn 1 := by
        rw [hAdef]
        linarith [hClf1_base]
      have hA_scale : A ≤ A * (1 + R₀) := by
        calc
          A = A * 1 := by ring
          _ ≤ A * (1 + R₀) := mul_le_mul_of_nonneg_left (by linarith) hA_nn
      calc
        εC * (1 + Cj0) + (Cgrad * (1 + R₀) + εC * Cj1)
            = A + Cgrad * (1 + R₀) := by rw [hAdef]; ring
        _ ≤ A * (1 + R₀) + Cgrad * (1 + R₀) := add_le_add hA_scale (le_refl _)
        _ = (A + Cgrad) * (1 + R₀) := by ring
        _ ≤ ClowerFn 1 * (1 + R₀) :=
          mul_le_mul_of_nonneg_right hbase (by linarith)
    set α := εC * (1 + Cj0) with hα_def
    set β := Cgrad * (1 + R₀) + εC * Cj1 with hβ_def
    have hα_nn : 0 ≤ α := mul_nonneg hεC_nn (by linarith [hCj0_nn])
    have hβ_nn : 0 ≤ β := add_nonneg (mul_nonneg hCgrad_nn (by linarith))
      (mul_nonneg hεC_nn hCj1_nn)
    have ha_sq : ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)‖ ^ 2 ≤ (α * Q) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha_bound 2
    have hb_sq : ‖covGrad (I := I) (M := M) g₀ 0 2
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ^ 2 ≤
        (εC * P + β * Q) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb_bound 2
    have hfinal : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤ εC * P + (α + β) * Q := by
      have hsplit : εC * P + (α + β) * Q = α * Q + (εC * P + β * Q) := by
        ring
      refine le_of_sq_le_sq ?_
        (add_nonneg (mul_nonneg hεC_nn hP_nn) (mul_nonneg (add_nonneg hα_nn hβ_nn) hQ_nn))
      rw [ha2]
      rw [hsplit]
      exact sum_sq_le_add_sq ha_sq hb_sq (mul_nonneg hα_nn hQ_nn)
        (add_nonneg (mul_nonneg hεC_nn hP_nn) (mul_nonneg hβ_nn hQ_nn))
    calc ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖
        ≤ εC * P + (α + β) * Q := hfinal
      _ ≤ εC * P + (ClowerFn 1 * (1 + R₀)) * Q := by
          have hmul := mul_le_mul_of_nonneg_right hClf1_ge hQ_nn
          linarith [hmul]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    match j, IH with
    | 0, _ => exact fun S _ => hG0 S
    | 1, _ => exact fun S _ => hG1 S
    | (i + 2), IH =>
      have ih := IH i (by omega)
      intro S hSfam
      let W : SmoothCcTensor g₀ 0 2 :=
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)
      have hA3 :
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 : ℕ) : ℝ) W‖ =
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ (i : ℝ)
              (oneMinusConnLapSmooth (I := I) g₀ 0 2 W)‖ :=
        by
          exact smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
            (E := E) (H := H) (I := I) (M := M) g₀ i W
      have hLarm : oneMinusConnLapSmooth (I := I) g₀ 0 2 W =
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
              (iteratedCovGrad (I := I) g₀ 0 2 2
                (oneMinusConnLapSmooth (I := I) g₀ 0 2 S)) -
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
                (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
                  (iteratedCovGrad (I := I) g₀ 0 2 2 S)) -
              DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
                (iteratedCovGrad (I := I) g₀ 0 2 2
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S))) := by
        dsimp only [W]
        rw [oneMinusConnLapSmooth, oneMinusConnLapSmooth, coeffContraction_secondCovGrad_sub]
        abel
      change ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 : ℕ) : ℝ) W‖ ≤
        εC * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ +
        ClowerFn (i + 2) * (1 + R₀) *
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 + 1 : ℕ) : ℝ) S‖
      rw [hA3, hLarm, smoothCcToTensorHs_sub]
      refine le_trans (norm_sub_le _ _) ?_
      have hih := ih (oneMinusConnLapSmooth (I := I) g₀ 0 2 S)
        (by obtain ⟨p, hp⟩ := hSfam
            exact ⟨p + 1, by rw [hp, oneMinusConnLapSmoothIter_succ]⟩)
      have hcommΔ := rawTensorConnLapSmooth_oneMinusConnLapSmooth_comm (I := I) (M := M) g₀ S
      have hA3Δ := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap (I := I) (M := M) g₀ i
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)
      have hprinc : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2
              (oneMinusConnLapSmooth (I := I) g₀ 0 2 S))‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ := by
        rw [hcommΔ, ← hA3Δ]
      have hA3S := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap (I := I) (M := M) g₀
        (i + 1) S
      have hlower : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 1 : ℕ) : ℝ)
            (oneMinusConnLapSmooth (I := I) g₀ 0 2 S)‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) S‖ := by
        rw [← hA3S]
      rw [hprinc, hlower] at hih
      have hE := hCEcomm hR₀ i C₂ T₀ hball hjets S hSfam
      have hcast_goal : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 2 + 1 : ℕ) : ℝ) S‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) S‖ :=
        norm_smoothCc_congr (I := I) (M := M) g₀ (by push_cast; ring) _
      rw [hcast_goal]
      have hQ3_nn : 0 ≤ ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) S‖ :=
        norm_nonneg _
      have hCl_rec : ClowerFn i + CEcomm i ≤ ClowerFn (i + 2) := by
        have hsub : ∑ k ∈ Finset.range i, CEcomm k + CEcomm i ≤
            ∑ k ∈ Finset.range (i + 2), CEcomm k := by
          calc ∑ k ∈ Finset.range i, CEcomm k + CEcomm i
              = ∑ k ∈ Finset.range (i + 1), CEcomm k := (Finset.sum_range_succ CEcomm i).symm
            _ ≤ ∑ k ∈ Finset.range (i + 2), CEcomm k :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) (fun k _ _ => hCEcomm_nn k)
        simp only [hClowerFn_def]
        linarith [hsub]
      refine le_trans (add_le_add hih hE) ?_
      have hfactor_nn : 0 ≤ (1 + R₀) *
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) S‖ :=
        mul_nonneg (by linarith) hQ3_nn
      have hmul := mul_le_mul_of_nonneg_right hCl_rec hfactor_nn
      have hdist : ClowerFn i * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) S‖ +
          CEcomm i * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) S‖ =
          (ClowerFn i + CEcomm i) * (1 + R₀) *
            ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((i + 3 : ℕ) : ℝ) S‖ := by ring
      linarith [hmul, hdist]

theorem exists_coeffContraction_secondCovGrad_smallFibreCoeff_Hs_family_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (εC : ℝ) (hεC_nn : 0 ≤ εC) (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) :
    ∃ Clower : ℕ → ℝ, (∀ j, 0 ≤ Clower j) ∧
      ∀ (C₂ : SmoothCcTensor g₀ (2 + 2) 2) (T₀ : SmoothCcTensor g₀ 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x (C₂.toSection x) ≤ εC ^ 2) →
        (∀ i, ‖iteratedCovGrad (I := I) g₀ (2 + 2) 2 i C₂‖ ^ 2 ≤
          Kc i * (1 + ∑ j' ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 2 j' T₀‖ ^ 2)) →
        ∀ (j : ℕ) (S : SmoothCcTensor g₀ 0 2),
        (∃ p : ℕ, S = oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p T₀) →
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2 C₂
              (iteratedCovGrad (I := I) g₀ 0 2 2 S))‖ ≤
          εC * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S)‖ +
            Clower j * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 1 : ℕ) : ℝ) S‖ := by
  obtain ⟨Clower, hClower_nn, hClower⟩ :=
    exists_coeffContraction_secondCovGrad_smallFibreCoeff_Hs_family_affine_le
      (I := I) (M := M) g₀ a ha εC hεC_nn Kc hKc_nn
  refine ⟨fun j => Clower j * (1 + R₀),
    fun j => mul_nonneg (hClower_nn j) (by linarith), ?_⟩
  intro C₂ T₀ hball hsup hjets j S hSfam
  exact hClower hR₀ C₂ T₀ hball hsup hjets j S hSfam

end Sobolev
end Analysis
end DifferentialGeometry

end

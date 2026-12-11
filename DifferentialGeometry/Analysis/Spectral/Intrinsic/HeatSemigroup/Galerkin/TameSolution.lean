module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.TameForcing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.DeTurckEnergy
public import DifferentialGeometry.Analysis.ODE.Existence.ForwardVariationalFromZero
public import DifferentialGeometry.Analysis.ODE.Existence.GlobalLipschitzAffine

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem finiteEigenCombo_norm_le_sqrt_mul_norm {ι : Type*} (wLow wTop : ι → ℝ)
    (hw : ∀ i, 1 ≤ wLow i) (s : Finset ι) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (h : ∀ i ∈ s, wTop i ≤ kappa * wLow i) (c : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, wTop i * (c i) ^ 2) ≤
        Real.sqrt kappa * Real.sqrt (∑ i ∈ s, wLow i * (c i) ^ 2) ∧
      Real.sqrt (∑ i ∈ s, (c i) ^ 2) ≤
        Real.sqrt (∑ i ∈ s, wLow i * (c i) ^ 2) := by
  constructor
  · rw [← Real.sqrt_mul hkappa]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg (c i)))
  · refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hwi : 0 ≤ wLow i := le_trans zero_le_one (hw i)
    calc (c i) ^ 2 = 1 * (c i) ^ 2 := by ring
      _ ≤ wLow i * (c i) ^ 2 := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (c i))

end Spectral
end Analysis
end DifferentialGeometry

end

end

noncomputable section

open DifferentialGeometry.Analysis.Spectral
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

abbrev galerkinLowView (g₀ : SmoothRiemannianMetric I M) (a : ℕ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 1) :=
  Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinEmbedCombo (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    galerkinCoordEmbed (I := I) (M := M) g₀ a S w =
      finiteEigenComboHs (I := I) (M := M) g₀ S
        (fun i => if h : i ∈ S then w ⟨i, h⟩ else 0) ((a : ℝ) + 2) := by
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [galerkinCoordEmbed_coeff, finiteEigenComboHs_coeff]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, dite_eq_right hi]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinViewComboC (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    galerkinLowView (I := I) (M := M) g₀ a
        (finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2)) =
      finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 1) := by
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, finiteEigenComboHs_coeff,
    finiteEigenComboHs_coeff]

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinViewCombo (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    galerkinLowView (I := I) (M := M) g₀ a
        (galerkinCoordEmbed (I := I) (M := M) g₀ a S w) =
      finiteEigenComboHs (I := I) (M := M) g₀ S
        (fun i => if h : i ∈ S then w ⟨i, h⟩ else 0) ((a : ℝ) + 1) := by
  rw [galerkinEmbedCombo (I := I) (M := M) g₀ a S w,
    galerkinViewComboC (I := I) (M := M) g₀ a S]

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinCoordNormLe (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    ‖w‖ ≤ ‖galerkinLowView (I := I) (M := M) g₀ a
      (galerkinCoordEmbed (I := I) (M := M) g₀ a S w)‖ := by
  classical
  set c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ :=
    fun i => if h : i ∈ S then w ⟨i, h⟩ else 0 with hc
  let wLow : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ :=
    fun i => (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((a : ℝ) + 1)
  have hwLow : ∀ i, 1 ≤ wLow i := fun i =>
    Real.one_le_rpow (Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) i) (by positivity)
  have hmain := (finiteEigenCombo_norm_le_sqrt_mul_norm wLow wLow hwLow S
    (by norm_num : (0 : ℝ) ≤ 1) (fun i _ => by simp [wLow]) c).2
  have hview := galerkinViewCombo (I := I) (M := M) g₀ a S w
  have hsq : ‖galerkinLowView (I := I) (M := M) g₀ a
      (galerkinCoordEmbed (I := I) (M := M) g₀ a S w)‖ ^ 2 =
      ∑ i ∈ S, wLow i * (c i) ^ 2 := by
    rw [hview]
    exact finiteEigenCombo_spectral_normSq (I := I) (M := M) g₀ S c _
  have hwsq : ‖w‖ ^ 2 = ∑ i ∈ S, (c i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    rw [← Finset.sum_coe_sort S (fun i => (c i) ^ 2)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : (j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) ∈ S := j.2
    simp only [hc, dite_eq_left hj, Subtype.coe_eta, Real.norm_eq_abs, sq_abs]
  rw [← hwsq, ← hsq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hmain
  exact hmain

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTopNormLe (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2)) {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    ‖finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2)‖ ≤
      Real.sqrt κ *
        ‖finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 1)‖ := by
  let wLow : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ :=
    fun i => (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((a : ℝ) + 1)
  let wTop : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ :=
    fun i => (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((a : ℝ) + 2)
  have hwLow : ∀ i, 1 ≤ wLow i := fun i =>
    Real.one_le_rpow (Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) i) (by positivity)
  have htop : ∀ i ∈ S, wTop i ≤ κ * wLow i := by
    intro i hi
    have hbase : (0 : ℝ) < 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i :=
      lt_of_lt_of_le one_pos (Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) i)
    have hsplit : wTop i = (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * wLow i := by
      change (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((a : ℝ) + 2) =
        (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) *
          (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((a : ℝ) + 1)
      rw [show (a : ℝ) + 2 = ((a : ℝ) + 1) + 1 by ring,
        Real.rpow_add_one (ne_of_gt hbase)]
      ring
    calc wTop i = (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * wLow i := hsplit
      _ ≤ κ * wLow i := mul_le_mul_of_nonneg_right (hκ i hi)
          (Real.rpow_nonneg hbase.le _)
  have hmain := (finiteEigenCombo_norm_le_sqrt_mul_norm wLow wTop hwLow S hκ0 htop c).1
  have htopSq := finiteEigenCombo_spectral_normSq (I := I) (M := M) g₀ S c
    ((a : ℝ) + 2)
  have hlowSq := finiteEigenCombo_spectral_normSq (I := I) (M := M) g₀ S c
    ((a : ℝ) + 1)
  change Real.sqrt (∑ i ∈ S, (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^
      ((a : ℝ) + 2) * (c i) ^ 2) ≤ Real.sqrt κ *
        Real.sqrt (∑ i ∈ S, (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^
          ((a : ℝ) + 1) * (c i) ^ 2) at hmain
  rw [← htopSq, ← hlowSq] at hmain
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hmain

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinEmbTopLe (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2)) {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    ‖galerkinCoordEmbed (I := I) (M := M) g₀ a S w‖ ≤
      Real.sqrt κ * ‖galerkinLowView (I := I) (M := M) g₀ a
        (galerkinCoordEmbed (I := I) (M := M) g₀ a S w)‖ := by
  classical
  rw [galerkinEmbedCombo (I := I) (M := M) g₀ a S w,
    galerkinViewComboC (I := I) (M := M) g₀ a S]
  exact galerkinTopNormLe (I := I) (M := M) g₀ a S hκ0 hκ _

def galerkinTameRetr (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (R : ℝ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) : EuclideanSpace ℝ {i // i ∈ S} :=
  (min 1 (R / ‖galerkinLowView (I := I) (M := M) g₀ a
    (galerkinCoordEmbed (I := I) (M := M) g₀ a S w)‖)) • w

def galerkinTameStateC (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (R : ℝ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) :=
  (min 1 (R / ‖galerkinLowView (I := I) (M := M) g₀ a
      (finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2))‖)) •
    finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2)

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameState_eq (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (R : ℝ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    galerkinCoordEmbed (I := I) (M := M) g₀ a S
        (galerkinTameRetr (I := I) (M := M) g₀ a R S w) =
      galerkinTameStateC (I := I) (M := M) g₀ a R S
        (fun i => if h : i ∈ S then w ⟨i, h⟩ else 0) := by
  rw [galerkinTameRetr, map_smul, galerkinTameStateC,
    galerkinEmbedCombo (I := I) (M := M) g₀ a S w]

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameStateC_emb (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (R : ℝ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    galerkinCoordEmbed (I := I) (M := M) g₀ a S
        (galerkinTameRetr (I := I) (M := M) g₀ a R S
          ((EuclideanSpace.equiv {i // i ∈ S} ℝ).symm (fun j => c j.1))) =
      galerkinTameStateC (I := I) (M := M) g₀ a R S c := by
  classical
  have key : ∀ c' : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ,
      (∀ i ∈ S, c' i = c i) →
      galerkinTameStateC (I := I) (M := M) g₀ a R S c' =
        galerkinTameStateC (I := I) (M := M) g₀ a R S c := by
    intro c' hc'
    have hcombo : finiteEigenComboHs (I := I) (M := M) g₀ S c' ((a : ℝ) + 2) =
        finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2) := by
      apply Tensor.SobolevScale.TensorHs.ext
      funext i
      rw [finiteEigenComboHs_coeff, finiteEigenComboHs_coeff]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left hi, hc' i hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
    simp only [galerkinTameStateC, hcombo]
  rw [galerkinTameState_eq]
  exact key _ (fun i hi => dite_eq_left hi)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameRetr_view (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (R : ℝ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    galerkinLowView (I := I) (M := M) g₀ a
        (galerkinCoordEmbed (I := I) (M := M) g₀ a S
          (galerkinTameRetr (I := I) (M := M) g₀ a R S w)) =
      ballRetraction R (galerkinLowView (I := I) (M := M) g₀ a
        (galerkinCoordEmbed (I := I) (M := M) g₀ a S w)) := by
  rw [galerkinTameRetr, map_smul, map_smul, ballRetraction]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameRetr_mem (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    galerkinCoordEmbed (I := I) (M := M) g₀ a S
        (galerkinTameRetr (I := I) (M := M) g₀ a R S w) ∈
      lowerState (I := I) (M := M) g₀ a R := by
  change ‖galerkinLowView (I := I) (M := M) g₀ a
    (galerkinCoordEmbed (I := I) (M := M) g₀ a S
      (galerkinTameRetr (I := I) (M := M) g₀ a R S w))‖ ≤ R
  rw [galerkinTameRetr_view]
  exact ballRetraction_mem_closedBall hR _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameStateC_mem (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    galerkinTameStateC (I := I) (M := M) g₀ a R S c ∈
      lowerState (I := I) (M := M) g₀ a R := by
  change ‖galerkinLowView (I := I) (M := M) g₀ a
    (galerkinTameStateC (I := I) (M := M) g₀ a R S c)‖ ≤ R
  rw [galerkinTameStateC, map_smul]
  exact ballRetraction_mem_closedBall (X :=
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 1)) hR _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameRetr_eq (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {w : EuclideanSpace ℝ {i // i ∈ S}}
    (hw : ‖galerkinLowView (I := I) (M := M) g₀ a
      (galerkinCoordEmbed (I := I) (M := M) g₀ a S w)‖ ≤ R) :
    galerkinTameRetr (I := I) (M := M) g₀ a R S w = w := by
  rcases eq_or_lt_of_le (norm_nonneg (galerkinLowView (I := I) (M := M) g₀ a
    (galerkinCoordEmbed (I := I) (M := M) g₀ a S w))) with h0 | h0
  · have hw0 : ‖w‖ ≤ 0 :=
      le_trans (galerkinCoordNormLe (I := I) (M := M) g₀ a S w) (le_of_eq h0.symm)
    have hzero : w = 0 := norm_le_zero_iff.mp hw0
    rw [galerkinTameRetr, hzero, smul_zero]
  · have hone : (1 : ℝ) ≤ R / ‖galerkinLowView (I := I) (M := M) g₀ a
        (galerkinCoordEmbed (I := I) (M := M) g₀ a S w)‖ :=
      (one_le_div h0).2 hw
    rw [galerkinTameRetr, min_eq_left hone, one_smul]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameRetr_top (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    ‖galerkinCoordEmbed (I := I) (M := M) g₀ a S
        (galerkinTameRetr (I := I) (M := M) g₀ a R S w)‖ ≤ Real.sqrt κ * R := by
  refine (galerkinEmbTopLe (I := I) (M := M) g₀ a S hκ0 hκ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg κ)
  rw [galerkinTameRetr_view]
  exact ballRetraction_mem_closedBall hR _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameState_lip (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    (w w' : EuclideanSpace ℝ {i // i ∈ S}) :
    ‖galerkinCoordEmbed (I := I) (M := M) g₀ a S
          (galerkinTameRetr (I := I) (M := M) g₀ a R S w) -
        galerkinCoordEmbed (I := I) (M := M) g₀ a S
          (galerkinTameRetr (I := I) (M := M) g₀ a R S w')‖ ≤
      Real.sqrt κ * ‖(galerkinLowView (I := I) (M := M) g₀ a).comp
        (galerkinCoordEmbed (I := I) (M := M) g₀ a S)‖ * ‖w - w'‖ := by
  set Emb := galerkinCoordEmbed (I := I) (M := M) g₀ a S with hEmb
  set L := (galerkinLowView (I := I) (M := M) g₀ a).comp Emb with hL
  set v : EuclideanSpace ℝ {i // i ∈ S} :=
    galerkinTameRetr (I := I) (M := M) g₀ a R S w -
      galerkinTameRetr (I := I) (M := M) g₀ a R S w' with hv
  have hdiff : Emb (galerkinTameRetr (I := I) (M := M) g₀ a R S w) -
      Emb (galerkinTameRetr (I := I) (M := M) g₀ a R S w') = Emb v := by
    rw [hv, map_sub]
  rw [hdiff]
  refine (galerkinEmbTopLe (I := I) (M := M) g₀ a S hκ0 hκ v).trans ?_
  have hLapp : ∀ x : EuclideanSpace ℝ {i // i ∈ S},
      L x = galerkinLowView (I := I) (M := M) g₀ a (Emb x) := fun _ => rfl
  have hview : galerkinLowView (I := I) (M := M) g₀ a (Emb v) =
      ballRetraction R (L w) - ballRetraction R (L w') := by
    rw [hLapp, hLapp, hv, map_sub, map_sub, galerkinTameRetr_view, galerkinTameRetr_view]
  rw [hview]
  have hlip := (lipschitzWith_one_ballRetraction
    (X := Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 1)) hR).dist_le_mul
      (L w) (L w')
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
  have hbound : ‖ballRetraction R (L w) - ballRetraction R (L w')‖ ≤
      ‖L‖ * ‖w - w'‖ := by
    refine hlip.trans ?_
    rw [← map_sub]
    exact L.le_opNorm _
  calc Real.sqrt κ * ‖ballRetraction R (L w) - ballRetraction R (L w')‖
      ≤ Real.sqrt κ * (‖L‖ * ‖w - w'‖) :=
        mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg κ)
    _ = Real.sqrt κ * ‖L‖ * ‖w - w'‖ := by ring

def galerkinTameField (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2)) :
    EuclideanSpace ℝ {i // i ∈ S} → EuclideanSpace ℝ {i // i ∈ S} :=
  fun w => galerkinCoordDiag (I := I) (M := M) g₀ S w +
    galerkinCoordRestrict (I := I) (M := M) g₀ a S
      (Nfun ⟨galerkinCoordEmbed (I := I) (M := M) g₀ a S
          (galerkinTameRetr (I := I) (M := M) g₀ a R S w),
        galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S w⟩)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
@[simp] theorem galerkinTameField_apply (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (w : EuclideanSpace ℝ {i // i ∈ S}) (j : {i // i ∈ S}) :
    (galerkinTameField (I := I) (M := M) g₀ a hR Nfun S w) j =
      -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) j.1) * w j +
        (Nfun ⟨galerkinCoordEmbed (I := I) (M := M) g₀ a S
            (galerkinTameRetr (I := I) (M := M) g₀ a R S w),
          galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S w⟩).coeff j.1 := by
  change (galerkinCoordDiag (I := I) (M := M) g₀ S w) j +
    (galerkinCoordRestrict (I := I) (M := M) g₀ a S _) j = _
  rw [galerkinCoordDiag_apply, galerkinCoordRestrict_apply]

def galerkinTameBall (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (R κ : ℝ) :
    Set (lowerState (I := I) (M := M) g₀ a R) :=
  {x : lowerState (I := I) (M := M) g₀ a R |
    dist (x : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) ≤ Real.sqrt κ * R}

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameRetr_ball (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    (w : EuclideanSpace ℝ {i // i ∈ S}) :
    (⟨galerkinCoordEmbed (I := I) (M := M) g₀ a S
        (galerkinTameRetr (I := I) (M := M) g₀ a R S w),
      galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S w⟩ :
        lowerState (I := I) (M := M) g₀ a R) ∈
      galerkinTameBall (I := I) (M := M) g₀ a R κ := by
  change dist (galerkinCoordEmbed (I := I) (M := M) g₀ a S
      (galerkinTameRetr (I := I) (M := M) g₀ a R S w))
    (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) ≤ Real.sqrt κ * R
  rw [dist_zero_right]
  exact galerkinTameRetr_top (I := I) (M := M) g₀ a hR S hκ0 hκ w

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem galerkinTameNonlinearity_lipschitzWith (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    {K : ℝ≥0}
    (hK : LipschitzOnWith K Nfun (galerkinTameBall (I := I) (M := M) g₀ a R κ)) :
    LipschitzWith (K * Real.toNNReal (Real.sqrt κ *
      ‖(galerkinLowView (I := I) (M := M) g₀ a).comp
        (galerkinCoordEmbed (I := I) (M := M) g₀ a S)‖))
      (fun w => Nfun ⟨galerkinCoordEmbed (I := I) (M := M) g₀ a S
        (galerkinTameRetr (I := I) (M := M) g₀ a R S w),
          galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S w⟩) := by
  let Emb := galerkinCoordEmbed (I := I) (M := M) g₀ a S
  let L := (galerkinLowView (I := I) (M := M) g₀ a).comp Emb
  let E : EuclideanSpace ℝ {i // i ∈ S} → lowerState (I := I) (M := M) g₀ a R :=
    fun w => ⟨Emb (galerkinTameRetr (I := I) (M := M) g₀ a R S w),
      galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S w⟩
  have hE : LipschitzWith (Real.toNNReal (Real.sqrt κ * ‖L‖)) E := by
    refine LipschitzWith.of_dist_le_mul (fun w w' => ?_)
    have h := galerkinTameState_lip (I := I) (M := M) g₀ a hR S hκ0 hκ w w'
    have hc : (Real.toNNReal (Real.sqrt κ * ‖L‖) : ℝ) = Real.sqrt κ * ‖L‖ :=
      Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg L))
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hc]
    simpa [E, Emb, L] using h
  have hmaps : Set.MapsTo E Set.univ (galerkinTameBall (I := I) (M := M) g₀ a R κ) :=
    fun w _ => galerkinTameRetr_ball (I := I) (M := M) g₀ a hR S hκ0 hκ w
  have hcomp : LipschitzOnWith (K * Real.toNNReal (Real.sqrt κ * ‖L‖))
      (Nfun ∘ E) Set.univ :=
    hK.comp hE.lipschitzOnWith hmaps
  simpa [E, Emb, L, Function.comp_def] using (lipschitzOnWith_univ.mp hcomp)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameField_lip (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    {K : ℝ≥0}
    (hK : LipschitzOnWith K Nfun (galerkinTameBall (I := I) (M := M) g₀ a R κ)) :
    ∃ K' : ℝ≥0,
      LipschitzWith K' (galerkinTameField (I := I) (M := M) g₀ a hR Nfun S) := by
  let Emb := galerkinCoordEmbed (I := I) (M := M) g₀ a S
  let Rst := galerkinCoordRestrict (I := I) (M := M) g₀ a S
  let Dg := galerkinCoordDiag (I := I) (M := M) g₀ S
  let Nbar : EuclideanSpace ℝ {i // i ∈ S} →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ) :=
    fun w => Nfun ⟨Emb (galerkinTameRetr (I := I) (M := M) g₀ a R S w),
      galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S w⟩
  have hNbar := galerkinTameNonlinearity_lipschitzWith (I := I) (M := M) g₀ a hR Nfun S
    hκ0 hκ hK
  obtain ⟨K', hLip, _⟩ := DifferentialGeometry.Analysis.lipschitzWith_add_comp
    (D := Dg) (Rmap := Rst) (E := ContinuousLinearMap.id ℝ _) (N := Nbar)
    (K := K * Real.toNNReal (Real.sqrt κ * ‖(galerkinLowView (I := I) (M := M) g₀ a).comp
      (galerkinCoordEmbed (I := I) (M := M) g₀ a S)‖)) hNbar
  exact ⟨K', hLip⟩

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameField_aff (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    {K : ℝ≥0}
    (hK : LipschitzOnWith K Nfun (galerkinTameBall (I := I) (M := M) g₀ a R κ)) :
    ∃ (Cst : ℝ) (K' : ℝ≥0), 0 ≤ Cst ∧
      ∀ w : EuclideanSpace ℝ {i // i ∈ S},
        ‖galerkinTameField (I := I) (M := M) g₀ a hR Nfun S w‖ ≤
          Cst + (K' : ℝ) * ‖w‖ := by
  let Emb := galerkinCoordEmbed (I := I) (M := M) g₀ a S
  let Rst := galerkinCoordRestrict (I := I) (M := M) g₀ a S
  let Dg := galerkinCoordDiag (I := I) (M := M) g₀ S
  let Nbar : EuclideanSpace ℝ {i // i ∈ S} →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ) :=
    fun w => Nfun ⟨Emb (galerkinTameRetr (I := I) (M := M) g₀ a R S w),
      galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S w⟩
  have hNbar := galerkinTameNonlinearity_lipschitzWith (I := I) (M := M) g₀ a hR Nfun S
    hκ0 hκ hK
  obtain ⟨_, _, hBd⟩ := DifferentialGeometry.Analysis.lipschitzWith_add_comp
    (D := Dg) (Rmap := Rst) (E := ContinuousLinearMap.id ℝ _) (N := Nbar)
    (K := K * Real.toNNReal (Real.sqrt κ * ‖(galerkinLowView (I := I) (M := M) g₀ a).comp
      (galerkinCoordEmbed (I := I) (M := M) g₀ a S)‖)) hNbar
  refine ⟨‖Rst‖ * ‖Nbar 0‖, ‖Dg‖₊ + ‖Rst‖₊ *
    (K * Real.toNNReal (Real.sqrt κ * ‖(galerkinLowView (I := I) (M := M) g₀ a).comp
      (galerkinCoordEmbed (I := I) (M := M) g₀ a S)‖)) *
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ {i // i ∈ S}))‖₊, by positivity, ?_⟩
  intro w
  simpa [galerkinTameField, Nbar, Emb, Rst, Dg] using hBd w

open scoped Classical in
def galerkinTameForce (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) : ℝ :=
  if i ∈ S then
    (Nfun ⟨galerkinTameStateC (I := I) (M := M) g₀ a R S c,
      galerkinTameStateC_mem (I := I) (M := M) g₀ a hR S c⟩).coeff i
  else 0

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameStateC_eq (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
    (hc : ‖galerkinLowView (I := I) (M := M) g₀ a
      (finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2))‖ ≤ R) :
    galerkinTameStateC (I := I) (M := M) g₀ a R S c =
      finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2) := by
  rcases eq_or_lt_of_le (norm_nonneg (galerkinLowView (I := I) (M := M) g₀ a
    (finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2)))) with h0 | h0
  · have hview : galerkinLowView (I := I) (M := M) g₀ a
        (finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2)) = 0 :=
      norm_eq_zero.mp h0.symm
    have hzero : finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2) = 0 := by
      refine Tensor.SobolevScale.Embedding.tensorHsInclusion_injective (I := I) (M := M) (g := g₀) (r := 0)
        (s := 2) (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ?_
      rw [map_zero]
      exact hview
    rw [galerkinTameStateC, hzero, smul_zero]
  · have hone : (1 : ℝ) ≤ R / ‖galerkinLowView (I := I) (M := M) g₀ a
        (finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2))‖ :=
      (one_le_div h0).2 hc
    rw [galerkinTameStateC, min_eq_left hone, one_smul]

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameForce_eq (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    {c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
    (hc : ‖galerkinLowView (I := I) (M := M) g₀ a
      (finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2))‖ ≤ R)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S c i =
      if i ∈ S then
        (Nfun ⟨finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2), hc⟩).coeff i
      else 0 := by
  have hsub : (⟨galerkinTameStateC (I := I) (M := M) g₀ a R S c,
      galerkinTameStateC_mem (I := I) (M := M) g₀ a hR S c⟩ :
        lowerState (I := I) (M := M) g₀ a R) =
      ⟨finiteEigenComboHs (I := I) (M := M) g₀ S c ((a : ℝ) + 2), hc⟩ :=
    Subtype.ext (galerkinTameStateC_eq (I := I) (M := M) g₀ a S hc)
  rw [galerkinTameForce, hsub]

open scoped Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem galerkinTameForce_apply (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S c i =
      if i ∈ S then
        (Nfun ⟨galerkinTameStateC (I := I) (M := M) g₀ a R S c,
          galerkinTameStateC_mem (I := I) (M := M) g₀ a hR S c⟩).coeff i
      else 0 := rfl

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameForce_contOn (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2)) {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    {K : ℝ≥0}
    (hK : LipschitzOnWith K Nfun (galerkinTameBall (I := I) (M := M) g₀ a R κ))
    {T : ℝ} (c : ℝ → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ)
    (hc : ∀ i ∈ S, ContinuousOn (fun t => c t i) (Set.Icc (0 : ℝ) T))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    ContinuousOn (fun t => galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (c t) i)
      (Set.Icc (0 : ℝ) T) := by
  classical
  by_cases hi : i ∈ S
  · obtain ⟨K', hK'⟩ :=
      galerkinTameField_lip (I := I) (M := M) g₀ a hR Nfun S hκ0 hκ hK
    have hwcont : ContinuousOn (fun t : ℝ =>
        (EuclideanSpace.equiv {i // i ∈ S} ℝ).symm (fun j => c t j.1))
        (Set.Icc (0 : ℝ) T) := by
      refine (EuclideanSpace.equiv {i // i ∈ S} ℝ).symm.continuous.comp_continuousOn ?_
      exact continuousOn_pi.2 (fun j => hc j.1 j.2)
    have hproj : Continuous (fun y : EuclideanSpace ℝ {i // i ∈ S} =>
        y (⟨i, hi⟩ : {i // i ∈ S})) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨i, hi⟩ : {i // i ∈ S})).continuous
    have hfield : ContinuousOn (fun t : ℝ =>
        (galerkinTameField (I := I) (M := M) g₀ a hR Nfun S
            ((EuclideanSpace.equiv {i // i ∈ S} ℝ).symm (fun j => c t j.1)))
          (⟨i, hi⟩ : {i // i ∈ S})) (Set.Icc (0 : ℝ) T) :=
      (hproj.comp hK'.continuous).comp_continuousOn hwcont
    have hlin : ContinuousOn
        (fun t => Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i * c t i)
        (Set.Icc (0 : ℝ) T) := continuousOn_const.mul (hc i hi)
    refine (hfield.add hlin).congr (fun t _ => ?_)
    simp only [Pi.add_apply]
    have hsub : (⟨galerkinCoordEmbed (I := I) (M := M) g₀ a S
          (galerkinTameRetr (I := I) (M := M) g₀ a R S
            ((EuclideanSpace.equiv {i // i ∈ S} ℝ).symm (fun j => c t j.1))),
        galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S
          ((EuclideanSpace.equiv {i // i ∈ S} ℝ).symm (fun j => c t j.1))⟩ :
            lowerState (I := I) (M := M) g₀ a R) =
        ⟨galerkinTameStateC (I := I) (M := M) g₀ a R S (c t),
          galerkinTameStateC_mem (I := I) (M := M) g₀ a hR S (c t)⟩ :=
      Subtype.ext (galerkinTameStateC_emb (I := I) (M := M) g₀ a R S (c t))
    have hval : (galerkinTameField (I := I) (M := M) g₀ a hR Nfun S
          ((EuclideanSpace.equiv {i // i ∈ S} ℝ).symm (fun j => c t j.1)))
          (⟨i, hi⟩ : {i // i ∈ S}) =
        -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * c t i +
          (Nfun ⟨galerkinTameStateC (I := I) (M := M) g₀ a R S (c t),
            galerkinTameStateC_mem (I := I) (M := M) g₀ a hR S (c t)⟩).coeff i := by
      rw [galerkinTameField_apply, hsub]
      rfl
    rw [galerkinTameForce_apply, ite_eq_left hi, hval]
    ring
  · refine (continuousOn_const (c := (0 : ℝ))).congr (fun t _ => ?_)
    rw [galerkinTameForce_apply, ite_eq_right hi]

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTameSolutionOne (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    {A B C Rt : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hRt : 0 ≤ Rt)
    (htame : ∀ u v : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun v‖ ≤
        A * Rt * ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) -
            (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
          B * ‖galerkinLowView (I := I) (M := M) g₀ a
            ((u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) -
              (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)))‖ +
          C * (‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
              ‖(v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖) *
            ‖galerkinLowView (I := I) (M := M) g₀ a
              ((u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) -
                (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)))‖)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2)) {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    {T : ℝ} (hT : 0 < T) :
    ∃ V : ℝ → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ,
      (∀ i ∈ S, ContinuousOn (fun t => V t i) (Set.Icc (0 : ℝ) T)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ i ∈ S,
        HasDerivWithinAt (fun r => V r i)
          (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V t i +
            galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (V t) i)
          (Set.Ici t) t) ∧
      (∀ i, V 0 i = 0) ∧
      (∀ t, ∀ i, i ∉ S → V t i = 0) := by
  classical
  let field : EuclideanSpace ℝ {i // i ∈ S} → EuclideanSpace ℝ {i // i ∈ S} :=
    galerkinTameField (I := I) (M := M) g₀ a hR Nfun S
  obtain ⟨K, hK⟩ :=
    tame_lip_balls (X := Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))
      (D := lowerState (I := I) (M := M) g₀ a R) Nfun
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) id isometry_id rfl
      (galerkinLowView (I := I) (M := M) g₀ a) A B C Rt hA hB hC hRt htame
      (Real.sqrt κ * R)
  have hKball : LipschitzOnWith K Nfun
      (galerkinTameBall (I := I) (M := M) g₀ a R κ) := hK
  obtain ⟨Klip, hKlip⟩ :=
    galerkinTameField_lip (I := I) (M := M) g₀ a hR Nfun S hκ0 hκ hKball
  obtain ⟨Cst, Kaff, hCst, hAff⟩ :=
    galerkinTameField_aff (I := I) (M := M) g₀ a hR Nfun S hκ0 hκ hKball
  set Kmax : ℝ≥0 := max Klip Kaff with hKmax
  have hlip_t : ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipschitzWith Kmax (field) :=
    fun _ _ => hKlip.weaken (le_max_left _ _)
  have hcont_t : ∀ x : EuclideanSpace ℝ {i // i ∈ S},
      ContinuousOn (fun _ : ℝ => field x)
        (Set.Icc (0 : ℝ) T) := fun _ => continuousOn_const
  have haff_t : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ {i // i ∈ S},
      ‖field x‖ ≤
        Cst + (Kmax : ℝ) * ‖x‖ := by
    intro _ _ x
    exact (hAff x).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (show (Kaff : ℝ) ≤ (Kmax : ℝ) from
          NNReal.coe_le_coe.mpr (le_max_right Klip Kaff)) (norm_nonneg x)))
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound
      (E := EuclideanSpace ℝ {i // i ∈ S})
      (f := fun _ => field) hT hCst
      hlip_t hcont_t haff_t (0 : EuclideanSpace ℝ {i // i ∈ S})
  refine ⟨fun t i => if h : i ∈ S then (γ t) ⟨i, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hcoord : ContinuousOn (fun t => (γ t).ofLp ⟨i, hi⟩)
        (Set.Icc (0 : ℝ) T) := by
      have hproj : Continuous (fun y : EuclideanSpace ℝ {i // i ∈ S} =>
          y.ofLp (⟨i, hi⟩ : {i // i ∈ S})) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨i, hi⟩ : {i // i ∈ S})).continuous
      exact hproj.comp_continuousOn hγcont
    refine hcoord.congr (fun t _ => ?_)
    simp only [dite_eq_left hi]
  · intro t ht i hi
    have hderiv_proj := ((EuclideanSpace.proj (𝕜 := ℝ) ⟨i, hi⟩).hasFDerivAt
      (x := γ t)).comp_hasDerivWithinAt t (hγderiv t ht)
    have hderiv_proj' :
        HasDerivWithinAt (fun s => (γ s).ofLp ⟨i, hi⟩)
          ((EuclideanSpace.proj (𝕜 := ℝ) ⟨i, hi⟩)
            (field (γ t)))
          (Set.Ici (0 : ℝ)) t := hderiv_proj
    have hstate : galerkinCoordEmbed (I := I) (M := M) g₀ a S
        (galerkinTameRetr (I := I) (M := M) g₀ a R S (γ t)) =
        galerkinTameStateC (I := I) (M := M) g₀ a R S
          (fun i => if h : i ∈ S then (γ t) ⟨i, h⟩ else 0) :=
      galerkinTameState_eq (I := I) (M := M) g₀ a R S (γ t)
    have hRHS : (EuclideanSpace.proj (𝕜 := ℝ) ⟨i, hi⟩)
        (field (γ t)) =
        -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * (γ t) ⟨i, hi⟩ +
          galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S
            (fun i => if h : i ∈ S then (γ t) ⟨i, h⟩ else 0) i := by
      rw [EuclideanSpace.coe_proj]
      change (field (γ t)) ⟨i, hi⟩ = _
      have hsub : (⟨galerkinCoordEmbed (I := I) (M := M) g₀ a S
            (galerkinTameRetr (I := I) (M := M) g₀ a R S (γ t)),
          galerkinTameRetr_mem (I := I) (M := M) g₀ a hR S (γ t)⟩ :
            lowerState (I := I) (M := M) g₀ a R) =
          ⟨galerkinTameStateC (I := I) (M := M) g₀ a R S
              (fun i => if h : i ∈ S then (γ t) ⟨i, h⟩ else 0),
            galerkinTameStateC_mem (I := I) (M := M) g₀ a hR S
              (fun i => if h : i ∈ S then (γ t) ⟨i, h⟩ else 0)⟩ :=
        Subtype.ext hstate
      rw [galerkinTameField_apply, galerkinTameForce_apply, ite_eq_left hi, hsub]
    have hIci :=
      DifferentialGeometry.Analysis.ODE.hasDerivWithinAt_Ici_of_Ici_zero
        hderiv_proj' ht.1
    rw [hRHS] at hIci
    simp only [dite_eq_left hi]
    exact hIci
  · intro i
    by_cases hi : i ∈ S
    · simp only [dite_eq_left hi, hγ0]
      rfl
    · simp only [dite_eq_right hi]
  · intro t i hi
    simp only [dite_eq_right hi]

open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinTamePerMode (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2)) {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ i ∈ S, 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i ≤ κ)
    {K : ℝ≥0}
    (hK : LipschitzOnWith K Nfun (galerkinTameBall (I := I) (M := M) g₀ a R κ))
    {T : ℝ} (hT : 0 < T) (c : ℝ → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ)
    (hcont : ∀ i ∈ S, ContinuousOn (fun t => c t i) (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ i ∈ S,
      HasDerivWithinAt (fun r => c r i)
        (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * c t i +
          galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (c t) i)
        (Set.Ici t) t)
    (hzero : ∀ i ∈ S, c 0 i = 0)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) (hi : i ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    c t i =
      perModeConvolution (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
        (Set.IccExtend hT.le (fun p : ↑(Set.Icc (0 : ℝ) T) =>
          galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (c p.1) i)) t := by
  classical
  set lam := Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  set fForce : ℝ → ℝ :=
    Set.IccExtend hT.le (fun p : ↑(Set.Icc (0 : ℝ) T) =>
      galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (c p.1) i) with hfForce_def
  have hfForce_cont : Continuous fForce := by
    refine Continuous.Icc_extend' ?_
    exact (galerkinTameForce_contOn (I := I) (M := M) g₀ a hR Nfun S hκ0 hκ hK c
      hcont i).domRestrict
  have hfForce_mem : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) T →
      fForce x = galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (c x) i := by
    intro x hx
    rw [hfForce_def, Set.IccExtend_of_mem hT.le _ hx]
  set v : ℝ → ℝ → ℝ := fun s y => -lam * y + fForce s with hv_def
  have hv_lip : ∀ s ∈ Set.Ico (0 : ℝ) T, LipschitzOnWith ⟨|lam|, abs_nonneg lam⟩
      (v s) (Set.univ : Set ℝ) := by
    intro s _
    have hlip : LipschitzWith ⟨|lam|, abs_nonneg lam⟩
        (fun y : ℝ => -lam * y + fForce s) := by
      refine LipschitzWith.of_dist_le_mul (fun y₁ y₂ => ?_)
      rw [Real.dist_eq, Real.dist_eq]
      have heq : -lam * y₁ + fForce s - (-lam * y₂ + fForce s) =
          -lam * (y₁ - y₂) := by ring
      rw [heq, abs_mul, abs_neg]
      change |lam| * |y₁ - y₂| ≤ |lam| * |y₁ - y₂|
      exact le_rfl
    exact hlip.lipschitzOnWith
  set gG : ℝ → ℝ := fun s => c s i with hgG_def
  set gP : ℝ → ℝ := fun s => perModeConvolution lam fForce s with hgP_def
  have hgG_cont : ContinuousOn gG (Set.Icc (0 : ℝ) T) := hcont i hi
  have hgP_cont : ContinuousOn gP (Set.Icc (0 : ℝ) T) :=
    (continuous_perModeConvolution lam hfForce_cont).continuousOn
  have hgG_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt gG (v s (gG s)) (Set.Ici s) s := by
    intro s hs
    have hd := hderiv s hs i hi
    have hforce_eq : fForce s =
        galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (c s) i :=
      hfForce_mem ⟨hs.1, le_of_lt hs.2⟩
    have hval : v s (gG s) =
        -lam * c s i + galerkinTameForce (I := I) (M := M) g₀ a hR Nfun S (c s) i := by
      simp only [hv_def, hgG_def, hforce_eq]
    rw [hval]
    exact hd
  have hgP_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt gP (v s (gP s)) (Set.Ici s) s := by
    intro s _
    have hd := (perModeConvolution_hasDerivAt lam hfForce_cont s).hasDerivWithinAt
      (s := Set.Ici s)
    have hval : v s (gP s) = fForce s - lam * perModeConvolution lam fForce s := by
      simp only [hv_def, hgP_def]; ring
    rw [hval]
    exact hd
  have hinit : gG 0 = gP 0 := by
    simp only [hgG_def, hgP_def, hzero i hi, perModeConvolution_zero_left]
  have heqOn : Set.EqOn gG gP (Set.Icc (0 : ℝ) T) :=
    ODE_solution_unique_of_mem_Icc_right hv_lip hgG_cont
      (fun s hs => hgG_deriv s hs) (fun s _ => Set.mem_univ _)
      hgP_cont (fun s hs => hgP_deriv s hs) (fun s _ => Set.mem_univ _) hinit
  exact heqOn ht


end Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin
end DifferentialGeometry

end

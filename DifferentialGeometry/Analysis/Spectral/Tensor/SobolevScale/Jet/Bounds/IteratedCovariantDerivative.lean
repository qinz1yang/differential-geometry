module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem iteratedCovGrad_comp_norm_rs
    (g₀ : SmoothRiemannianMetric I M) {r : ℕ} (s j i : ℕ)
    (S : SmoothCcTensor g₀ r s) :
    ‖iteratedCovGrad (I := I) g₀ r (s + j) i
        (iteratedCovGrad (I := I) g₀ r s j S)‖ =
      ‖iteratedCovGrad (I := I) g₀ r s (j + i) S‖ := by
  have hsq :
      ‖iteratedCovGrad (I := I) g₀ r (s + j) i
          (iteratedCovGrad (I := I) g₀ r s j S)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g₀ r s (j + i) S‖ ^ 2 := by
    simp only [SmoothCcTensor.norm_def]
    rw [tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g₀ r ((s + j) + i),
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g₀ r (s + (j + i))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simpa only [Nat.add_assoc] using
      riemannianFiberNormSq_iteratedCovGrad_comp
        (I := I) (M := M) g₀ r s j i S x
  have h1 : 0 ≤ ‖iteratedCovGrad (I := I) g₀ r (s + j) i
      (iteratedCovGrad (I := I) g₀ r s j S)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖iteratedCovGrad (I := I) g₀ r s (j + i) S‖ := norm_nonneg _
  nlinarith [hsq, h1, h2]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem iteratedCovGrad_comp_norm
    (g₀ : SmoothRiemannianMetric I M) (s j i : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖iteratedCovGrad (I := I) g₀ 0 (s + j) i (iteratedCovGrad (I := I) g₀ 0 s j S)‖ =
      ‖iteratedCovGrad (I := I) g₀ 0 s (j + i) S‖ := by
  exact iteratedCovGrad_comp_norm_rs (I := I) (M := M) (r := 0) g₀ s j i S

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem sum_iteratedCovGrad_covGrad_le_four_jet
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (covGrad (I := I) (M := M) g r s S)‖ ^ 2) ≤
      ∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  change ‖iteratedCovGrad (I := I) g r s 1 S‖ ^ 2 +
      ‖iteratedCovGrad (I := I) g r (s + 1) 1
        (covGrad (I := I) (M := M) g r s S)‖ ^ 2 +
      ‖iteratedCovGrad (I := I) g r (s + 1) 2
        (covGrad (I := I) (M := M) g r s S)‖ ^ 2 ≤ _
  rw [show ‖iteratedCovGrad (I := I) g r (s + 1) 1
      (covGrad (I := I) (M := M) g r s S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 2 S‖ ^ 2 by
        exact congrArg (fun x : ℝ => x ^ 2)
          (iteratedCovGrad_comp_norm_rs (I := I) (M := M) (r := r) g s 1 1 S),
    show ‖iteratedCovGrad (I := I) g r (s + 1) 2
      (covGrad (I := I) (M := M) g r s S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
        exact congrArg (fun x : ℝ => x ^ 2)
          (iteratedCovGrad_comp_norm_rs (I := I) (M := M) (r := r) g s 1 2 S)]
  norm_num

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem grad_inner_eq_h1
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    tensorL2Inner (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s S).toFun
        (covGrad (I := I) (M := M) g r s S).toFun =
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro x
  change DifferentialGeometry.TensorMetric.tensorInnerPointwise (I := I) (M := M)
      g r (s + 1) x
      (TensorRSSpace.toModel
        ((covGrad (I := I) (M := M) g r s S).toSection x))
      (TensorRSSpace.toModel
        ((covGrad (I := I) (M := M) g r s S).toSection x)) =
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S x
  exact (tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad
    (I := I) (M := M) g r s S S x).symm

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem h1_norm_sq_jet_core
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    ‖(⟨S⟩ : SmoothCcTensorH1 g r s)‖ ^ 2 =
      ‖S‖ ^ 2 + ‖covGrad (I := I) (M := M) g r s S‖ ^ 2 := by
  rw [SmoothCcTensorH1.norm_sq_eq_inner_self (I := I) (M := M),
    tensorH1Inner_def,
    ← SmoothCcTensor.norm_sq_eq_inner_self (I := I) (M := M) S,
    ← grad_inner_eq_h1 (I := I) (M := M) g r s S,
    ← SmoothCcTensor.norm_sq_eq_inner_self (I := I) (M := M)
      (covGrad (I := I) (M := M) g r s S)]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem h1_norm_second_covGrad_le_four_jet
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    ‖(⟨iteratedCovGrad (I := I) g r s 2 S⟩ :
        SmoothCcTensorH1 g r (s + 2))‖ ^ 2 ≤
      ∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  rw [h1_norm_sq_jet_core (I := I) (M := M) g r (s + 2)
    (iteratedCovGrad (I := I) g r s 2 S)]
  rw [show ‖covGrad (I := I) (M := M) g r (s + 2)
      (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
    have h := congrArg (fun x : ℝ => x ^ 2)
      (iteratedCovGrad_comp_norm_rs (I := I) (M := M) (r := r) g s 2 1 S)
    simp only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  nlinarith [sq_nonneg ‖S‖,
    sq_nonneg ‖iteratedCovGrad (I := I) g r s 1 S‖]

theorem hsJet_le
    (g₀ : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ := by
  obtain ⟨C, D, hC, hD, hle, hjet⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_spectralSobolevNorm_equiv_iteratedCovGrad_sum
      (I := I) (M := M) g₀ s n
  exact ⟨D, hD, hjet⟩

theorem hs_le_jet
    (g₀ : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ‖ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ≤
          C * ∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ := by
  obtain ⟨C, D, hC, hD, hle, hjet⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_spectralSobolevNorm_equiv_iteratedCovGrad_sum
      (I := I) (M := M) g₀ s n
  exact ⟨C, hC, hle⟩

theorem ccGrad_le
    (g₀ : SmoothRiemannianMetric I M) (s j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ‖ccTensorToHs (I := I) (M := M) g₀ (s + j) (k : ℝ)
            (iteratedCovGrad (I := I) g₀ 0 s j S)‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g₀ s ((k + j : ℕ) : ℝ) S‖ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := hs_le_jet (I := I) (M := M) g₀ (s + j) k
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := hsJet_le (I := I) (M := M) g₀ s (k + j)
  refine ⟨C₁ * (((k + 1 : ℕ) : ℝ) * C₂), by positivity, fun S => ?_⟩
  set Full : ℝ := ∑ b ∈ Finset.range (k + j + 1),
    ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ with hFull_def
  have hFull_nn : 0 ≤ Full := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hterm : ∀ a ∈ Finset.range (k + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 (s + j) a
          (iteratedCovGrad (I := I) g₀ 0 s j S)‖ ≤ Full := by
    intro a ha
    rw [iteratedCovGrad_comp_norm (I := I) (M := M) g₀ s j a S, hFull_def]
    refine Finset.single_le_sum
      (f := fun b => ‖iteratedCovGrad (I := I) g₀ 0 s b S‖)
      (fun _ _ => norm_nonneg _) ?_
    rw [Finset.mem_range] at ha ⊢
    omega
  have hshift : ∑ a ∈ Finset.range (k + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 (s + j) a
          (iteratedCovGrad (I := I) g₀ 0 s j S)‖ ≤
      ((k + 1 : ℕ) : ℝ) * Full := by
    calc ∑ a ∈ Finset.range (k + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 (s + j) a
            (iteratedCovGrad (I := I) g₀ 0 s j S)‖
        ≤ ∑ _a ∈ Finset.range (k + 1), Full := Finset.sum_le_sum hterm
      _ = ((k + 1 : ℕ) : ℝ) * Full := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have houter := hC₁ (iteratedCovGrad (I := I) g₀ 0 s j S)
  have hfull : Full ≤ C₂ *
      ‖ccTensorToHs (I := I) (M := M) g₀ s ((k + j : ℕ) : ℝ) S‖ := by
    rw [hFull_def]
    exact hC₂ S
  calc
    ‖ccTensorToHs (I := I) (M := M) g₀ (s + j) (k : ℝ)
        (iteratedCovGrad (I := I) g₀ 0 s j S)‖
      ≤ C₁ * ∑ a ∈ Finset.range (k + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 (s + j) a
            (iteratedCovGrad (I := I) g₀ 0 s j S)‖ := houter
    _ ≤ C₁ * (((k + 1 : ℕ) : ℝ) * Full) :=
      mul_le_mul_of_nonneg_left hshift hC₁_nn
    _ ≤ C₁ * (((k + 1 : ℕ) : ℝ) *
        (C₂ * ‖ccTensorToHs (I := I) (M := M) g₀ s ((k + j : ℕ) : ℝ) S‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC₁_nn
      exact mul_le_mul_of_nonneg_left hfull (by positivity)
    _ = (C₁ * (((k + 1 : ℕ) : ℝ) * C₂)) *
        ‖ccTensorToHs (I := I) (M := M) g₀ s ((k + j : ℕ) : ℝ) S‖ := by ring

theorem exists_iteratedCovGrad_sum_le_smoothCcToTensorHs
    (g₀ : SmoothRiemannianMetric I M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 2,
        ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j S‖ ≤
          C * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (n : ℝ) S‖ := by
  obtain ⟨C, hC_nn, hC⟩ := hsJet_le (I := I) (M := M) g₀ 2 n
  refine ⟨C, hC_nn, fun S => ?_⟩
  have heq : ccTensorToHs (I := I) (M := M) g₀ 2 (n : ℝ) S =
      smoothCcToTensorHs (I := I) (M := M) g₀ (n : ℝ) S :=
    TensorHs.ext (funext (fun _ => rfl))
  rw [← heq]
  exact hC S

end DifferentialGeometry.Analysis.Spectral

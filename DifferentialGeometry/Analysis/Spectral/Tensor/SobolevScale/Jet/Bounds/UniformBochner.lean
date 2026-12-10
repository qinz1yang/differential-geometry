module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Interval.Finset.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.Tensor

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

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem rawLap_le_secGrad_dim
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ ≤
      (Module.finrank ℝ E : ℝ) *
        ‖covGrad (I := I) (M := M) g₀ 0 (s + 1)
          (covGrad (I := I) (M := M) g₀ 0 s S)‖ := by
  classical
  set HH : SmoothCcTensor g₀ 0 (s + 1 + 1) :=
    covGrad (I := I) (M := M) g₀ 0 (s + 1) (covGrad (I := I) (M := M) g₀ 0 s S) with hHH_def
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
          ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * ∑ _i ∈ Finset.range 1,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 1 + 1) x (HH.toSection x) := by
    intro x
    rw [Finset.sum_const, Finset.card_range, one_nsmul, hHH_def]
    exact rawConnLap_fiberNormSq_le_secondCovGrad (I := I) (M := M) g₀ s S x
  have hpack := Integration.L2.Tensor.tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g₀ 1
    (fun _ => s + 1 + 1) (fun _ => HH) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)
    (Module.finrank ℝ E : ℝ) (Nat.cast_nonneg _) hpt
  rw [Finset.sum_const, Finset.card_range, one_nsmul] at hpack
  exact hpack

private theorem bochner_scalar_close
    {base pair lap Cbase Fc sum : ℝ}
    (hbase : base ≤ lap + Cbase * sum ^ 2)
    (hpair : |pair| ≤ Fc * sum ^ 2)
    (hneg : -|pair| ≤ pair) :
    base - pair ≤ lap + (Cbase + Fc) * sum ^ 2 := by
  nlinarith

private theorem norm_add_cross_scalar_close
    {base pair defect Cfun0 Crc dimR Cfun1 sum : ℝ}
    (hcross :
      2 * pair ≤ 2 * ((Crc * sum) * (dimR * (Cfun1 * sum))))
    (hdefect : defect ≤ Cfun0 ^ 2 * sum ^ 2) :
    base + 2 * pair + defect ≤
      base + (Cfun0 ^ 2 + 2 * (Crc * (dimR * Cfun1))) * sum ^ 2 := by
  nlinarith

omit [BoundarylessManifold I M] in
theorem bochner_step_uniform
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (Cbase : ℝ)
    (hbase : ∀ (u : SmoothCcTensor g₀ 0 s),
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k)
            (iteratedCovGrad (I := I) g₀ 0 s k u)‖ ^ 2 ≤
          ‖iteratedCovGrad (I := I) g₀ 0 s k
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2
          + Cbase * (∑ a ∈ Finset.range (k + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2) :
    ∀ (u : SmoothCcTensor g₀ 0 s),
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 ≤
        ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2
        + (Cbase + Fc 0) * (∑ a ∈ Finset.range (k + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  classical
  intro u
  set P : SmoothCcTensor g₀ 0 (s + k) := iteratedCovGrad (I := I) g₀ 0 s k u with hP_def
  set SUM : ℝ := ∑ a ∈ Finset.range (k + 2), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ with hSUM
  have hSUM_nn : (0 : ℝ) ≤ SUM := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hPnorm : ‖P‖ ≤ SUM := by
    rw [hP_def, hSUM]
    refine Finset.single_le_sum (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a u‖)
      (fun a _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hgradP_eq : covGrad (I := I) (M := M) g₀ 0 (s + k) P =
      iteratedCovGrad (I := I) g₀ 0 s (k + 1) u := by
    rw [hP_def, iteratedCovGrad_succ]
  have hgradPnorm : ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ ≤ SUM := by
    rw [hgradP_eq, hSUM]
    refine Finset.single_le_sum (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a u‖)
      (fun a _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hLHS_eq : iteratedCovGrad (I := I) g₀ 0 s (k + 2) u =
      covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
        (covGrad (I := I) (M := M) g₀ 0 (s + k) P) := by
    rw [hP_def]
    rfl
  have hLHS_norm_sq :
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 =
        Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 (s + k + 1 + 1)
            (covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
              (covGrad (I := I) (M := M) g₀ 0 (s + k) P)).toFun ^ 2 := by
    rw [SmoothCcTensor.norm_toL2, hLHS_eq,
      DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g₀
        (covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P))]
  have hweitz := weitzenbock_integrated_covGrad_l2_normSq (I := I) (M := M) g₀ (s + k) P
  have hcurv_eq :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k + 1)
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P) -
        covGrad (I := I) (M := M) g₀ 0 (s + k)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P) =
      pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P := rfl
  rw [hcurv_eq] at hweitz
  have hbase_eq :
      Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 (s + k)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P).toFun ^ 2 =
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P‖ ^ 2 := by
    rw [DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
      (I := I) (M := M) g₀ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P)]
  have hpair_le :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun| ≤
        ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ *
          ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := by
    have habs :
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
            (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun =
          (⟪pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P,
              covGrad (I := I) (M := M) g₀ 0 (s + k) P⟫_ℝ : ℝ) :=
      (SmoothCcTensor.inner_def (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P)
        (covGrad (I := I) (M := M) g₀ 0 (s + k) P)).symm
    rw [habs]
    exact abs_real_inner_le_norm
      (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P)
      (covGrad (I := I) (M := M) g₀ 0 (s + k) P)
  have hcurvnorm :
      ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ ≤ Fc 0 * SUM := by
    have hKb := hcurv (s + k) 0 P
    have hsumexp :
        ∑ a ∈ Finset.range (0 + 2), ‖iteratedCovGrad (I := I) g₀ 0 (s + k) a P‖ =
          ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := by
      rw [show (0 + 2) = 2 by ring, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero]
    rw [iteratedCovGrad_zero] at hKb
    rw [hsumexp] at hKb
    refine le_trans hKb ?_
    have hsum_le : ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ ≤ SUM := by
      have hPexpand : ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s k u‖ +
            ‖iteratedCovGrad (I := I) g₀ 0 s (k + 1) u‖ := by
        rw [hgradP_eq, hP_def]
      rw [hPexpand, hSUM]
      have hpair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_range]; omega
      have hsub :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair
          (fun a _ _ => norm_nonneg (iteratedCovGrad (I := I) g₀ 0 s a u))
      have hpairsum :
          ∑ a ∈ ({k, k + 1} : Finset ℕ), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ =
            ‖iteratedCovGrad (I := I) g₀ 0 s k u‖ +
              ‖iteratedCovGrad (I := I) g₀ 0 s (k + 1) u‖ := by
        rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      rw [hpairsum] at hsub
      exact hsub
    nlinarith only [hsum_le, hFc 0, hSUM_nn]
  have hpair_bound :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun| ≤ Fc 0 * SUM ^ 2 := by
    calc |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
            (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun|
        ≤ ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ *
            ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := hpair_le
      _ ≤ (Fc 0 * SUM) * SUM := by
          refine mul_le_mul hcurvnorm hgradPnorm (norm_nonneg _) ?_
          exact mul_nonneg (hFc 0) hSUM_nn
      _ = Fc 0 * SUM ^ 2 := by ring
  have hbase_le := hbase u
  rw [← hP_def] at hbase_le
  have hbase_toL2 :
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g₀ 0 s k
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_toL2]
  rw [hLHS_norm_sq, hweitz, hbase_eq, hbase_toL2]
  have hneg_le := neg_abs_le
    (Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
      (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
      (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun)
  exact bochner_scalar_close hbase_le hpair_bound hneg_le

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem rawIter_lap_reindex
    (g₀ : SmoothRiemannianMetric I M) (s i : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) =
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g₀ 0 s n
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S), ih,
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g₀ 0 s (n + 1) S]

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private theorem lap_shift_le
    (g₀ : SmoothRiemannianMetric I M) (s m n : ℕ) (hmn : m + 1 ≤ n)
    (S : SmoothCcTensor g₀ 0 s) :
    ∑ i ∈ Finset.range m, ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S‖ ≤
      ∑ i ∈ Finset.range n, ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ := by
  have key :
      (∑ i ∈ Finset.range m, ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S‖) +
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s 0 S‖ =
        ∑ i ∈ Finset.range (m + 1), ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ :=
    (Finset.sum_range_succ' (fun i => ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖) m).symm
  have hmono :
      ∑ i ∈ Finset.range (m + 1), ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ ≤
        ∑ i ∈ Finset.range n, ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      (fun _ _ _ => norm_nonneg _)
  have hnn : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s 0 S‖ := norm_nonneg _
  linarith [key, hmono, hnn]

end Spectral
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Tensor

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

def roughLapCommC (Fc : ℕ → ℝ) (m p : ℕ) : ℝ := ∑ q ∈ Finset.range m, Fc (p + q)

def rawLapIterC (Fc : ℕ → ℝ) (d a : ℕ) : ℝ := (d : ℝ) + roughLapCommC Fc a 0

def baseLowerC (Fc : ℕ → ℝ) (d k : ℕ) : ℝ :=
  roughLapCommC Fc k 0 ^ 2 +
    2 * (rawLapIterC Fc d (k - 1) * (Real.sqrt (d : ℝ) * roughLapCommC Fc k 1))

def bochnerStepC (Fc : ℕ → ℝ) (d k : ℕ) : ℝ := baseLowerC Fc d k + Fc 0

def ellipticTopC (Fc : ℕ → ℝ) (d J : ℕ) : ℝ :=
  if J = 0 then 1
  else Real.sqrt (1 + bochnerStepC Fc d (J - 1) * ((J + 1 : ℕ) : ℝ) ^ 2)

def ellipticEngC (Fc : ℕ → ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | J + 1 => max (ellipticEngC Fc d J) (ellipticEngC Fc d J * ellipticTopC Fc d J)

def jetEvenC (Fc : ℕ → ℝ) (d k : ℕ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) * (ellipticEngC Fc d (2 * k) * ((k : ℝ) + 1))

def iterRawLapC (Fc : ℕ → ℝ) (d : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | i + 1, p => iterRawLapC Fc d i p * ∑ a ∈ Finset.range (2 * i + p + 1), rawLapIterC Fc d a

def modeJetC (Fc : ℕ → ℝ) (d j : ℕ) : ℝ := iterRawLapC Fc d (j / 2) (j % 2) ^ 2

def hsCovsumC (Fc : ℕ → ℝ) (d n : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (n - 1) * (modeJetC Fc d 0 + modeJetC Fc d n))

def lapGradCommC (Fc : ℕ → ℝ) (d : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i + 1, p =>
      Fc p * (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc d i a) +
        rawLapIterC Fc d p * ∑ q ∈ Finset.range (p + 3), lapGradCommC Fc d i q

def jetOddC (Fc : ℕ → ℝ) (d k : ℕ) : ℝ :=
  jetEvenC Fc d k +
    ellipticEngC Fc d (2 * k) *
      (((k + 1 : ℕ) : ℝ) +
        (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc d i 0) * jetEvenC Fc d k)

def covsumHsC (Fc : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if n % 2 = 0 then jetEvenC Fc d (n / 2) else jetOddC Fc d (n / 2)

def h2CovsumC (K : ℝ) : ℝ := 2 + Real.sqrt (1 + 4 * K)

theorem h2CovsumC_nonneg (K : ℝ) : 0 ≤ h2CovsumC K := by
  unfold h2CovsumC
  positivity

def h3CovsumC (K₀ K₁ : ℝ) : ℝ :=
  let C₂ := h2CovsumC K₀
  C₂ + Real.sqrt ((1 + K₀ * C₂) ^ 2 + K₁ * C₂ ^ 2)

theorem h3CovsumC_nonneg (K₀ K₁ : ℝ) : 0 ≤ h3CovsumC K₀ K₁ := by
  unfold h3CovsumC
  exact add_nonneg (h2CovsumC_nonneg K₀) (Real.sqrt_nonneg _)

structure BochnerCoefficients where
  roughLapComm : ℕ → ℕ → ℝ
  rawLapIter : ℕ → ℝ
  baseLower : ℕ → ℝ
  bochnerStep : ℕ → ℝ
  ellipticTop : ℕ → ℝ
  ellipticEng : ℕ → ℝ
  jetEven : ℕ → ℝ
  iterRawLap : ℕ → ℕ → ℝ
  modeJet : ℕ → ℝ
  hsCovsum : ℕ → ℝ
  lapGradComm : ℕ → ℕ → ℝ
  jetOdd : ℕ → ℝ
  covsumHs : ℕ → ℝ
  h2Covsum : ℝ → ℝ
  h3Covsum : ℝ → ℝ → ℝ

abbrev bochnerCoefficients (Fc : ℕ → ℝ) (d : ℕ) : BochnerCoefficients where
  roughLapComm := roughLapCommC Fc
  rawLapIter := rawLapIterC Fc d
  baseLower := baseLowerC Fc d
  bochnerStep := bochnerStepC Fc d
  ellipticTop := ellipticTopC Fc d
  ellipticEng := ellipticEngC Fc d
  jetEven := jetEvenC Fc d
  iterRawLap := iterRawLapC Fc d
  modeJet := modeJetC Fc d
  hsCovsum := hsCovsumC Fc d
  lapGradComm := lapGradCommC Fc d
  jetOdd := jetOddC Fc d
  covsumHs := covsumHsC Fc d
  h2Covsum := h2CovsumC
  h3Covsum := h3CovsumC

theorem roughLapCommC_succ (Fc : ℕ → ℝ) (m p : ℕ) :
    roughLapCommC Fc (m + 1) p = Fc p + roughLapCommC Fc m (p + 1) := by
  have hre : ∑ q ∈ Finset.range m, Fc (p + (q + 1)) =
      ∑ q ∈ Finset.range m, Fc (p + 1 + q) :=
    Finset.sum_congr rfl (fun q _ => by rw [show p + (q + 1) = p + 1 + q from by omega])
  unfold roughLapCommC
  simp only [Finset.sum_range_succ', Nat.add_zero]
  rw [hre]
  exact add_comm _ _

theorem ellipticTopC_nonneg (Fc : ℕ → ℝ) (d J : ℕ) : 0 ≤ ellipticTopC Fc d J := by
  unfold ellipticTopC
  split
  · norm_num
  · exact Real.sqrt_nonneg _

theorem ellipticEngC_nonneg (Fc : ℕ → ℝ) (d J : ℕ) : 0 ≤ ellipticEngC Fc d J := by
  induction J with
  | zero => norm_num [ellipticEngC]
  | succ J ih =>
      rw [ellipticEngC]
      exact le_trans ih (le_max_left _ _)

theorem jetEvenC_nonneg (Fc : ℕ → ℝ) (d k : ℕ) : 0 ≤ jetEvenC Fc d k := by
  refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ellipticEngC_nonneg Fc d (2 * k)) ?_)
  positivity

theorem modeJetC_nonneg (Fc : ℕ → ℝ) (d j : ℕ) : 0 ≤ modeJetC Fc d j := sq_nonneg _

structure BochnerCoefficientNonneg (C : BochnerCoefficients) : Prop where
  roughLapComm : ∀ m p, 0 ≤ C.roughLapComm m p
  rawLapIter : ∀ a, 0 ≤ C.rawLapIter a
  baseLower : ∀ k, 0 ≤ C.baseLower k
  bochnerStep : ∀ k, 0 ≤ C.bochnerStep k
  ellipticTop : ∀ J, 0 ≤ C.ellipticTop J
  ellipticEng : ∀ J, 0 ≤ C.ellipticEng J
  jetEven : ∀ k, 0 ≤ C.jetEven k
  iterRawLap : ∀ i p, 0 ≤ C.iterRawLap i p
  modeJet : ∀ j, 0 ≤ C.modeJet j
  hsCovsum : ∀ n, 0 ≤ C.hsCovsum n
  lapGradComm : ∀ i p, 0 ≤ C.lapGradComm i p
  jetOdd : ∀ k, 0 ≤ C.jetOdd k
  covsumHs : ∀ n, 0 ≤ C.covsumHs n
  h2Covsum : ∀ K, 0 ≤ C.h2Covsum K
  h3Covsum : ∀ K₀ K₁, 0 ≤ C.h3Covsum K₀ K₁

theorem bochnerCoefficients_nonneg (Fc : ℕ → ℝ) (d : ℕ) (hFc : ∀ p, 0 ≤ Fc p) :
    BochnerCoefficientNonneg (bochnerCoefficients Fc d) := by
  have hrough : ∀ m p, 0 ≤ roughLapCommC Fc m p :=
    fun m p => Finset.sum_nonneg (fun _ _ => hFc _)
  have hraw : ∀ a, 0 ≤ rawLapIterC Fc d a :=
    fun a => add_nonneg (Nat.cast_nonneg d) (hrough a 0)
  have hbase : ∀ k, 0 ≤ baseLowerC Fc d k := by
    intro k
    refine add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
    exact mul_nonneg (hraw (k - 1))
      (mul_nonneg (Real.sqrt_nonneg _) (hrough k 1))
  have hbochner : ∀ k, 0 ≤ bochnerStepC Fc d k :=
    fun k => add_nonneg (hbase k) (hFc 0)
  have hiter : ∀ i p, 0 ≤ iterRawLapC Fc d i p := by
    intro i
    induction i with
    | zero =>
        intro p
        rw [iterRawLapC]
        norm_num
    | succ i ih =>
        intro p
        rw [iterRawLapC]
        exact mul_nonneg (ih p) (Finset.sum_nonneg (fun a _ => hraw a))
  have hlap : ∀ i p, 0 ≤ lapGradCommC Fc d i p := by
    intro i
    induction i with
    | zero =>
        intro p
        rw [lapGradCommC]
    | succ i ih =>
        intro p
        rw [lapGradCommC]
        refine add_nonneg (mul_nonneg (hFc p)
          (Finset.sum_nonneg (fun a _ => hiter i a))) ?_
        exact mul_nonneg (hraw p) (Finset.sum_nonneg (fun q _ => ih q))
  have hodd : ∀ k, 0 ≤ jetOddC Fc d k := by
    intro k
    refine add_nonneg (jetEvenC_nonneg Fc d k)
      (mul_nonneg (ellipticEngC_nonneg Fc d (2 * k)) (add_nonneg (Nat.cast_nonneg _) ?_))
    exact mul_nonneg (Finset.sum_nonneg (fun i _ => hlap i 0))
      (jetEvenC_nonneg Fc d k)
  have hcov : ∀ n, 0 ≤ covsumHsC Fc d n := by
    intro n
    unfold covsumHsC
    split
    · exact jetEvenC_nonneg Fc d _
    · exact hodd _
  exact
    { roughLapComm := hrough
      rawLapIter := hraw
      baseLower := hbase
      bochnerStep := hbochner
      ellipticTop := fun J => ellipticTopC_nonneg Fc d J
      ellipticEng := fun J => ellipticEngC_nonneg Fc d J
      jetEven := fun k => jetEvenC_nonneg Fc d k
      iterRawLap := hiter
      modeJet := fun j => modeJetC_nonneg Fc d j
      hsCovsum := fun n => Real.sqrt_nonneg _
      lapGradComm := hlap
      jetOdd := hodd
      covsumHs := hcov
      h2Covsum := fun K => h2CovsumC_nonneg K
      h3Covsum := fun K₀ K₁ => h3CovsumC_nonneg K₀ K₁ }

section ConstNonneg

variable {Fc : ℕ → ℝ} (hFc : ∀ p, 0 ≤ Fc p) {d : ℕ}
include hFc

theorem roughLapCommC_nonneg (m p : ℕ) : 0 ≤ roughLapCommC Fc m p :=
  (bochnerCoefficients_nonneg Fc 0 hFc).roughLapComm m p

theorem rawLapIterC_nonneg (a : ℕ) : 0 ≤ rawLapIterC Fc d a :=
  (bochnerCoefficients_nonneg Fc d hFc).rawLapIter a

theorem baseLowerC_nonneg (k : ℕ) : 0 ≤ baseLowerC Fc d k :=
  (bochnerCoefficients_nonneg Fc d hFc).baseLower k

theorem bochnerStepC_nonneg (k : ℕ) : 0 ≤ bochnerStepC Fc d k :=
  (bochnerCoefficients_nonneg Fc d hFc).bochnerStep k

theorem iterRawLapC_nonneg (i p : ℕ) : 0 ≤ iterRawLapC Fc d i p :=
  (bochnerCoefficients_nonneg Fc d hFc).iterRawLap i p

theorem lapGradCommC_nonneg (i p : ℕ) : 0 ≤ lapGradCommC Fc d i p :=
  (bochnerCoefficients_nonneg Fc d hFc).lapGradComm i p

theorem jetOddC_nonneg (k : ℕ) : 0 ≤ jetOddC Fc d k :=
  (bochnerCoefficients_nonneg Fc d hFc).jetOdd k

theorem covsumHsC_nonneg (n : ℕ) : 0 ≤ covsumHsC Fc d n :=
  (bochnerCoefficients_nonneg Fc d hFc).covsumHs n

end ConstNonneg

structure BochnerCoefficientLe (C C' : BochnerCoefficients) : Prop where
  roughLapComm : ∀ m p, C.roughLapComm m p ≤ C'.roughLapComm m p
  rawLapIter : ∀ a, C.rawLapIter a ≤ C'.rawLapIter a
  baseLower : ∀ k, C.baseLower k ≤ C'.baseLower k
  bochnerStep : ∀ k, C.bochnerStep k ≤ C'.bochnerStep k
  ellipticTop : ∀ J, C.ellipticTop J ≤ C'.ellipticTop J
  ellipticEng : ∀ J, C.ellipticEng J ≤ C'.ellipticEng J
  jetEven : ∀ k, C.jetEven k ≤ C'.jetEven k
  iterRawLap : ∀ i p, C.iterRawLap i p ≤ C'.iterRawLap i p
  modeJet : ∀ j, C.modeJet j ≤ C'.modeJet j
  hsCovsum : ∀ n, C.hsCovsum n ≤ C'.hsCovsum n
  lapGradComm : ∀ i p, C.lapGradComm i p ≤ C'.lapGradComm i p
  jetOdd : ∀ k, C.jetOdd k ≤ C'.jetOdd k
  covsumHs : ∀ n, C.covsumHs n ≤ C'.covsumHs n
  h2Covsum : ∀ K, C.h2Covsum K ≤ C'.h2Covsum K
  h3Covsum : ∀ K₀ K₁, C.h3Covsum K₀ K₁ ≤ C'.h3Covsum K₀ K₁

theorem bochnerCoefficients_mono {Fc Fc' : ℕ → ℝ} {d d' : ℕ}
    (hFc : ∀ p, 0 ≤ Fc p) (hFc_le : ∀ p, Fc p ≤ Fc' p) (hd : d ≤ d') :
    BochnerCoefficientLe (bochnerCoefficients Fc d) (bochnerCoefficients Fc' d') := by
  have hFc' : ∀ p, 0 ≤ Fc' p := fun p => le_trans (hFc p) (hFc_le p)
  have hn : BochnerCoefficientNonneg (bochnerCoefficients Fc d) :=
    bochnerCoefficients_nonneg Fc d hFc
  have hn' : BochnerCoefficientNonneg (bochnerCoefficients Fc' d') :=
    bochnerCoefficients_nonneg Fc' d' hFc'
  have hrough : ∀ m p, (bochnerCoefficients Fc d).roughLapComm m p ≤
      (bochnerCoefficients Fc' d').roughLapComm m p := by
    intro m p
    change roughLapCommC Fc m p ≤ roughLapCommC Fc' m p
    exact Finset.sum_le_sum (fun q _ => hFc_le (p + q))
  have hraw : ∀ a, (bochnerCoefficients Fc d).rawLapIter a ≤
      (bochnerCoefficients Fc' d').rawLapIter a := by
    intro a
    change rawLapIterC Fc d a ≤ rawLapIterC Fc' d' a
    unfold rawLapIterC
    exact add_le_add (Nat.cast_le.mpr hd) (hrough a 0)
  have hbase : ∀ k, (bochnerCoefficients Fc d).baseLower k ≤
      (bochnerCoefficients Fc' d').baseLower k := by
    intro k
    change baseLowerC Fc d k ≤ baseLowerC Fc' d' k
    unfold baseLowerC
    have hA : roughLapCommC Fc k 0 ≤ roughLapCommC Fc' k 0 := hrough k 0
    have hA0 : 0 ≤ roughLapCommC Fc k 0 := hn.roughLapComm k 0
    have hB : rawLapIterC Fc d (k - 1) ≤ rawLapIterC Fc' d' (k - 1) := hraw (k - 1)
    have hB0 : 0 ≤ rawLapIterC Fc d (k - 1) := hn.rawLapIter (k - 1)
    have hs : Real.sqrt (d : ℝ) ≤ Real.sqrt (d' : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hd)
    have hC : roughLapCommC Fc k 1 ≤ roughLapCommC Fc' k 1 := hrough k 1
    have hC0 : 0 ≤ roughLapCommC Fc k 1 := hn.roughLapComm k 1
    have hprod1 : Real.sqrt (d : ℝ) * roughLapCommC Fc k 1 ≤
        Real.sqrt (d' : ℝ) * roughLapCommC Fc' k 1 :=
      mul_le_mul hs hC hC0 (Real.sqrt_nonneg _)
    have hprod2 : rawLapIterC Fc d (k - 1) *
          (Real.sqrt (d : ℝ) * roughLapCommC Fc k 1) ≤
        rawLapIterC Fc' d' (k - 1) *
          (Real.sqrt (d' : ℝ) * roughLapCommC Fc' k 1) :=
      mul_le_mul hB hprod1 (mul_nonneg (Real.sqrt_nonneg _) hC0) (hn'.rawLapIter (k - 1))
    have hsq : roughLapCommC Fc k 0 ^ 2 ≤ roughLapCommC Fc' k 0 ^ 2 :=
      pow_le_pow_left₀ hA0 hA 2
    have htwo : 2 * (rawLapIterC Fc d (k - 1) *
          (Real.sqrt (d : ℝ) * roughLapCommC Fc k 1)) ≤
        2 * (rawLapIterC Fc' d' (k - 1) *
          (Real.sqrt (d' : ℝ) * roughLapCommC Fc' k 1)) :=
      mul_le_mul_of_nonneg_left hprod2 (by norm_num)
    exact add_le_add hsq htwo
  have hbochner : ∀ k, (bochnerCoefficients Fc d).bochnerStep k ≤
      (bochnerCoefficients Fc' d').bochnerStep k := by
    intro k
    change bochnerStepC Fc d k ≤ bochnerStepC Fc' d' k
    unfold bochnerStepC
    exact add_le_add (hbase k) (hFc_le 0)
  have hellipticTop : ∀ J, (bochnerCoefficients Fc d).ellipticTop J ≤
      (bochnerCoefficients Fc' d').ellipticTop J := by
    intro J
    change ellipticTopC Fc d J ≤ ellipticTopC Fc' d' J
    by_cases hJ : J = 0
    · subst J
      norm_num [ellipticTopC]
    · have hb : bochnerStepC Fc d (J - 1) ≤ bochnerStepC Fc' d' (J - 1) :=
        hbochner (J - 1)
      have hb0 : 0 ≤ bochnerStepC Fc d (J - 1) := hn.bochnerStep (J - 1)
      have hmul : bochnerStepC Fc d (J - 1) * ((J + 1 : ℕ) : ℝ) ^ 2 ≤
          bochnerStepC Fc' d' (J - 1) * ((J + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul hb le_rfl (sq_nonneg _) (hn'.bochnerStep (J - 1))
      have harg : 1 + bochnerStepC Fc d (J - 1) * ((J + 1 : ℕ) : ℝ) ^ 2 ≤
          1 + bochnerStepC Fc' d' (J - 1) * ((J + 1 : ℕ) : ℝ) ^ 2 := by
        linarith
      simp only [ellipticTopC, hJ]
      exact Real.sqrt_le_sqrt harg
  have hellipticEng : ∀ J, (bochnerCoefficients Fc d).ellipticEng J ≤
      (bochnerCoefficients Fc' d').ellipticEng J := by
    intro J
    change ellipticEngC Fc d J ≤ ellipticEngC Fc' d' J
    induction J with
    | zero => norm_num [ellipticEngC]
    | succ J ih =>
        rw [ellipticEngC, ellipticEngC]
        have htop : ellipticTopC Fc d J ≤ ellipticTopC Fc' d' J := hellipticTop J
        have h0 : 0 ≤ ellipticEngC Fc d J := ellipticEngC_nonneg Fc d J
        have hmul : ellipticEngC Fc d J * ellipticTopC Fc d J ≤
            ellipticEngC Fc' d' J * ellipticTopC Fc' d' J :=
          mul_le_mul ih htop (ellipticTopC_nonneg Fc d J) (ellipticEngC_nonneg Fc' d' J)
        exact max_le_max ih hmul
  have hjetEven : ∀ k, (bochnerCoefficients Fc d).jetEven k ≤
      (bochnerCoefficients Fc' d').jetEven k := by
    intro k
    change jetEvenC Fc d k ≤ jetEvenC Fc' d' k
    unfold jetEvenC
    have heng : ellipticEngC Fc d (2 * k) ≤ ellipticEngC Fc' d' (2 * k) :=
      hellipticEng (2 * k)
    have h0 : 0 ≤ ellipticEngC Fc d (2 * k) := ellipticEngC_nonneg Fc d (2 * k)
    have hinner : ellipticEngC Fc d (2 * k) * ((k : ℝ) + 1) ≤
        ellipticEngC Fc' d' (2 * k) * ((k : ℝ) + 1) :=
      mul_le_mul heng le_rfl (by positivity) (ellipticEngC_nonneg Fc' d' (2 * k))
    exact mul_le_mul le_rfl hinner (by positivity) (by positivity)
  have hiter : ∀ i p, (bochnerCoefficients Fc d).iterRawLap i p ≤
      (bochnerCoefficients Fc' d').iterRawLap i p := by
    intro i
    induction i with
    | zero =>
        intro p
        change iterRawLapC Fc d 0 p ≤ iterRawLapC Fc' d' 0 p
        rw [iterRawLapC, iterRawLapC]
    | succ i ih =>
        intro p
        change iterRawLapC Fc d (i + 1) p ≤ iterRawLapC Fc' d' (i + 1) p
        rw [iterRawLapC, iterRawLapC]
        have hsum : ∑ a ∈ Finset.range (2 * i + p + 1), rawLapIterC Fc d a ≤
            ∑ a ∈ Finset.range (2 * i + p + 1), rawLapIterC Fc' d' a :=
          Finset.sum_le_sum (fun a _ => hraw a)
        have h0 : 0 ≤ ∑ a ∈ Finset.range (2 * i + p + 1), rawLapIterC Fc d a :=
          Finset.sum_nonneg (fun a _ => hn.rawLapIter a)
        exact mul_le_mul (ih p) hsum h0 (hn'.iterRawLap i p)
  have hmode : ∀ j, (bochnerCoefficients Fc d).modeJet j ≤
      (bochnerCoefficients Fc' d').modeJet j := by
    intro j
    change modeJetC Fc d j ≤ modeJetC Fc' d' j
    unfold modeJetC
    exact pow_le_pow_left₀ (hn.iterRawLap (j / 2) (j % 2)) (hiter (j / 2) (j % 2)) 2
  have hhs : ∀ n, (bochnerCoefficients Fc d).hsCovsum n ≤
      (bochnerCoefficients Fc' d').hsCovsum n := by
    intro n
    change hsCovsumC Fc d n ≤ hsCovsumC Fc' d' n
    unfold hsCovsumC
    have hfac : (2 : ℝ) ^ (n - 1) * (modeJetC Fc d 0 + modeJetC Fc d n) ≤
        (2 : ℝ) ^ (n - 1) * (modeJetC Fc' d' 0 + modeJetC Fc' d' n) :=
      mul_le_mul_of_nonneg_left (add_le_add (hmode 0) (hmode n)) (by positivity)
    exact Real.sqrt_le_sqrt hfac
  have hlap : ∀ i p, (bochnerCoefficients Fc d).lapGradComm i p ≤
      (bochnerCoefficients Fc' d').lapGradComm i p := by
    intro i
    induction i with
    | zero =>
        intro p
        change lapGradCommC Fc d 0 p ≤ lapGradCommC Fc' d' 0 p
        rw [lapGradCommC, lapGradCommC]
    | succ i ih =>
        intro p
        change lapGradCommC Fc d (i + 1) p ≤ lapGradCommC Fc' d' (i + 1) p
        rw [lapGradCommC, lapGradCommC]
        have hsum1 : ∑ a ∈ Finset.range (p + 2), iterRawLapC Fc d i a ≤
            ∑ a ∈ Finset.range (p + 2), iterRawLapC Fc' d' i a :=
          Finset.sum_le_sum (fun a _ => hiter i a)
        have hsum1_0 : 0 ≤ ∑ a ∈ Finset.range (p + 2), iterRawLapC Fc d i a :=
          Finset.sum_nonneg (fun a _ => hn.iterRawLap i a)
        have hterm1 : Fc p * (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc d i a) ≤
            Fc' p * (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc' d' i a) :=
          mul_le_mul (hFc_le p) hsum1 hsum1_0 (hFc' p)
        have hsum2 : ∑ q ∈ Finset.range (p + 3), lapGradCommC Fc d i q ≤
            ∑ q ∈ Finset.range (p + 3), lapGradCommC Fc' d' i q :=
          Finset.sum_le_sum (fun q _ => ih q)
        have hsum2_0 : 0 ≤ ∑ q ∈ Finset.range (p + 3), lapGradCommC Fc d i q :=
          Finset.sum_nonneg (fun q _ => hn.lapGradComm i q)
        have hterm2 : rawLapIterC Fc d p *
              (∑ q ∈ Finset.range (p + 3), lapGradCommC Fc d i q) ≤
            rawLapIterC Fc' d' p *
              (∑ q ∈ Finset.range (p + 3), lapGradCommC Fc' d' i q) :=
          mul_le_mul (hraw p) hsum2 hsum2_0 (hn'.rawLapIter p)
        exact add_le_add hterm1 hterm2
  have hjetOdd : ∀ k, (bochnerCoefficients Fc d).jetOdd k ≤
      (bochnerCoefficients Fc' d').jetOdd k := by
    intro k
    change jetOddC Fc d k ≤ jetOddC Fc' d' k
    unfold jetOddC
    have heven : jetEvenC Fc d k ≤ jetEvenC Fc' d' k := hjetEven k
    have heng : ellipticEngC Fc d (2 * k) ≤ ellipticEngC Fc' d' (2 * k) :=
      hellipticEng (2 * k)
    have hsum : ∑ i ∈ Finset.range (k + 1), lapGradCommC Fc d i 0 ≤
        ∑ i ∈ Finset.range (k + 1), lapGradCommC Fc' d' i 0 :=
      Finset.sum_le_sum (fun i _ => hlap i 0)
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), lapGradCommC Fc d i 0 :=
      Finset.sum_nonneg (fun i _ => hn.lapGradComm i 0)
    have hprod : (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc d i 0) *
          jetEvenC Fc d k ≤
        (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc' d' i 0) *
          jetEvenC Fc' d' k :=
      mul_le_mul hsum heven (hn.jetEven k) (le_trans hsum0 hsum)
    have hinner : ((k + 1 : ℕ) : ℝ) +
          (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc d i 0) * jetEvenC Fc d k ≤
        ((k + 1 : ℕ) : ℝ) +
          (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc' d' i 0) * jetEvenC Fc' d' k :=
      add_le_add le_rfl hprod
    have hinner0 : 0 ≤ ((k + 1 : ℕ) : ℝ) +
        (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc d i 0) * jetEvenC Fc d k :=
      add_nonneg (Nat.cast_nonneg _) (mul_nonneg hsum0 (hn.jetEven k))
    have houter : ellipticEngC Fc d (2 * k) *
          (((k + 1 : ℕ) : ℝ) +
            (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc d i 0) * jetEvenC Fc d k) ≤
        ellipticEngC Fc' d' (2 * k) *
          (((k + 1 : ℕ) : ℝ) +
            (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc' d' i 0) * jetEvenC Fc' d' k) :=
      mul_le_mul heng hinner hinner0 (ellipticEngC_nonneg Fc' d' (2 * k))
    exact add_le_add heven houter
  have hcovsum : ∀ n, (bochnerCoefficients Fc d).covsumHs n ≤
      (bochnerCoefficients Fc' d').covsumHs n := by
    intro n
    change covsumHsC Fc d n ≤ covsumHsC Fc' d' n
    unfold covsumHsC
    split
    · exact hjetEven (n / 2)
    · exact hjetOdd (n / 2)
  have h2 : ∀ K, (bochnerCoefficients Fc d).h2Covsum K ≤
      (bochnerCoefficients Fc' d').h2Covsum K := by
    intro K
    change h2CovsumC K ≤ h2CovsumC K
    exact le_rfl
  have h3 : ∀ K₀ K₁, (bochnerCoefficients Fc d).h3Covsum K₀ K₁ ≤
      (bochnerCoefficients Fc' d').h3Covsum K₀ K₁ := by
    intro K₀ K₁
    change h3CovsumC K₀ K₁ ≤ h3CovsumC K₀ K₁
    exact le_rfl
  exact
    { roughLapComm := hrough
      rawLapIter := hraw
      baseLower := hbase
      bochnerStep := hbochner
      ellipticTop := hellipticTop
      ellipticEng := hellipticEng
      jetEven := hjetEven
      iterRawLap := hiter
      modeJet := hmode
      hsCovsum := hhs
      lapGradComm := hlap
      jetOdd := hjetOdd
      covsumHs := hcovsum
      h2Covsum := h2
      h3Covsum := h3 }

structure IsCurvAction0 (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ S : SmoothCcTensor g₀ 0 s,
    ‖pointwiseTensorCurv (I := I) (M := M) g₀ s S‖ ≤
      K * ∑ a ∈ Finset.range 2, ‖iteratedCovGrad (I := I) g₀ 0 s a S‖

private lemma bochner_step_action_tail
    (A B C D Cbase K : ℝ)
    (hbase : A ≤ B + Cbase * D)
    (hpair : |C| ≤ K * D) :
    A - C ≤ B + (Cbase + K) * D := by
  have hneg : -C ≤ |C| := by
    simpa using (le_abs_self (-C) : -C ≤ |(-C : ℝ)|)
  nlinarith

private lemma baseAddLower_tail
    (A I D S X Y C0 : ℝ)
    (hI : 2 * I ≤ 2 * ((X * S) * (Y * S)))
    (hD : D ≤ C0 * S ^ 2) :
    A + 2 * I + D ≤ A + (C0 + 2 * (X * Y)) * S ^ 2 := by
  nlinarith

omit [BoundarylessManifold I M] in
theorem bochner_step_action
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ)
    (K : ℝ) (hact : IsCurvAction0 (I := I) (M := M) g₀ (s + k) K)
    (Cbase : ℝ)
    (hbase : ∀ (u : SmoothCcTensor g₀ 0 s),
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k)
            (iteratedCovGrad (I := I) g₀ 0 s k u)‖ ^ 2 ≤
          ‖iteratedCovGrad (I := I) g₀ 0 s k
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2
          + Cbase * (∑ a ∈ Finset.range (k + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2) :
    ∀ (u : SmoothCcTensor g₀ 0 s),
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 ≤
        ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2
        + (Cbase + K) * (∑ a ∈ Finset.range (k + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  classical
  intro u
  set P : SmoothCcTensor g₀ 0 (s + k) := iteratedCovGrad (I := I) g₀ 0 s k u with hP_def
  set SUM : ℝ := ∑ a ∈ Finset.range (k + 2), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ with hSUM
  have hSUM_nn : (0 : ℝ) ≤ SUM := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hPnorm : ‖P‖ ≤ SUM := by
    rw [hP_def, hSUM]
    refine Finset.single_le_sum (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a u‖)
      (fun a _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hgradP_eq : covGrad (I := I) (M := M) g₀ 0 (s + k) P =
      iteratedCovGrad (I := I) g₀ 0 s (k + 1) u := by
    rw [hP_def, iteratedCovGrad_succ]
  have hgradPnorm : ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ ≤ SUM := by
    rw [hgradP_eq, hSUM]
    refine Finset.single_le_sum (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a u‖)
      (fun a _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hLHS_eq : iteratedCovGrad (I := I) g₀ 0 s (k + 2) u =
      covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
        (covGrad (I := I) (M := M) g₀ 0 (s + k) P) := by
    rw [hP_def]
    rfl
  have hLHS_norm_sq :
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 =
        Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 (s + k + 1 + 1)
            (covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
              (covGrad (I := I) (M := M) g₀ 0 (s + k) P)).toFun ^ 2 := by
    rw [SmoothCcTensor.norm_toL2, hLHS_eq,
      DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g₀
        (covGrad (I := I) (M := M) g₀ 0 (s + k + 1)
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P))]
  have hweitz := weitzenbock_integrated_covGrad_l2_normSq (I := I) (M := M) g₀ (s + k) P
  have hcurv_eq :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k + 1)
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P) -
        covGrad (I := I) (M := M) g₀ 0 (s + k)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P) =
      pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P := rfl
  rw [hcurv_eq] at hweitz
  have hbase_eq :
      Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 (s + k)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P).toFun ^ 2 =
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P‖ ^ 2 := by
    rw [DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
      (I := I) (M := M) g₀ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P)]
  have hpair_le :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun| ≤
        ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ *
          ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := by
    have habs :
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
            (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun =
          (⟪pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P,
              covGrad (I := I) (M := M) g₀ 0 (s + k) P⟫_ℝ : ℝ) :=
      (SmoothCcTensor.inner_def (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P)
        (covGrad (I := I) (M := M) g₀ 0 (s + k) P)).symm
    rw [habs]
    exact abs_real_inner_le_norm
      (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P)
      (covGrad (I := I) (M := M) g₀ 0 (s + k) P)
  have hcurvnorm :
      ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ ≤ K * SUM := by
    have hKb := hact.bound P
    have hsumexp :
        ∑ a ∈ Finset.range 2, ‖iteratedCovGrad (I := I) g₀ 0 (s + k) a P‖ =
          ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero]
    rw [hsumexp] at hKb
    refine le_trans hKb ?_
    have hsum_le : ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ ≤ SUM := by
      have hPexpand : ‖P‖ + ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s k u‖ +
            ‖iteratedCovGrad (I := I) g₀ 0 s (k + 1) u‖ := by
        rw [hgradP_eq, hP_def]
      rw [hPexpand, hSUM]
      have hpair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_range]; omega
      have hsub :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair
          (fun a _ _ => norm_nonneg (iteratedCovGrad (I := I) g₀ 0 s a u))
      have hpairsum :
          ∑ a ∈ ({k, k + 1} : Finset ℕ), ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ =
            ‖iteratedCovGrad (I := I) g₀ 0 s k u‖ +
              ‖iteratedCovGrad (I := I) g₀ 0 s (k + 1) u‖ := by
        rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      rw [hpairsum] at hsub
      exact hsub
    nlinarith only [hsum_le, hact.nonneg, hSUM_nn]
  have hpair_bound :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
          (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun| ≤ K * SUM ^ 2 := by
    calc |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
            (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun|
        ≤ ‖pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P‖ *
            ‖covGrad (I := I) (M := M) g₀ 0 (s + k) P‖ := hpair_le
      _ ≤ (K * SUM) * SUM := by
          refine mul_le_mul hcurvnorm hgradPnorm (norm_nonneg _) ?_
          exact mul_nonneg hact.nonneg hSUM_nn
      _ = K * SUM ^ 2 := by ring
  have hbase_le := hbase u
  rw [← hP_def] at hbase_le
  have hbase_toL2 :
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g₀ 0 s k
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_toL2]
  rw [hLHS_norm_sq, hweitz, hbase_eq, hbase_toL2]
  exact bochner_step_action_tail
    (‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k) P‖ ^ 2)
    (‖iteratedCovGrad (I := I) g₀ 0 s k
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2)
    (Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + k + 1)
      (pointwiseTensorCurv (I := I) (M := M) g₀ (s + k) P).toFun
      (covGrad (I := I) (M := M) g₀ 0 (s + k) P).toFun)
    (SUM ^ 2) Cbase K hbase_le hpair_bound

omit [BoundarylessManifold I M] in
theorem covsum_hs_two
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) {K : ℝ}
    (hact : IsCurvAction0 (I := I) (M := M) g₀ s K)
    (S : SmoothCcTensor g₀ 0 s) :
    ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
      h2CovsumC K * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (2 : ℝ) S‖ := by
  classical
  set N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (2 : ℝ) S‖ with hN
  have hN_nn : 0 ≤ N := norm_nonneg _
  have hbase : ‖S‖ ≤ N := by
    have hzero := TensorHilbert.CovariantJet.rawIter_even (I := I) (M := M) g₀ s 0 S
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, SmoothCcTensor.norm_toL2] at hzero
    refine hzero.trans ?_
    rw [hN]
    exact TensorHilbert.CovariantJet.ccToHs_norm_mono (I := I) (M := M) g₀ s (by norm_num) S
  have hlap : ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ ≤ N := by
    have hone := TensorHilbert.CovariantJet.rawIter_even (I := I) (M := M) g₀ s 1 S
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_one, SmoothCcTensor.norm_toL2] at hone
    simpa [hN] using hone
  have hdir :
      ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ ^ 2 ≤
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ * ‖S‖ := by
    have h := covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor (I := I) (M := M) g₀ s S
    rw [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g₀
        (covGrad (I := I) (M := M) g₀ 0 s S),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g₀
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g₀ S] at h
    exact h
  have hgrad_sq : ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ ^ 2 ≤ N ^ 2 := by
    calc
      ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ ^ 2
          ≤ ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ * ‖S‖ := hdir
      _ ≤ N * N := mul_le_mul hlap hbase (norm_nonneg _) hN_nn
      _ = N ^ 2 := by ring
  have hgrad : ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ ≤ N :=
    le_of_sq_le_sq hgrad_sq hN_nn
  have hcomm : ∀ u : SmoothCcTensor g₀ 0 s,
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 0)
          (iteratedCovGrad (I := I) g₀ 0 s 0 u)‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 s 0
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2 +
          0 * (∑ a ∈ Finset.range (0 + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
    intro u
    simp only [Nat.add_zero, iteratedCovGrad_zero, zero_mul, add_zero]
    exact le_rfl
  have hstep := bochner_step_action (I := I) (M := M) g₀ s 0 K hact 0 hcomm S
  rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2] at hstep
  simp only [zero_add, iteratedCovGrad_zero] at hstep
  have hsum01 :
      ∑ a ∈ Finset.range 2, ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤ 2 * N := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, iteratedCovGrad_zero]
    linarith only [hbase, hgrad]
  have hlap_sq : ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ ^ 2 ≤ N ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlap 2
  have hsum_sq :
      (∑ a ∈ Finset.range 2, ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 ≤
        (2 * N) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hsum01 2
  have hKsum :
      K * (∑ a ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 ≤ K * (2 * N) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq hact.nonneg
  have hsqrt_arg : 0 ≤ 1 + 4 * K :=
    add_nonneg zero_le_one (mul_nonneg (by norm_num) hact.nonneg)
  have hsqrt_sq : Real.sqrt (1 + 4 * K) ^ 2 = 1 + 4 * K :=
    Real.sq_sqrt hsqrt_arg
  have hsecond_sq :
      ‖iteratedCovGrad (I := I) g₀ 0 s 2 S‖ ^ 2 ≤
        (Real.sqrt (1 + 4 * K) * N) ^ 2 := by
    calc
      ‖iteratedCovGrad (I := I) g₀ 0 s 2 S‖ ^ 2 ≤
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ ^ 2 +
            K * (∑ a ∈ Finset.range 2,
              ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := hstep
      _ ≤ N ^ 2 + K * (2 * N) ^ 2 := add_le_add hlap_sq hKsum
      _ = (1 + 4 * K) * N ^ 2 := by ring
      _ = Real.sqrt (1 + 4 * K) ^ 2 * N ^ 2 := by rw [hsqrt_sq]
      _ = (Real.sqrt (1 + 4 * K) * N) ^ 2 := by ring
  have hsecond : ‖iteratedCovGrad (I := I) g₀ 0 s 2 S‖ ≤
      Real.sqrt (1 + 4 * K) * N :=
    le_of_sq_le_sq hsecond_sq (mul_nonneg (Real.sqrt_nonneg _) hN_nn)
  calc
    ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ =
        ‖S‖ + ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ +
          ‖iteratedCovGrad (I := I) g₀ 0 s 2 S‖ := by
            norm_num [Finset.sum_range_succ, iteratedCovGrad_zero]
    _ ≤ N + N + Real.sqrt (1 + 4 * K) * N := add_le_add (add_le_add hbase hgrad) hsecond
    _ = h2CovsumC K *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (2 : ℝ) S‖ := by
      rw [hN]
      unfold h2CovsumC
      ring

omit [BoundarylessManifold I M] in
theorem covsum_hs_three
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) {K₀ K₁ : ℝ}
    (hact₀ : IsCurvAction0 (I := I) (M := M) g₀ s K₀)
    (hact₁ : IsCurvAction0 (I := I) (M := M) g₀ (s + 1) K₁)
    (S : SmoothCcTensor g₀ 0 s) :
    ∑ j ∈ Finset.range 4, ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
      h3CovsumC K₀ K₁ *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (3 : ℝ) S‖ := by
  classical
  let C₂ : ℝ := h2CovsumC K₀
  let C₃ : ℝ := Real.sqrt ((1 + K₀ * C₂) ^ 2 + K₁ * C₂ ^ 2)
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (3 : ℝ) S‖
  have hC₂ : 0 ≤ C₂ := h2CovsumC_nonneg K₀
  have hN : 0 ≤ N := norm_nonneg _
  have hHtwo :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (2 : ℝ) S‖ ≤ N := by
    dsimp [N]
    exact TensorHilbert.CovariantJet.ccToHs_norm_mono (I := I) (M := M) g₀ s (by norm_num) S
  have hlow :
      ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤ C₂ * N := by
    calc
      ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g₀ 0 s j S‖
          ≤ C₂ * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (2 : ℝ) S‖ :=
        covsum_hs_two (I := I) (M := M) g₀ s hact₀ S
      _ ≤ C₂ * N := mul_le_mul_of_nonneg_left hHtwo hC₂
  have hlow_two :
      ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ +
          ‖iteratedCovGrad (I := I) g₀ 0 s 2 S‖ ≤ C₂ * N := by
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range 3 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => norm_nonneg (iteratedCovGrad (I := I) g₀ 0 s j S))
    have hpair :
        ∑ j ∈ ({1, 2} : Finset ℕ), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ +
            ‖iteratedCovGrad (I := I) g₀ 0 s 2 S‖ := by
      norm_num
    rw [hpair] at hle
    exact hle.trans hlow
  let P : SmoothCcTensor g₀ 0 (s + 1) :=
    covGrad (I := I) (M := M) g₀ 0 s S
  have hcomm : ∀ u : SmoothCcTensor g₀ 0 (s + 1),
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 ((s + 1) + 0)
          (iteratedCovGrad (I := I) g₀ 0 (s + 1) 0 u)‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) 0
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) u)‖ ^ 2 +
          0 * (∑ a ∈ Finset.range (0 + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a u‖) ^ 2 := by
    intro u
    simp only [Nat.add_zero, iteratedCovGrad_zero, zero_mul, add_zero]
    exact le_rfl
  have hstep := bochner_step_action (I := I) (M := M) g₀ (s + 1) 0 K₁ hact₁ 0 hcomm P
  rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2] at hstep
  simp only [zero_add, iteratedCovGrad_zero] at hstep
  have hlap_split :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) P =
        covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) +
          pointwiseTensorCurv (I := I) (M := M) g₀ s S := by
    dsimp [P]
    rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g₀ s S]
  have hmain :
      ‖covGrad (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ ≤ N := by
    have h := TensorHilbert.CovariantJet.covIter_odd (I := I) (M := M) g₀ s 1 S
    simpa [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_one, N] using h
  have hcurv :
      ‖pointwiseTensorCurv (I := I) (M := M) g₀ s S‖ ≤ K₀ * (C₂ * N) := by
    have h := hact₀.bound S
    have hsum :
        ∑ a ∈ Finset.range 2, ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤ C₂ * N := by
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => norm_nonneg (iteratedCovGrad (I := I) g₀ 0 s j S))).trans hlow
    exact h.trans (mul_le_mul_of_nonneg_left hsum hact₀.nonneg)
  have hlap :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) P‖ ≤
        (1 + K₀ * C₂) * N := by
    rw [hlap_split]
    calc
      ‖covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) +
          pointwiseTensorCurv (I := I) (M := M) g₀ s S‖
          ≤ ‖covGrad (I := I) (M := M) g₀ 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ +
              ‖pointwiseTensorCurv (I := I) (M := M) g₀ s S‖ := norm_add_le _ _
      _ ≤ N + K₀ * (C₂ * N) := add_le_add hmain hcurv
      _ = (1 + K₀ * C₂) * N := by ring
  have hlap_sq :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) P‖ ^ 2 ≤
        ((1 + K₀ * C₂) * N) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlap 2
  have hPsum :
      ∑ a ∈ Finset.range 2, ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a P‖ ≤
        C₂ * N := by
    have hP0 : ‖P‖ = ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ := by
      rfl
    have hP1 :
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) 1 P‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s 2 S‖ := by
      dsimp [P]
    rw [Finset.sum_range_succ, Finset.sum_range_one, iteratedCovGrad_zero]
    rw [hP0, hP1]
    exact hlow_two
  have hPsum_sq :
      (∑ a ∈ Finset.range 2, ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a P‖) ^ 2 ≤
        (C₂ * N) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hPsum 2
  have hKsum :
      K₁ * (∑ a ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a P‖) ^ 2 ≤
        K₁ * (C₂ * N) ^ 2 :=
    mul_le_mul_of_nonneg_left hPsum_sq hact₁.nonneg
  have hrad : 0 ≤ (1 + K₀ * C₂) ^ 2 + K₁ * C₂ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hact₁.nonneg (sq_nonneg _))
  have hC₃ : 0 ≤ C₃ := Real.sqrt_nonneg _
  have hC₃_sq : C₃ ^ 2 = (1 + K₀ * C₂) ^ 2 + K₁ * C₂ ^ 2 := by
    dsimp [C₃]
    rw [Real.sq_sqrt hrad]
  have htop_sq :
      ‖iteratedCovGrad (I := I) g₀ 0 s 3 S‖ ^ 2 ≤ (C₃ * N) ^ 2 := by
    have htop_eq :
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) 2 P‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s 3 S‖ := by
      dsimp [P]
    have hstep' :
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) 2 P‖ ^ 2 ≤
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) P‖ ^ 2 +
            K₁ * (∑ a ∈ Finset.range 2,
              ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a P‖) ^ 2 := by
      simpa using hstep
    rw [htop_eq] at hstep'
    calc
      ‖iteratedCovGrad (I := I) g₀ 0 s 3 S‖ ^ 2
          ≤ ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) P‖ ^ 2 +
              K₁ * (∑ a ∈ Finset.range 2,
                ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a P‖) ^ 2 := hstep'
      _ ≤ ((1 + K₀ * C₂) * N) ^ 2 + K₁ * (C₂ * N) ^ 2 :=
        add_le_add hlap_sq hKsum
      _ = ((1 + K₀ * C₂) ^ 2 + K₁ * C₂ ^ 2) * N ^ 2 := by ring
      _ = C₃ ^ 2 * N ^ 2 := by rw [hC₃_sq]
      _ = (C₃ * N) ^ 2 := by ring
  have htop : ‖iteratedCovGrad (I := I) g₀ 0 s 3 S‖ ≤ C₃ * N :=
    le_of_sq_le_sq htop_sq (mul_nonneg hC₃ hN)
  rw [Finset.sum_range_succ]
  calc
    ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ +
          ‖iteratedCovGrad (I := I) g₀ 0 s 3 S‖
        ≤ C₂ * N + C₃ * N := add_le_add hlow htop
    _ = h3CovsumC K₀ K₁ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (3 : ℝ) S‖ := by
      dsimp [C₂, C₃, N, h3CovsumC]
      ring

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem roughLapComm_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (m : ℕ) :
    ∀ (s p : ℕ) (S : SmoothCcTensor g₀ 0 s),
      ‖iteratedCovGrad (I := I) g₀ 0 (s + m) p
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + m)
              (iteratedCovGrad (I := I) g₀ 0 s m S) -
            iteratedCovGrad (I := I) g₀ 0 s m
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S))‖ ≤
        roughLapCommC Fc m p * ∑ a ∈ Finset.range (m + p + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
  classical
  induction m with
  | zero =>
    intro s p S
    have hcomm0 :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 0)
            (iteratedCovGrad (I := I) g₀ 0 s 0 S) -
            iteratedCovGrad (I := I) g₀ 0 s 0
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) =
          (0 : SmoothCcTensor g₀ 0 (s + 0)) := by
      simp only [iteratedCovGrad_zero, Nat.add_zero, sub_self]
    rw [hcomm0]
    have hz : iteratedCovGrad (I := I) g₀ 0 (s + 0) p (0 : SmoothCcTensor g₀ 0 (s + 0)) =
        (0 : SmoothCcTensor g₀ 0 (s + 0 + p)) := by
      have := iteratedCovGrad_sub (I := I) (M := M) g₀ 0 (s + 0) p
        (0 : SmoothCcTensor g₀ 0 (s + 0)) (0 : SmoothCcTensor g₀ 0 (s + 0))
      simpa using this
    have h0 : roughLapCommC Fc 0 p = 0 := by simp [roughLapCommC]
    rw [hz, norm_zero, h0, zero_mul]
  | succ m ih =>
    intro s p S
    rw [roughLapCommC_succ]
    have hsplit :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + (m + 1))
            (iteratedCovGrad (I := I) g₀ 0 s (m + 1) S) -
            iteratedCovGrad (I := I) g₀ 0 s (m + 1)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) =
          pointwiseTensorCurv (I := I) (M := M) g₀ (s + m)
              (iteratedCovGrad (I := I) g₀ 0 s m S) +
            covGrad (I := I) (M := M) g₀ 0 (s + m)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + m)
                  (iteratedCovGrad (I := I) g₀ 0 s m S) -
                iteratedCovGrad (I := I) g₀ 0 s m
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)) := by
      rw [iteratedCovGrad_succ (I := I) (M := M) g₀ 0 s m S,
        iteratedCovGrad_succ (I := I) (M := M) g₀ 0 s m
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)]
      change DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + m + 1)
            (covGrad (I := I) (M := M) g₀ 0 (s + m)
              (iteratedCovGrad (I := I) g₀ 0 s m S)) -
          covGrad (I := I) (M := M) g₀ 0 (s + m)
            (iteratedCovGrad (I := I) g₀ 0 s m
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)) =
        pointwiseTensorCurv (I := I) (M := M) g₀ (s + m)
            (iteratedCovGrad (I := I) g₀ 0 s m S) +
          covGrad (I := I) (M := M) g₀ 0 (s + m)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + m)
                (iteratedCovGrad (I := I) g₀ 0 s m S) -
              iteratedCovGrad (I := I) g₀ 0 s m
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S))
      rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g₀ (s + m)
          (iteratedCovGrad (I := I) g₀ 0 s m S),
        covGrad_sub (I := I) (M := M) g₀ 0 (s + m)]
      abel
    set comm_m : SmoothCcTensor g₀ 0 (s + m) :=
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + m)
          (iteratedCovGrad (I := I) g₀ 0 s m S) -
        iteratedCovGrad (I := I) g₀ 0 s m
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) with hcomm_m
    set gradm : SmoothCcTensor g₀ 0 (s + m) := iteratedCovGrad (I := I) g₀ 0 s m S
      with hgradm
    set fullSum : ℝ := ∑ a ∈ Finset.range (m + 1 + p + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ with hfullSum
    have hfullSum_nn : 0 ≤ fullSum :=
      Finset.sum_nonneg (fun a _ => norm_nonneg _)
    rw [hsplit, iteratedCovGrad_add (I := I) (M := M) g₀ 0 (s + (m + 1)) p]
    refine le_trans (norm_add_le _ _) ?_
    have harm1 :
        ‖iteratedCovGrad (I := I) g₀ 0 (s + (m + 1)) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + m) gradm)‖ ≤
          Fc p * fullSum := by
      have hKb := hcurv (s + m) p gradm
      have hreindex : ∀ a, ‖iteratedCovGrad (I := I) g₀ 0 (s + m) a gradm‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s (m + a) S‖ := by
        intro a
        rw [hgradm, iteratedCovGrad_comp_norm (I := I) (M := M) g₀ s m a S]
      rw [Finset.sum_congr rfl (fun a _ => hreindex a)] at hKb
      have hsub : ∑ a ∈ Finset.range (p + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 s (m + a) S‖ ≤ fullSum := by
        rw [hfullSum]
        have hIco : ∑ a ∈ Finset.range (p + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 s (m + a) S‖ =
            ∑ b ∈ Finset.Ico m (m + (p + 2)),
              ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := by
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
      calc ‖iteratedCovGrad (I := I) g₀ 0 (s + (m + 1)) p
              (pointwiseTensorCurv (I := I) (M := M) g₀ (s + m) gradm)‖
          ≤ Fc p * ∑ a ∈ Finset.range (p + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 s (m + a) S‖ := hKb
        _ ≤ Fc p * fullSum := mul_le_mul_of_nonneg_left hsub (hFc p)
    have harm2 :
        ‖iteratedCovGrad (I := I) g₀ 0 (s + (m + 1)) p
            (covGrad (I := I) (M := M) g₀ 0 (s + m) comm_m)‖ ≤
          roughLapCommC Fc m (p + 1) * fullSum := by
      have hcomp :
          ‖iteratedCovGrad (I := I) g₀ 0 (s + (m + 1)) p
              (covGrad (I := I) (M := M) g₀ 0 (s + m) comm_m)‖ =
            ‖iteratedCovGrad (I := I) g₀ 0 (s + m) (p + 1) comm_m‖ := by
        have h := iteratedCovGrad_comp_norm (I := I) (M := M) g₀ (s + m) 1 p comm_m
        rw [Nat.add_comm 1 p] at h
        exact h
      rw [hcomp]
      have hCmb := ih s (p + 1) S
      rw [← hcomm_m] at hCmb
      have hsum_eq : ∑ a ∈ Finset.range (m + (p + 1) + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ = fullSum := by
        rw [hfullSum, show m + (p + 1) + 1 = m + 1 + p + 1 from by omega]
      rw [hsum_eq] at hCmb
      exact hCmb
    have hfinal : Fc p * fullSum + roughLapCommC Fc m (p + 1) * fullSum =
        (Fc p + roughLapCommC Fc m (p + 1)) * fullSum := by ring
    calc ‖iteratedCovGrad (I := I) g₀ 0 (s + (m + 1)) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ (s + m) gradm)‖ +
          ‖iteratedCovGrad (I := I) g₀ 0 (s + (m + 1)) p
            (covGrad (I := I) (M := M) g₀ 0 (s + m) comm_m)‖
        ≤ Fc p * fullSum + roughLapCommC Fc m (p + 1) * fullSum := add_le_add harm1 harm2
      _ = (Fc p + roughLapCommC Fc m (p + 1)) * fullSum := hfinal

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem roughLapComm_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (m : ℕ) :
    ∀ s : ℕ, ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g₀ 0 s),
        ‖iteratedCovGrad (I := I) g₀ 0 (s + m) p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + m)
                (iteratedCovGrad (I := I) g₀ 0 s m S) -
              iteratedCovGrad (I := I) g₀ 0 s m
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S))‖ ≤
          Cfun p * ∑ a ∈ Finset.range (m + p + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
  intro s
  exact ⟨fun p => roughLapCommC Fc m p,
    fun p => roughLapCommC_nonneg hFc m p,
    fun p S => roughLapComm_const (I := I) (M := M) g₀ Fc hFc hcurv m s p S⟩

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLapIter_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (a s : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ ≤
      rawLapIterC Fc (Module.finrank ℝ E) a *
        ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := by
  unfold rawLapIterC
  have hK_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hCfun_nn : 0 ≤ roughLapCommC Fc a 0 := roughLapCommC_nonneg hFc a 0
  set FULL : ℝ := ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ with hFULL
  have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun b _ => norm_nonneg _)
  have hlap_second :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S)‖ ≤
        (Module.finrank ℝ E : ℝ) * ‖iteratedCovGrad (I := I) g₀ 0 s (a + 2) S‖ := by
    have hgen := rawLap_le_secGrad_dim (I := I) (M := M) g₀ (s + a)
      (iteratedCovGrad (I := I) g₀ 0 s a S)
    have hcomp :
        ‖covGrad (I := I) (M := M) g₀ 0 (s + a + 1)
            (covGrad (I := I) (M := M) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S))‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s (a + 2) S‖ := by
      have h := iteratedCovGrad_comp_norm (I := I) (M := M) g₀ s a 2 S
      have heq :
          iteratedCovGrad (I := I) g₀ 0 (s + a) 2 (iteratedCovGrad (I := I) g₀ 0 s a S) =
            covGrad (I := I) (M := M) g₀ 0 (s + a + 1)
              (covGrad (I := I) (M := M) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S)) :=
        rfl
      rw [heq] at h
      rw [h]
    rw [hcomp] at hgen
    exact hgen
  have hcomm :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S) -
          iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ ≤
        roughLapCommC Fc a 0 *
          ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := by
    have h := roughLapComm_const (I := I) (M := M) g₀ Fc hFc hcurv a s 0 S
    simpa only [iteratedCovGrad_zero, Nat.add_zero] using h
  have htri :
      ‖iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ ≤
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S)‖ +
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S) -
            iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ := by
    have := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S))
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S) -
        iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S))
    simpa using this
  have hsecond_le : ‖iteratedCovGrad (I := I) g₀ 0 s (a + 2) S‖ ≤ FULL := by
    rw [hFULL]
    refine Finset.single_le_sum (f := fun b => ‖iteratedCovGrad (I := I) g₀ 0 s b S‖)
      (fun b _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hsub_le : ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ ≤ FULL := by
    rw [hFULL]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
    intro b hb; rw [Finset.mem_range] at hb ⊢; omega
  calc ‖iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖
      ≤ ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S)‖ +
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + a) (iteratedCovGrad (I := I) g₀ 0 s a S) -
            iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ := htri
    _ ≤ (Module.finrank ℝ E : ℝ) * ‖iteratedCovGrad (I := I) g₀ 0 s (a + 2) S‖ +
          roughLapCommC Fc a 0 *
            ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ :=
        add_le_add hlap_second hcomm
    _ ≤ (Module.finrank ℝ E : ℝ) * FULL + roughLapCommC Fc a 0 * FULL :=
        add_le_add (mul_le_mul_of_nonneg_left hsecond_le hK_nn)
          (mul_le_mul_of_nonneg_left hsub_le hCfun_nn)
    _ = ((Module.finrank ℝ E : ℝ) + roughLapCommC Fc a 0) * FULL := by ring

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLapIter_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (a : ℕ) :
    ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ‖iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ ≤
          C * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := by
  intro s
  exact ⟨rawLapIterC Fc (Module.finrank ℝ E) a,
    rawLapIterC_nonneg hFc a,
    fun S => rawConnLapIter_const (I := I) (M := M) g₀ Fc hFc hcurv a s S⟩

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem baseAddLower_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) (u : SmoothCcTensor g₀ 0 s) :
    ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k)
        (iteratedCovGrad (I := I) g₀ 0 s k u)‖ ^ 2 ≤
      ‖iteratedCovGrad (I := I) g₀ 0 s k
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2
      + baseLowerC Fc (Module.finrank ℝ E) k * (∑ a ∈ Finset.range (k + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  classical
  rcases k with _ | j
  · have hD0 :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 0)
            (iteratedCovGrad (I := I) g₀ 0 s 0 u) =
          iteratedCovGrad (I := I) g₀ 0 s 0
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u) := by
      simp only [iteratedCovGrad_zero, Nat.add_zero]
    rw [hD0]
    exact le_add_of_nonneg_right (mul_nonneg (baseLowerC_nonneg hFc _) (sq_nonneg _))
  · unfold baseLowerC
    simp only [Nat.add_sub_cancel]
    have hCfun := fun (p : ℕ) (v : SmoothCcTensor g₀ 0 s) =>
      roughLapComm_const (I := I) (M := M) g₀ Fc hFc hcurv (j + 1) s p v
    have hCrc := fun (v : SmoothCcTensor g₀ 0 s) =>
      rawConnLapIter_const (I := I) (M := M) g₀ Fc hFc hcurv j s v
    have hC0_nn : 0 ≤ roughLapCommC Fc (j + 1) 0 := roughLapCommC_nonneg hFc (j + 1) 0
    have hC1_nn : 0 ≤ roughLapCommC Fc (j + 1) 1 := roughLapCommC_nonneg hFc (j + 1) 1
    have hCrc_nn : 0 ≤ rawLapIterC Fc (Module.finrank ℝ E) j := rawLapIterC_nonneg hFc j
    have hdimR_nn : (0 : ℝ) ≤ Real.sqrt (Module.finrank ℝ E : ℝ) := Real.sqrt_nonneg _
    set SUM : ℝ := ∑ a ∈ Finset.range (j + 1 + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ with hSUM
    have hSUM_nn : (0 : ℝ) ≤ SUM := Finset.sum_nonneg (fun a _ => norm_nonneg _)
    set B :=
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + (j + 1))
        (iteratedCovGrad (I := I) g₀ 0 s (j + 1) u) with hB_def
    set A :=
      iteratedCovGrad (I := I) g₀ 0 s (j + 1)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u) with hA_def
    set D := B - A with hD_def
    have hBAD : B = A + D := by rw [hD_def]; abel
    have hnorm_add :
        ‖B‖ ^ 2 = ‖A‖ ^ 2 + 2 * (⟪A, D⟫_ℝ : ℝ) + ‖D‖ ^ 2 := by
      rw [hBAD, ← SmoothCcTensor.norm_toL2 (A + D), map_add,
        @norm_add_sq_real _ _ _ (SmoothCcTensor.toL2 A) (SmoothCcTensor.toL2 D),
        SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2,
        SmoothCcTensor.inner_toL2]
    have hDnorm : ‖D‖ ≤ roughLapCommC Fc (j + 1) 0 * SUM := by
      have h := hCfun 0 u
      simp only [iteratedCovGrad_zero, Nat.add_zero] at h
      dsimp only [D, B, A]
      refine le_trans h ?_
      refine mul_le_mul_of_nonneg_left ?_ hC0_nn
      rw [hSUM]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
      intro b hb; rw [Finset.mem_range] at hb ⊢; omega
    have hgradDnorm :
        ‖covGrad (I := I) (M := M) g₀ 0 (s + (j + 1)) D‖ ≤
          roughLapCommC Fc (j + 1) 1 * SUM := by
      have h := hCfun 1 u
      have hcovD :
          ‖covGrad (I := I) (M := M) g₀ 0 (s + (j + 1)) D‖ =
            ‖iteratedCovGrad (I := I) g₀ 0 (s + (j + 1)) 1
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + (j + 1))
                  (iteratedCovGrad (I := I) g₀ 0 s (j + 1) u) -
                iteratedCovGrad (I := I) g₀ 0 s (j + 1)
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ := by
        dsimp only [D, B, A]
        simp only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
      rw [hcovD]
      have hrange : ∑ a ∈ Finset.range (j + 1 + 1 + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 s a u‖ = SUM := by
        rw [hSUM, show j + 1 + 1 + 1 = j + 1 + 2 from by omega]
      rw [hrange] at h
      exact h
    set T : SmoothCcTensor g₀ 0 (s + j) :=
      iteratedCovGrad (I := I) g₀ 0 s j (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u) with hT_def
    have hA_covGrad : A = covGrad (I := I) (M := M) g₀ 0 (s + j) T := by
      rw [hA_def, hT_def, iteratedCovGrad_succ]
    have hTnorm : ‖T‖ ≤ rawLapIterC Fc (Module.finrank ℝ E) j * SUM := by
      have h := hCrc u
      rw [hT_def]
      refine le_trans h ?_
      refine mul_le_mul_of_nonneg_left ?_ hCrc_nn
      rw [hSUM, show j + 3 = j + 1 + 2 from by omega]
    have hcovDivD :
        ‖covDivergence (I := I) (M := M) g₀ (s + j) D‖ ≤
          Real.sqrt (Module.finrank ℝ E : ℝ) * (roughLapCommC Fc (j + 1) 1 * SUM) := by
      have hp1 := covDivergence_l2Norm_le_covGrad_local (I := I) (M := M) g₀ (s + j) D
      refine le_trans hp1 ?_
      exact mul_le_mul_of_nonneg_left hgradDnorm hdimR_nn
    have hIBP :
        (⟪A, D⟫_ℝ : ℝ) =
          - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + j) T.toFun
              (covDivergence (I := I) (M := M) g₀ (s + j) D).toFun := by
      rw [SmoothCcTensor.inner_def A D, hA_covGrad]
      exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
        (I := I) (M := M) g₀ (s + j) T D
    have hcross_abs : |(⟪A, D⟫_ℝ : ℝ)| ≤
        (rawLapIterC Fc (Module.finrank ℝ E) j * SUM) *
          (Real.sqrt (Module.finrank ℝ E : ℝ) * (roughLapCommC Fc (j + 1) 1 * SUM)) := by
      rw [hIBP, abs_neg]
      have habs_inner :
          |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + j) T.toFun
              (covDivergence (I := I) (M := M) g₀ (s + j) D).toFun| ≤
            ‖T‖ * ‖covDivergence (I := I) (M := M) g₀ (s + j) D‖ := by
        rw [show Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + j) T.toFun
              (covDivergence (I := I) (M := M) g₀ (s + j) D).toFun =
            (⟪T, covDivergence (I := I) (M := M) g₀ (s + j) D⟫_ℝ : ℝ) from
          (SmoothCcTensor.inner_def T (covDivergence (I := I) (M := M) g₀ (s + j) D)).symm]
        exact abs_real_inner_le_norm T (covDivergence (I := I) (M := M) g₀ (s + j) D)
      refine le_trans habs_inner ?_
      exact mul_le_mul hTnorm hcovDivD (norm_nonneg _)
        (mul_nonneg hCrc_nn hSUM_nn)
    have hDnorm_sq : ‖D‖ ^ 2 ≤ roughLapCommC Fc (j + 1) 0 ^ 2 * SUM ^ 2 := by
      have h1 : ‖D‖ ^ 2 ≤ (roughLapCommC Fc (j + 1) 0 * SUM) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hDnorm 2
      calc ‖D‖ ^ 2 ≤ (roughLapCommC Fc (j + 1) 0 * SUM) ^ 2 := h1
        _ = roughLapCommC Fc (j + 1) 0 ^ 2 * SUM ^ 2 := by ring
    rw [show ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + (j + 1))
          (iteratedCovGrad (I := I) g₀ 0 s (j + 1) u)‖ ^ 2 = ‖B‖ ^ 2 from rfl,
      show ‖iteratedCovGrad (I := I) g₀ 0 s (j + 1)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2 = ‖A‖ ^ 2 from rfl,
      hnorm_add]
    have hcross_le : 2 * (⟪A, D⟫_ℝ : ℝ) ≤
        2 * ((rawLapIterC Fc (Module.finrank ℝ E) j * SUM) *
          (Real.sqrt (Module.finrank ℝ E : ℝ) * (roughLapCommC Fc (j + 1) 1 * SUM))) := by
      exact mul_le_mul_of_nonneg_left (abs_le.mp hcross_abs).2 zero_le_two
    have hcross_le' : 2 * (⟪A, D⟫_ℝ : ℝ) ≤
        2 * ((rawLapIterC Fc (Module.finrank ℝ E) j * SUM) *
          ((Real.sqrt (Module.finrank ℝ E : ℝ) * roughLapCommC Fc (j + 1) 1) * SUM)) := by
      simpa only [mul_assoc] using hcross_le
    exact baseAddLower_tail
      (‖A‖ ^ 2) ((⟪A, D⟫_ℝ : ℝ)) (‖D‖ ^ 2) SUM
      (rawLapIterC Fc (Module.finrank ℝ E) j)
      (Real.sqrt (Module.finrank ℝ E : ℝ) * roughLapCommC Fc (j + 1) 1)
      (roughLapCommC Fc (j + 1) 0 ^ 2)
      hcross_le' hDnorm_sq

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem baseAddLower_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothCcTensor g₀ 0 s),
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + k)
          (iteratedCovGrad (I := I) g₀ 0 s k u)‖ ^ 2 ≤
        ‖iteratedCovGrad (I := I) g₀ 0 s k
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u)‖ ^ 2
        + C * (∑ a ∈ Finset.range (k + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  exact ⟨baseLowerC Fc (Module.finrank ℝ E) k,
    baseLowerC_nonneg hFc k,
    fun u => baseAddLower_const (I := I) (M := M) g₀ Fc hFc hcurv s k u⟩

omit [BoundarylessManifold I M] in
theorem bochnerStep_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) (u : SmoothCcTensor g₀ 0 s) :
    ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 ≤
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2
      + bochnerStepC Fc (Module.finrank ℝ E) k * (∑ a ∈ Finset.range (k + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  unfold bochnerStepC
  exact bochner_step_uniform (I := I) (M := M) g₀ s k Fc hFc hcurv
    (baseLowerC Fc (Module.finrank ℝ E) k)
    (fun v => baseAddLower_const (I := I) (M := M) g₀ Fc hFc hcurv s k v) u

omit [BoundarylessManifold I M] in
theorem bochner_step_hcurv
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothCcTensor g₀ 0 s),
      ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s (k + 2) u)‖ ^ 2 ≤
        ‖SmoothCcTensor.toL2 (iteratedCovGrad (I := I) g₀ 0 s k
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s u))‖ ^ 2
        + C * (∑ a ∈ Finset.range (k + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 s a u‖) ^ 2 := by
  exact ⟨bochnerStepC Fc (Module.finrank ℝ E) k,
    bochnerStepC_nonneg hFc k,
    fun u => bochnerStep_const (I := I) (M := M) g₀ Fc hFc hcurv s k u⟩

private theorem elliptic_engine_first_scalar_close
    {top lap self : ℝ}
    (hdir : top ^ 2 ≤ lap * self) (hlap : 0 ≤ lap) (hself : 0 ≤ self) :
    top ≤ self + lap := by
  refine le_of_sq_le_sq ?_ (add_nonneg hself hlap)
  nlinarith only [hdir, sq_nonneg self, sq_nonneg lap, mul_nonneg hlap hself]

private theorem elliptic_engine_step_scalar_close
    {top term lower C K count L : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hterm : 0 ≤ term) (hlower : 0 ≤ lower)
    (hstep : top ^ 2 ≤ term ^ 2 + K * lower ^ 2)
    (hterm_le : term ≤ C * L) (hlower_le : lower ≤ count * (C * L)) :
    top ≤ C * Real.sqrt (1 + K * count ^ 2) * L := by
  have hpos : 0 ≤ 1 + K * count ^ 2 :=
    add_nonneg zero_le_one (mul_nonneg hK (sq_nonneg count))
  have hsq : top ^ 2 ≤ (C * L) ^ 2 + K * (count * (C * L)) ^ 2 :=
    le_trans hstep
      (add_le_add (pow_le_pow_left₀ hterm hterm_le 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlower hlower_le 2) hK))
  have heq : (C * Real.sqrt (1 + K * count ^ 2) * L) ^ 2 =
      (C * L) ^ 2 + K * (count * (C * L)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt hpos]
    ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hL)
  rw [heq]
  exact hsq

omit [BoundarylessManifold I M] in
private theorem elliptic_engine_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s : ℕ) :
    ∀ (J a : ℕ), a ≤ J → ∀ S : SmoothCcTensor g₀ 0 s,
      ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤
        ellipticEngC Fc (Module.finrank ℝ E) J * ∑ i ∈ Finset.range ((a + 1) / 2 + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ := by
  intro J
  induction J with
  | zero =>
    intro a ha S
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    have hc : ellipticEngC Fc (Module.finrank ℝ E) 0 = 1 := by unfold ellipticEngC; rfl
    rw [iteratedCovGrad_zero, hc, one_mul]
    exact Finset.single_le_sum (a := 0)
      (fun i _ => norm_nonneg (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))
      (by rw [Finset.mem_range]; omega)
  | succ J ih =>
    have hCtop : ∀ S : SmoothCcTensor g₀ 0 s,
        ‖iteratedCovGrad (I := I) g₀ 0 s (J + 1) S‖ ≤
          ellipticEngC Fc (Module.finrank ℝ E) J *
              ellipticTopC Fc (Module.finrank ℝ E) J *
            ∑ i ∈ Finset.range ((J + 1 + 1) / 2 + 1),
              ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ := by
      rcases J with _ | J'
      · intro S
        have hdir :
            ‖iteratedCovGrad (I := I) g₀ 0 s 1 S‖ ^ 2 ≤
              ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ * ‖S‖ := by
          have h := covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor (I := I) (M := M) g₀ s S
          rw [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g₀
              (covGrad (I := I) (M := M) g₀ 0 s S),
            tensorL2Norm_toFun_eq_norm (I := I) (M := M) g₀
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S),
            tensorL2Norm_toFun_eq_norm (I := I) (M := M) g₀ S] at h
          exact h
        have hsum :
            ∑ i ∈ Finset.range ((0 + 1 + 1) / 2 + 1),
                ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ =
              ‖S‖ + ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S‖ := by
          have hidx : (0 + 1 + 1) / 2 + 1 = 2 := by norm_num
          rw [hidx, Finset.sum_range_succ, Finset.sum_range_one, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero,
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_one]
        have hc : ellipticEngC Fc (Module.finrank ℝ E) 0 *
            ellipticTopC Fc (Module.finrank ℝ E) 0 = 1 := by
          unfold ellipticEngC ellipticTopC
          norm_num
        rw [hc, one_mul, hsum]
        exact elliptic_engine_first_scalar_close hdir
          (norm_nonneg _) (norm_nonneg _)
      · intro S
        have hCJ_nn : (0 : ℝ) ≤ ellipticEngC Fc (Module.finrank ℝ E) (J' + 1) :=
          ellipticEngC_nonneg Fc (Module.finrank ℝ E) (J' + 1)
        have hCb_nn : (0 : ℝ) ≤ bochnerStepC Fc (Module.finrank ℝ E) J' :=
          bochnerStepC_nonneg hFc J'
        have htop_eq : ellipticTopC Fc (Module.finrank ℝ E) (J' + 1) =
            Real.sqrt (1 + bochnerStepC Fc (Module.finrank ℝ E) J' * ((J' + 2 : ℕ) : ℝ) ^ 2) := by
          unfold ellipticTopC
          have h1 : J' + 1 - 1 = J' := by omega
          have h2 : J' + 1 + 1 = J' + 2 := by omega
          rw [ite_eq_right (by omega : ¬ (J' + 1 = 0)), h1, h2]
        rw [htop_eq]
        set L : ℝ := ∑ i ∈ Finset.range ((J' + 1 + 1 + 1) / 2 + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ with hL
        have hL_nn : 0 ≤ L := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        have hterm1 :
            ‖iteratedCovGrad (I := I) g₀ 0 s J'
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ ≤
              ellipticEngC Fc (Module.finrank ℝ E) (J' + 1) * L := by
          refine le_trans (ih J' (by omega) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)) ?_
          refine mul_le_mul_of_nonneg_left ?_ hCJ_nn
          calc ∑ i ∈ Finset.range ((J' + 1) / 2 + 1),
                  ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i
                    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖
              = ∑ i ∈ Finset.range ((J' + 1) / 2 + 1),
                  ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S‖ :=
                Finset.sum_congr rfl
                  (fun i _ => by rw [rawIter_lap_reindex (I := I) (M := M) g₀ s i S])
            _ ≤ L := by
                rw [hL]
                exact lap_shift_le (I := I) (M := M) g₀ s ((J' + 1) / 2 + 1)
                  ((J' + 1 + 1 + 1) / 2 + 1) (by omega) S
        have hterm2 :
            ∑ a' ∈ Finset.range (J' + 2), ‖iteratedCovGrad (I := I) g₀ 0 s a' S‖ ≤
              ((J' + 2 : ℕ) : ℝ) * (ellipticEngC Fc (Module.finrank ℝ E) (J' + 1) * L) := by
          have hbound_each : ∀ a' ∈ Finset.range (J' + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 s a' S‖ ≤
                ellipticEngC Fc (Module.finrank ℝ E) (J' + 1) * L := by
            intro a' ha'
            rw [Finset.mem_range] at ha'
            refine le_trans (ih a' (by omega) S) ?_
            refine mul_le_mul_of_nonneg_left ?_ hCJ_nn
            rw [hL]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun i _ _ => norm_nonneg _)
          calc ∑ a' ∈ Finset.range (J' + 2), ‖iteratedCovGrad (I := I) g₀ 0 s a' S‖
              ≤ ∑ _a' ∈ Finset.range (J' + 2),
                  (ellipticEngC Fc (Module.finrank ℝ E) (J' + 1) * L) :=
                Finset.sum_le_sum hbound_each
            _ = ((J' + 2 : ℕ) : ℝ) *
                  (ellipticEngC Fc (Module.finrank ℝ E) (J' + 1) * L) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hstepS := bochnerStep_const (I := I) (M := M) g₀ Fc hFc hcurv s J' S
        rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2] at hstepS
        exact elliptic_engine_step_scalar_close hCJ_nn hCb_nn hL_nn
          (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          hstepS hterm1 hterm2
    intro a ha S
    rw [ellipticEngC]
    rcases Nat.lt_or_ge a (J + 1) with hlt | hge
    · refine le_trans (ih a (by omega) S) ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    · obtain rfl : a = J + 1 := by omega
      refine le_trans (hCtop S) ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

omit [BoundarylessManifold I M] in
theorem ellipticLapSum_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k j : ℕ) (hj : j ≤ 2 * k) (S : SmoothCcTensor g₀ 0 s) :
    ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
      ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * ∑ i ∈ Finset.range (k + 1),
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ := by
  refine le_trans
    (elliptic_engine_const (I := I) (M := M) g₀ Fc hFc hcurv s (2 * k) j hj S) ?_
  refine mul_le_mul_of_nonneg_left ?_
    (ellipticEngC_nonneg Fc (Module.finrank ℝ E) (2 * k))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun i _ _ => norm_nonneg _)

omit [BoundarylessManifold I M] in
theorem jetEven_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
      jetEvenC Fc (Module.finrank ℝ E) k *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ := by
  unfold jetEvenC
  have hCg_nn : (0 : ℝ) ≤ ellipticEngC Fc (Module.finrank ℝ E) (2 * k) :=
    ellipticEngC_nonneg Fc (Module.finrank ℝ E) (2 * k)
  have hCg : ∀ (j : ℕ), j ≤ 2 * k → ∀ S' : SmoothCcTensor g₀ 0 s,
      ‖iteratedCovGrad (I := I) g₀ 0 s j S'‖ ≤
        ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * ∑ i ∈ Finset.range (k + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S'‖ :=
    fun j hj S' => ellipticLapSum_const (I := I) (M := M) g₀ Fc hFc hcurv s k j hj S'
  set Nspec : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ with hNspec
  have hNspec_nn : 0 ≤ Nspec := norm_nonneg _
  have hlap_le : ∀ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ ≤ Nspec := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← SmoothCcTensor.norm_toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S), hNspec]
    refine le_trans (TensorHilbert.CovariantJet.rawIter_even (I := I) (M := M) g₀ s i S) ?_
    exact TensorHilbert.CovariantJet.ccToHs_norm_mono (I := I) (M := M) g₀ s
      (by exact_mod_cast (show (2 * i : ℕ) ≤ 2 * k by omega)) S
  have hlapsum : ∑ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ ≤ ((k : ℝ) + 1) * Nspec := by
    calc ∑ i ∈ Finset.range (k + 1), ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖
        ≤ ∑ _i ∈ Finset.range (k + 1), Nspec := Finset.sum_le_sum hlap_le
      _ = ((k + 1 : ℕ) : ℝ) * Nspec := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((k : ℝ) + 1) * Nspec := by push_cast; ring
  have hjet_le : ∀ j ∈ Finset.range (2 * k + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
        ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * (((k : ℝ) + 1) * Nspec) := by
    intro j hj
    have hj2k : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact le_trans (hCg j hj2k S) (mul_le_mul_of_nonneg_left hlapsum hCg_nn)
  calc ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖
      ≤ ∑ _j ∈ Finset.range (2 * k + 1),
          ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * (((k : ℝ) + 1) * Nspec) :=
        Finset.sum_le_sum hjet_le
    _ = ((2 * k + 1 : ℕ) : ℝ) * (ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * ((k : ℝ) + 1)) * Nspec := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem iterRawLap_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (i : ℕ) :
    ∀ (s p : ℕ) (S : SmoothCcTensor g₀ 0 s),
      ‖iteratedCovGrad (I := I) g₀ 0 s p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        iterRawLapC Fc (Module.finrank ℝ E) i p * ∑ b ∈ Finset.range (2 * i + p + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := by
  classical
  induction i with
  | zero =>
    intro s p S
    rw [iterRawLapC, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, one_mul]
    refine Finset.single_le_sum (f := fun b => ‖iteratedCovGrad (I := I) g₀ 0 s b S‖)
      (fun b _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  | succ i ih =>
    intro s p S
    rw [iterRawLapC]
    have hcoef_nn : ∀ a, (0 : ℝ) ≤ rawLapIterC Fc (Module.finrank ℝ E) a :=
      fun a => rawLapIterC_nonneg hFc a
    have hcoef_bound : ∀ (a : ℕ) (S' : SmoothCcTensor g₀ 0 s),
        ‖iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S')‖ ≤
          rawLapIterC Fc (Module.finrank ℝ E) a * ∑ b ∈ Finset.range (a + 3),
            ‖iteratedCovGrad (I := I) g₀ 0 s b S'‖ :=
      fun a S' => rawConnLapIter_const (I := I) (M := M) g₀ Fc hFc hcurv a s S'
    have hCfun_nn : ∀ q, (0 : ℝ) ≤ iterRawLapC Fc (Module.finrank ℝ E) i q :=
      fun q => iterRawLapC_nonneg hFc i q
    set FULL : ℝ := ∑ b ∈ Finset.range (2 * (i + 1) + p + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ with hFULL
    have hpeel :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S =
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) :=
      (rawIter_lap_reindex (I := I) (M := M) g₀ s i S).symm
    rw [hpeel]
    have hih := ih s p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)
    have hinner :
        ∑ a ∈ Finset.range (2 * i + p + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ ≤
          (∑ a ∈ Finset.range (2 * i + p + 1),
            rawLapIterC Fc (Module.finrank ℝ E) a) * FULL := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun a ha => ?_)
      have hsub : ∑ b ∈ Finset.range (a + 3),
          ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ ≤ FULL := by
        rw [hFULL]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
        intro b hb
        rw [Finset.mem_range] at ha hb ⊢
        omega
      calc ‖iteratedCovGrad (I := I) g₀ 0 s a
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖
          ≤ rawLapIterC Fc (Module.finrank ℝ E) a * ∑ b ∈ Finset.range (a + 3),
              ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := hcoef_bound a S
        _ ≤ rawLapIterC Fc (Module.finrank ℝ E) a * FULL :=
            mul_le_mul_of_nonneg_left hsub (hcoef_nn a)
    calc ‖iteratedCovGrad (I := I) g₀ 0 s p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S))‖
        ≤ iterRawLapC Fc (Module.finrank ℝ E) i p * ∑ a ∈ Finset.range (2 * i + p + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)‖ := hih
      _ ≤ iterRawLapC Fc (Module.finrank ℝ E) i p *
            ((∑ a ∈ Finset.range (2 * i + p + 1),
              rawLapIterC Fc (Module.finrank ℝ E) a) * FULL) :=
          mul_le_mul_of_nonneg_left hinner (hCfun_nn p)
      _ = (iterRawLapC Fc (Module.finrank ℝ E) i p * ∑ a ∈ Finset.range (2 * i + p + 1),
            rawLapIterC Fc (Module.finrank ℝ E) a) * FULL := by ring

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem iterRawLap_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (i : ℕ) :
    ∀ s : ℕ, ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g₀ 0 s),
        ‖iteratedCovGrad (I := I) g₀ 0 s p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
          Cfun p * ∑ b ∈ Finset.range (2 * i + p + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := by
  intro s
  exact ⟨fun p => iterRawLapC Fc (Module.finrank ℝ E) i p,
    fun p => iterRawLapC_nonneg hFc i p,
    fun p S => iterRawLap_const (I := I) (M := M) g₀ Fc hFc hcurv i s p S⟩

omit [BoundarylessManifold I M] in
theorem modeLeJet_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s j : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
      (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m) ^ j *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2 ≤
      modeJetC Fc (Module.finrank ℝ E) j *
        (∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by
  classical
  unfold modeJetC
  have hsum_nn : 0 ≤
      ∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hj : j = 2 * i := by omega
    have hd : j / 2 = i := by omega
    have hm : j % 2 = 0 := by omega
    rw [hd, hm]
    have hCfun_nn : (0 : ℝ) ≤ iterRawLapC Fc (Module.finrank ℝ E) i 0 :=
      iterRawLapC_nonneg hFc i 0
    have htsum :
        ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
          (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ j *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 S) m) ^ 2 =
          ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 := by
      rw [TensorHilbert.CovariantJet.rawIter_tsum (I := I) (M := M) g₀ s i S, hj]
    rw [htsum]
    have hnorm_le : ‖SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        iterRawLapC Fc (Module.finrank ℝ E) i 0 *
          ∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
      have h := iterRawLap_const (I := I) (M := M) g₀ Fc hFc hcurv i s 0 S
      rw [iteratedCovGrad_zero (I := I) g₀ 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)] at h
      rw [SmoothCcTensor.norm_toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)]
      have hrange : 2 * i + 0 + 1 = j + 1 := by omega
      rw [hrange] at h
      exact h
    have hnn : 0 ≤ ‖SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ := norm_nonneg _
    calc ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2
        ≤ (iterRawLapC Fc (Module.finrank ℝ E) i 0 * ∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by
          exact pow_le_pow_left₀ hnn hnorm_le 2
      _ = iterRawLapC Fc (Module.finrank ℝ E) i 0 ^ 2 * (∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by ring
  · have hj : j = 2 * i + 1 := by omega
    have hd : j / 2 = i := by omega
    have hm : j % 2 = 1 := by omega
    rw [hd, hm]
    have hCfun_nn : (0 : ℝ) ≤ iterRawLapC Fc (Module.finrank ℝ E) i 1 :=
      iterRawLapC_nonneg hFc i 1
    have htsum :
        ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
          (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ j *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 S) m) ^ 2 =
          ‖covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 := by
      rw [TensorHilbert.CovariantJet.covIter_tsum (I := I) (M := M) g₀ s i S, hj]
    rw [htsum]
    have hnorm_le : ‖covGrad (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        iterRawLapC Fc (Module.finrank ℝ E) i 1 *
          ∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
      have h := iterRawLap_const (I := I) (M := M) g₀ Fc hFc hcurv i s 1 S
      have hcov : iteratedCovGrad (I := I) g₀ 0 s 1
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) =
          covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) := rfl
      rw [hcov] at h
      have hrange : 2 * i + 1 + 1 = j + 1 := by omega
      rw [hrange] at h
      exact h
    have hnn : 0 ≤ ‖covGrad (I := I) (M := M) g₀ 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ := norm_nonneg _
    calc ‖covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2
        ≤ (iterRawLapC Fc (Module.finrank ℝ E) i 1 * ∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by
          exact pow_le_pow_left₀ hnn hnorm_le 2
      _ = iterRawLapC Fc (Module.finrank ℝ E) i 1 ^ 2 * (∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by ring

omit [BoundarylessManifold I M] in
theorem modeLeJet_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g₀ 0 s,
      ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
        (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m) ^ j *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
              (SmoothCcTensor.toL2 S) m) ^ 2 ≤
        C * (∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by
  exact ⟨modeJetC Fc (Module.finrank ℝ E) j,
    modeJetC_nonneg Fc (Module.finrank ℝ E) j,
    fun S => modeLeJet_const (I := I) (M := M) g₀ Fc hFc hcurv s j S⟩

omit [BoundarylessManifold I M] in
theorem hsCovsum_uniform_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s n : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ≤
      hsCovsumC Fc (Module.finrank ℝ E) n * ∑ j ∈ Finset.range (n + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ := by
  classical
  unfold hsCovsumC
  have hC₀ := modeLeJet_const (I := I) (M := M) g₀ Fc hFc hcurv s 0 S
  have hCₙ := modeLeJet_const (I := I) (M := M) g₀ Fc hFc hcurv s n S
  have hC₀_nn : (0 : ℝ) ≤ modeJetC Fc (Module.finrank ℝ E) 0 :=
    modeJetC_nonneg Fc (Module.finrank ℝ E) 0
  have hCₙ_nn : (0 : ℝ) ≤ modeJetC Fc (Module.finrank ℝ E) n :=
    modeJetC_nonneg Fc (Module.finrank ℝ E) n
  set C₀ : ℝ := modeJetC Fc (Module.finrank ℝ E) 0 with hC₀_def
  set Cₙ : ℝ := modeJetC Fc (Module.finrank ℝ E) n with hCₙ_def
  set F : ℝ := (2 : ℝ) ^ (n - 1) with hF_def
  have hF_nn : 0 ≤ F := by rw [hF_def]; positivity
  have hcoef_nn : 0 ≤ F * (C₀ + Cₙ) :=
    mul_nonneg hF_nn (add_nonneg hC₀_nn hCₙ_nn)
  set Sall : ℝ := ∑ j ∈ Finset.range (n + 1),
    ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ with hSall_def
  have hSall_nn : 0 ≤ Sall := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set term : ℕ →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g₀ 0 s → ℝ := fun j m =>
    (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
        (I := I) (M := M) m) ^ j *
      (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
        (SmoothCcTensor.toL2 S) m) ^ 2 with hterm_def
  set mass : ℕ → ℝ := fun j => ∑' m, term j m with hmass_def
  have hterm_sum (j : ℕ) : Summable (term j) := by
    simpa only [hterm_def] using TensorHilbert.CovariantJet.summable_lambda_pow_mul_tensorL2Coeff_sq (I := I) (M := M) g₀ s j S
  have hsum₀ : ∑ a ∈ Finset.range (0 + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤ Sall := by
    rw [hSall_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    exact Finset.range_mono (by omega)
  have hsum₀_nn : 0 ≤ ∑ a ∈ Finset.range (0 + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hmass₀ : mass 0 ≤ C₀ * Sall ^ 2 := by
    have hbase := hC₀
    have hsq : (∑ a ∈ Finset.range (0 + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 ≤ Sall ^ 2 :=
      pow_le_pow_left₀ hsum₀_nn hsum₀ 2
    refine (show mass 0 ≤ C₀ * (∑ a ∈ Finset.range (0 + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 from ?_).trans ?_
    · simpa only [hmass_def, hterm_def] using hbase
    · exact mul_le_mul_of_nonneg_left hsq hC₀_nn
  have hmassₙ : mass n ≤ Cₙ * Sall ^ 2 := by
    simpa only [hmass_def, hterm_def, hSall_def] using hCₙ
  have hmass : mass 0 + mass n ≤ (C₀ + Cₙ) * Sall ^ 2 := by
    calc mass 0 + mass n ≤ C₀ * Sall ^ 2 + Cₙ * Sall ^ 2 :=
        add_le_add hmass₀ hmassₙ
      _ = (C₀ + Cₙ) * Sall ^ 2 := by ring
  have hrhs_sum : Summable (fun m => F * (term 0 m + term n m)) :=
    (hterm_sum 0).add (hterm_sum n) |>.mul_left F
  have hsq_le :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ^ 2 ≤
        F * (C₀ + Cₙ) * Sall ^ 2 := by
    rw [TensorHilbert.CovariantJet.ccToHs_norm_sq]
    calc
      ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m (n : ℝ) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2
          ≤ ∑' m, F * (term 0 m + term n m) := by
            refine Summable.tsum_le_tsum (fun m => ?_)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S).weighted_summable
              hrhs_sum
            set L : ℝ :=
              Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
                (I := I) (M := M) m with hL_def
            set c : ℝ := Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
              (SmoothCcTensor.toL2 S) m with hc_def
            have hL_nn : 0 ≤ L := tensor_lambda_nonneg (I := I) (M := M) m
            have hpow : (1 + L) ^ n ≤ F * (1 ^ n + L ^ n) := by
              rw [hF_def]
              exact add_pow_le (by norm_num) hL_nn n
            have hc_nn : 0 ≤ c ^ 2 := sq_nonneg c
            have hweight : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m (n : ℝ) =
                (1 + L) ^ n := by
              unfold Tensor.SobolevScale.tensorSobolevWeight
              rw [Real.rpow_natCast, hL_def]
            rw [hweight]
            calc (1 + L) ^ n * c ^ 2 ≤ (F * (1 ^ n + L ^ n)) * c ^ 2 :=
                mul_le_mul_of_nonneg_right hpow hc_nn
              _ = F * (term 0 m + term n m) := by
                rw [hterm_def, hL_def, hc_def]
                ring
      _ = F * (mass 0 + mass n) := by
          rw [tsum_mul_left, Summable.tsum_add (hterm_sum 0) (hterm_sum n)]
      _ ≤ F * ((C₀ + Cₙ) * Sall ^ 2) :=
          mul_le_mul_of_nonneg_left hmass hF_nn
      _ = F * (C₀ + Cₙ) * Sall ^ 2 := by ring
  have hrhs_nn : 0 ≤ Real.sqrt (F * (C₀ + Cₙ)) * Sall :=
    mul_nonneg (Real.sqrt_nonneg _) hSall_nn
  have hsqrt_sq : (Real.sqrt (F * (C₀ + Cₙ)) * Sall) ^ 2 =
      F * (C₀ + Cₙ) * Sall ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcoef_nn]
  have hnorm_nn : 0 ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ :=
    norm_nonneg _
  have hsquare : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ^ 2 ≤
      (Real.sqrt (F * (C₀ + Cₙ)) * Sall) ^ 2 := by
    rw [hsqrt_sq]
    exact hsq_le
  have hsqrt := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq hnorm_nn, Real.sqrt_sq hrhs_nn] at hsqrt
  simpa only [hSall_def] using hsqrt

omit [BoundarylessManifold I M] in
theorem hsCovsum_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g₀ 0 s,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ≤
        C * ∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ := by
  exact ⟨hsCovsumC Fc (Module.finrank ℝ E) n,
    Real.sqrt_nonneg _,
    fun S => hsCovsum_uniform_const (I := I) (M := M) g₀ Fc hFc hcurv s n S⟩

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem lapGradComm_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s i : ℕ) :
    ∀ (p : ℕ) (S : SmoothCcTensor g₀ 0 s),
      ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))‖ ≤
        lapGradCommC Fc (Module.finrank ℝ E) i p * ∑ a ∈ Finset.range (2 * i + p),
          ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
  classical
  induction i with
  | zero =>
    intro p S
    have hzero :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) 0 (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s 0 S) =
          (0 : SmoothCcTensor g₀ 0 (s + 1)) := by
      rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, sub_self]
    have hgz : iteratedCovGrad (I := I) g₀ 0 (s + 1) p (0 : SmoothCcTensor g₀ 0 (s + 1)) =
        (0 : SmoothCcTensor g₀ 0 (s + 1 + p)) := by
      have := iteratedCovGrad_sub (I := I) (M := M) g₀ 0 (s + 1) p
        (0 : SmoothCcTensor g₀ 0 (s + 1)) (0 : SmoothCcTensor g₀ 0 (s + 1))
      simpa using this
    rw [hzero, hgz, norm_zero, lapGradCommC, zero_mul]
  | succ i ih =>
    intro p S
    rw [lapGradCommC]
    have hCfun_nn : ∀ q, (0 : ℝ) ≤ lapGradCommC Fc (Module.finrank ℝ E) i q :=
      fun q => lapGradCommC_nonneg hFc i q
    have hCmaster_nn : ∀ a, (0 : ℝ) ≤ iterRawLapC Fc (Module.finrank ℝ E) i a :=
      fun a => iterRawLapC_nonneg hFc i a
    have hCmaster : ∀ (a : ℕ) (S' : SmoothCcTensor g₀ 0 s),
        ‖iteratedCovGrad (I := I) g₀ 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S')‖ ≤
          iterRawLapC Fc (Module.finrank ℝ E) i a * ∑ b ∈ Finset.range (2 * i + a + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s b S'‖ :=
      fun a S' => iterRawLap_const (I := I) (M := M) g₀ Fc hFc hcurv i s a S'
    have hcoefB_nn : ∀ q, (0 : ℝ) ≤ rawLapIterC Fc (Module.finrank ℝ E) q :=
      fun q => rawLapIterC_nonneg hFc q
    have hcoefB_bound : ∀ (q : ℕ) (W : SmoothCcTensor g₀ 0 (s + 1)),
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) q
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) W)‖ ≤
          rawLapIterC Fc (Module.finrank ℝ E) q * ∑ r ∈ Finset.range (q + 3),
            ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) r W‖ :=
      fun q W => rawConnLapIter_const (I := I) (M := M) g₀ Fc hFc hcurv q (s + 1) W
    set Di : SmoothCcTensor g₀ 0 (s + 1) :=
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
        covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)
      with hDi_def
    set FULL : ℝ := ∑ a ∈ Finset.range (2 * (i + 1) + p),
      ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ with hFULL
    have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun a _ => norm_nonneg _)
    have hrec :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) (i + 1)
              (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S) =
          pointwiseTensorCurv (I := I) (M := M) g₀ s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) +
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Di := by
      have hlapDi :
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Di =
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) (i + 1)
                (covGrad (I := I) (M := M) g₀ 0 s S) -
              DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1)
                (covGrad (I := I) (M := M) g₀ 0 s
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)) := by
        rw [hDi_def, rawTensorConnLapSmooth_sub (I := I) (M := M) g₀ 0 (s + 1)]
        rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g₀ 0 (s + 1) i
          (covGrad (I := I) (M := M) g₀ 0 s S)]
      have hcomm :
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1)
              (covGrad (I := I) (M := M) g₀ 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)) =
            covGrad (I := I) (M := M) g₀ 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S) +
              pointwiseTensorCurv (I := I) (M := M) g₀ s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) := by
        rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g₀ s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)]
        rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g₀ 0 s i S]
      rw [hlapDi, hcomm]
      abel
    rw [hrec, iteratedCovGrad_add (I := I) (M := M) g₀ 0 (s + 1) p]
    refine le_trans (norm_add_le _ _) ?_
    have htermA :
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))‖ ≤
          Fc p * (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc (Module.finrank ℝ E) i a) * FULL := by
      have hcurvT := hcurv s p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)
      have hmaster_le :
          ∑ a ∈ Finset.range (p + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 s a
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
            (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc (Module.finrank ℝ E) i a) * FULL := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun a ha => ?_)
        have hmb := hCmaster a S
        have hsub :
            ∑ b ∈ Finset.range (2 * i + a + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ ≤ FULL := by
          rw [hFULL]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
          intro b hb; rw [Finset.mem_range] at ha hb ⊢; omega
        calc ‖iteratedCovGrad (I := I) g₀ 0 s a
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖
            ≤ iterRawLapC Fc (Module.finrank ℝ E) i a * ∑ b ∈ Finset.range (2 * i + a + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 s b S‖ := hmb
          _ ≤ iterRawLapC Fc (Module.finrank ℝ E) i a * FULL :=
              mul_le_mul_of_nonneg_left hsub (hCmaster_nn a)
      calc ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
              (pointwiseTensorCurv (I := I) (M := M) g₀ s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))‖
          ≤ Fc p * ∑ a ∈ Finset.range (p + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 s a
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ := hcurvT
        _ ≤ Fc p * ((∑ a ∈ Finset.range (p + 2), iterRawLapC Fc (Module.finrank ℝ E) i a) * FULL) :=
            mul_le_mul_of_nonneg_left hmaster_le (hFc p)
        _ = Fc p * (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc (Module.finrank ℝ E) i a) * FULL := by
            ring
    have htermB :
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Di)‖ ≤
          rawLapIterC Fc (Module.finrank ℝ E) p *
            (∑ q ∈ Finset.range (p + 3), lapGradCommC Fc (Module.finrank ℝ E) i q) * FULL := by
      have hB := hcoefB_bound p Di
      have hih_le :
          ∑ q ∈ Finset.range (p + 3), ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) q Di‖ ≤
            (∑ q ∈ Finset.range (p + 3), lapGradCommC Fc (Module.finrank ℝ E) i q) * FULL := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hqb := ih q S
        rw [← hDi_def] at hqb
        have hsub :
            ∑ a ∈ Finset.range (2 * i + q),
              ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤ FULL := by
          rw [hFULL]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
          intro b hb; rw [Finset.mem_range] at hq hb ⊢; omega
        calc ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) q Di‖
            ≤ lapGradCommC Fc (Module.finrank ℝ E) i q * ∑ a ∈ Finset.range (2 * i + q),
                ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := hqb
          _ ≤ lapGradCommC Fc (Module.finrank ℝ E) i q * FULL :=
              mul_le_mul_of_nonneg_left hsub (hCfun_nn q)
      calc ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Di)‖
          ≤ rawLapIterC Fc (Module.finrank ℝ E) p * ∑ q ∈ Finset.range (p + 3),
              ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) q Di‖ := hB
        _ ≤ rawLapIterC Fc (Module.finrank ℝ E) p *
              ((∑ q ∈ Finset.range (p + 3), lapGradCommC Fc (Module.finrank ℝ E) i q) * FULL) :=
            mul_le_mul_of_nonneg_left hih_le (hcoefB_nn p)
        _ = rawLapIterC Fc (Module.finrank ℝ E) p *
              (∑ q ∈ Finset.range (p + 3), lapGradCommC Fc (Module.finrank ℝ E) i q) * FULL := by
            ring
    calc ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))‖ +
          ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Di)‖
        ≤ Fc p * (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc (Module.finrank ℝ E) i a) * FULL +
            rawLapIterC Fc (Module.finrank ℝ E) p *
              (∑ q ∈ Finset.range (p + 3), lapGradCommC Fc (Module.finrank ℝ E) i q) * FULL :=
          add_le_add htermA htermB
      _ = (Fc p * (∑ a ∈ Finset.range (p + 2), iterRawLapC Fc (Module.finrank ℝ E) i a) +
            rawLapIterC Fc (Module.finrank ℝ E) p *
              (∑ q ∈ Finset.range (p + 3), lapGradCommC Fc (Module.finrank ℝ E) i q)) * FULL := by
          ring

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem iterLapGradComm_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s i : ℕ) :
    ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g₀ 0 s),
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
                (covGrad (I := I) (M := M) g₀ 0 s S) -
              covGrad (I := I) (M := M) g₀ 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))‖ ≤
          Cfun p * ∑ a ∈ Finset.range (2 * i + p),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
  exact ⟨fun p => lapGradCommC Fc (Module.finrank ℝ E) i p,
    fun p => lapGradCommC_nonneg hFc i p,
    fun p S => lapGradComm_const (I := I) (M := M) g₀ Fc hFc hcurv s i p S⟩

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem lapCovComm_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s i : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
        covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
      lapGradCommC Fc (Module.finrank ℝ E) i 0 *
        ∑ a ∈ Finset.range (2 * i), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
  have h := lapGradComm_const (I := I) (M := M) g₀ Fc hFc hcurv s i 0 S
  simpa only [iteratedCovGrad_zero, Nat.add_zero] using h

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLapCovComm_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g₀ 0 s,
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
          covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        C * ∑ a ∈ Finset.range (2 * i), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
  exact ⟨lapGradCommC Fc (Module.finrank ℝ E) i 0,
    lapGradCommC_nonneg hFc i 0,
    fun S => lapCovComm_const (I := I) (M := M) g₀ Fc hFc hcurv s i S⟩

omit [BoundarylessManifold I M] in
theorem jetOdd_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ∑ j ∈ Finset.range (2 * k + 1 + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
      jetOddC Fc (Module.finrank ℝ E) k *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k + 1 : ℕ) : ℝ) S‖ := by
  classical
  unfold jetOddC
  have hClow_nn : (0 : ℝ) ≤ jetEvenC Fc (Module.finrank ℝ E) k := jetEvenC_nonneg Fc (Module.finrank ℝ E) k
  have hCgard_nn : (0 : ℝ) ≤ ellipticEngC Fc (Module.finrank ℝ E) (2 * k) :=
    ellipticEngC_nonneg Fc (Module.finrank ℝ E) (2 * k)
  have hCcomm_nn : ∀ i, (0 : ℝ) ≤ lapGradCommC Fc (Module.finrank ℝ E) i 0 :=
    fun i => lapGradCommC_nonneg hFc i 0
  have hClow : ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
      jetEvenC Fc (Module.finrank ℝ E) k * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ :=
    jetEven_const (I := I) (M := M) g₀ Fc hFc hcurv s k S
  have hCcomm : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
          covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        lapGradCommC Fc (Module.finrank ℝ E) i 0 *
          ∑ a ∈ Finset.range (2 * i), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
    fun i => lapCovComm_const (I := I) (M := M) g₀ Fc hFc hcurv s i S
  have hCcommsum_nn : (0 : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0 :=
    Finset.sum_nonneg (fun i _ => hCcomm_nn i)
  set Nspec : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k + 1 : ℕ) : ℝ) S‖
    with hNspec_def
  have hNspec_nn : 0 ≤ Nspec := norm_nonneg _
  have hccmono : ∀ (σ : ℕ), σ ≤ 2 * k + 1 →
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((σ : ℕ) : ℝ) S‖ ≤ Nspec := by
    intro σ hσ
    rw [hNspec_def]
    refine TensorHilbert.CovariantJet.ccToHs_norm_mono (I := I) (M := M) g₀ s ?_ S
    have : (σ : ℕ) ≤ (2 * k + 1 : ℕ) := hσ
    exact_mod_cast this
  have hlow_le : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ ≤ Nspec :=
    hccmono (2 * k) (by omega)
  have hlowsum : ∑ j ∈ Finset.range (2 * k + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤ jetEvenC Fc (Module.finrank ℝ E) k * Nspec := by
    refine le_trans hClow ?_
    exact mul_le_mul_of_nonneg_left hlow_le hClow_nn
  have hccoeff_le : ∀ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
          (covGrad (I := I) (M := M) g₀ 0 s S)‖ ≤
        (1 + lapGradCommC Fc (Module.finrank ℝ E) i 0 * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) =
          covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) +
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
                (covGrad (I := I) (M := M) g₀ 0 s S) -
              covGrad (I := I) (M := M) g₀ 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)) := by
      abel
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    have hmain : ‖covGrad (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤ Nspec := by
      refine le_trans (TensorHilbert.CovariantJet.covIter_odd (I := I) (M := M) g₀ s i S) ?_
      exact hccmono (2 * i + 1) (by omega)
    have hcomm := hCcomm i
    have hsub_le : 2 * i ≤ 2 * k + 1 := by omega
    have hsubrange : ∑ a ∈ Finset.range (2 * i),
          ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤
        ∑ a ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a S‖)
        (Finset.range_mono hsub_le) (fun a _ _ => norm_nonneg _)
    have hcommterm :
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
          lapGradCommC Fc (Module.finrank ℝ E) i 0 * jetEvenC Fc (Module.finrank ℝ E) k * Nspec := by
      calc ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S) -
              covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖
          ≤ lapGradCommC Fc (Module.finrank ℝ E) i 0 * ∑ a ∈ Finset.range (2 * i),
              ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := hcomm
        _ ≤ lapGradCommC Fc (Module.finrank ℝ E) i 0 * ∑ a ∈ Finset.range (2 * k + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
            mul_le_mul_of_nonneg_left hsubrange (hCcomm_nn i)
        _ ≤ lapGradCommC Fc (Module.finrank ℝ E) i 0 * (jetEvenC Fc (Module.finrank ℝ E) k * Nspec) :=
            mul_le_mul_of_nonneg_left hlowsum (hCcomm_nn i)
        _ = lapGradCommC Fc (Module.finrank ℝ E) i 0 * jetEvenC Fc (Module.finrank ℝ E) k * Nspec := by ring
    calc ‖covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ +
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖
        ≤ Nspec + lapGradCommC Fc (Module.finrank ℝ E) i 0 * jetEvenC Fc (Module.finrank ℝ E) k * Nspec :=
          add_le_add hmain hcommterm
      _ = (1 + lapGradCommC Fc (Module.finrank ℝ E) i 0 * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec := by ring
  have htop_le : ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖ ≤
      ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * (((k + 1 : ℕ) : ℝ) + (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0) * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec := by
    have hbridge : ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
          (covGrad (I := I) (M := M) g₀ 0 s S)‖ := by
      have h := iteratedCovGrad_comp_norm (I := I) (M := M) g₀ s 1 (2 * k) S
      have hcov : covGrad (I := I) (M := M) g₀ 0 s S =
          iteratedCovGrad (I := I) g₀ 0 s 1 S := rfl
      have horder : ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s (1 + 2 * k) S‖ :=
        TensorHilbert.CovariantJet.norm_iteratedCovGrad_eq_of_eq (I := I) (M := M) g₀ s (by omega) S
      rw [horder, ← h, hcov]
    rw [hbridge]
    have hgard' := ellipticLapSum_const (I := I) (M := M) g₀ Fc hFc hcurv (s + 1) k
      (2 * k) (le_refl _) (covGrad (I := I) (M := M) g₀ 0 s S)
    have hsumcoeff : ∑ i ∈ Finset.range (k + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
            (covGrad (I := I) (M := M) g₀ 0 s S)‖ ≤
        (((k + 1 : ℕ) : ℝ) + (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0) * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec := by
      calc ∑ i ∈ Finset.range (k + 1),
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S)‖
          ≤ ∑ i ∈ Finset.range (k + 1),
              (1 + lapGradCommC Fc (Module.finrank ℝ E) i 0 * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec :=
            Finset.sum_le_sum hccoeff_le
        _ = ∑ i ∈ Finset.range (k + 1),
              (Nspec + (lapGradCommC Fc (Module.finrank ℝ E) i 0) * (jetEvenC Fc (Module.finrank ℝ E) k * Nspec)) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = (((k + 1 : ℕ) : ℝ) + (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0) * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.sum_mul]
            ring
    calc ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
          (covGrad (I := I) (M := M) g₀ 0 s S)‖
        ≤ ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * ∑ i ∈ Finset.range (k + 1),
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S)‖ := hgard'
      _ ≤ ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * ((((k + 1 : ℕ) : ℝ) + (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0) * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec) :=
          mul_le_mul_of_nonneg_left hsumcoeff hCgard_nn
      _ = ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * (((k + 1 : ℕ) : ℝ) + (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0) * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec := by
          ring
  rw [Finset.sum_range_succ (fun j => ‖iteratedCovGrad (I := I) g₀ 0 s j S‖) (2 * k + 1)]
  calc ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ +
        ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖
      ≤ jetEvenC Fc (Module.finrank ℝ E) k * Nspec +
          ellipticEngC Fc (Module.finrank ℝ E) (2 * k) * (((k + 1 : ℕ) : ℝ) + (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0) * jetEvenC Fc (Module.finrank ℝ E) k) * Nspec :=
        add_le_add hlowsum htop_le
    _ = (jetEvenC Fc (Module.finrank ℝ E) k + ellipticEngC Fc (Module.finrank ℝ E) (2 * k) *
          (((k + 1 : ℕ) : ℝ) + (∑ i ∈ Finset.range (k + 1), lapGradCommC Fc (Module.finrank ℝ E) i 0) * jetEvenC Fc (Module.finrank ℝ E) k)) * Nspec := by ring

omit [BoundarylessManifold I M] in
theorem covsum_hs_uniform_const
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s n : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
      covsumHsC Fc (Module.finrank ℝ E) n *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ := by
  classical
  unfold covsumHsC
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : n % 2 = 0 := by omega
    have hd : n / 2 = k := by omega
    rw [ite_eq_left hm, hd]
    have hn2k : n = 2 * k := by omega
    subst hn2k
    exact jetEven_const (I := I) (M := M) g₀ Fc hFc hcurv s k S
  · have hm : ¬ (n % 2 = 0) := by omega
    have hd : n / 2 = k := by omega
    rw [ite_eq_right hm, hd]
    have hn : n = 2 * k + 1 := by omega
    subst hn
    exact jetOdd_const (I := I) (M := M) g₀ Fc hFc hcurv s k S

omit [BoundarylessManifold I M] in
theorem elliptic_lapSum_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), j ≤ 2 * k → ∀ S : SmoothCcTensor g₀ 0 s,
      ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
        C * ∑ i ∈ Finset.range (k + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S‖ := by
  refine ⟨ellipticEngC Fc (Module.finrank ℝ E) (2 * k),
    ellipticEngC_nonneg Fc (Module.finrank ℝ E) (2 * k), ?_⟩
  exact fun j hj S => ellipticLapSum_const (I := I) (M := M) g₀ Fc hFc hcurv s k j hj S

omit [BoundarylessManifold I M] in
theorem covsum_hs_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g₀ 0 s,
      ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ := by
  refine ⟨covsumHsC Fc (Module.finrank ℝ E) n, covsumHsC_nonneg hFc n, ?_⟩
  exact fun S => covsum_hs_uniform_const (I := I) (M := M) g₀ Fc hFc hcurv s n S

omit [BoundarylessManifold I M] in
theorem jetEven_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g₀ 0 s,
      ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ := by
  exact covsum_hs_uniform (I := I) (M := M) g₀ Fc hFc hcurv s (2 * k)

omit [BoundarylessManifold I M] in
theorem jetOdd_uniform
    (g₀ : SmoothRiemannianMetric I M)
    (Fc : ℕ → ℝ) (hFc : ∀ p, 0 ≤ Fc p)
    (hcurv : ∀ (r p : ℕ) (S : SmoothCcTensor g₀ 0 r),
        ‖iteratedCovGrad (I := I) g₀ 0 (r + 1) p
            (pointwiseTensorCurv (I := I) (M := M) g₀ r S)‖ ≤
          Fc p * ∑ a ∈ Finset.range (p + 2),
            ‖iteratedCovGrad (I := I) g₀ 0 r a S‖)
    (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g₀ 0 s,
      ∑ j ∈ Finset.range (2 * k + 1 + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ s ((2 * k + 1 : ℕ) : ℝ) S‖ := by
  exact covsum_hs_uniform (I := I) (M := M) g₀ Fc hFc hcurv s (2 * k + 1)

end Spectral
end Analysis
end DifferentialGeometry

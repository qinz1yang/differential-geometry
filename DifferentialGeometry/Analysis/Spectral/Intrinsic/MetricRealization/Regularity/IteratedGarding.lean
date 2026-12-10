module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Counting.Weyl
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.l2Space
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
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
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

section

noncomputable section

open scoped BigOperators RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem tsum_abs_inner_mul_le_sqrt_mul_norm
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : Summable (fun i => (w i) ^ 2)) (x : H) :
    (∑' i, (|(⟪b i, x⟫_ℝ)| * w i)) ≤ Real.sqrt (∑' i, (w i) ^ 2) * ‖x‖ := by
  have hc_summ : Summable (fun i => (⟪b i, x⟫_ℝ) ^ 2) := by
    have h := b.summable_inner_mul_inner x x
    simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using h
  have hparse : ∑' i, (⟪b i, x⟫_ℝ) ^ 2 = ‖x‖ ^ 2 := by
    have h := b.tsum_inner_mul_inner x x
    simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using h
  refine Real.tsum_le_of_sum_le (fun i => ?_) (fun s => ?_)
  · exact mul_nonneg (abs_nonneg _) (hw i)
  · have hcs : (∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)) ^ 2 ≤
        (∑ i ∈ s, |(⟪b i, x⟫_ℝ)| ^ 2) * ∑ i ∈ s, (w i) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |(⟪b i, x⟫_ℝ)|) w
    have hcs' : (∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)) ^ 2 ≤
        (∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2 := by
      refine hcs.trans ?_
      have h1 : ∑ i ∈ s, |(⟪b i, x⟫_ℝ)| ^ 2 ≤ ∑' i, (⟪b i, x⟫_ℝ) ^ 2 := by
        have hle := hc_summ.sum_le_tsum s (fun i _ => sq_nonneg (⟪b i, x⟫_ℝ))
        simpa only [sq_abs] using hle
      have h2 : ∑ i ∈ s, (w i) ^ 2 ≤ ∑' i, (w i) ^ 2 :=
        hsum.sum_le_tsum s (fun i _ => sq_nonneg (w i))
      exact mul_le_mul h1 h2 (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
        (tsum_nonneg (fun i => sq_nonneg (⟪b i, x⟫_ℝ)))
    have hnn : 0 ≤ ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hw i))
    have hsqrt : ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i) ≤
        Real.sqrt ((∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2) := by
      calc
        ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i) =
            Real.sqrt ((∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)) ^ 2) :=
          (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2) :=
          Real.sqrt_le_sqrt hcs'
    calc
      ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)
          ≤ Real.sqrt ((∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2) := hsqrt
      _ = Real.sqrt (∑' i, (w i) ^ 2) * ‖x‖ := by
        rw [Real.sqrt_mul (tsum_nonneg (fun i => sq_nonneg (⟪b i, x⟫_ℝ))),
          hparse, Real.sqrt_sq (norm_nonneg x)]
        ring

end Spectral
end Analysis
end DifferentialGeometry

end
end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace Intrinsic.MetricRealization.Regularity

open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
private lemma resolvent_pow_eq_weight
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (i.fst.val)⁻¹ ^ (2 * k + 1) =
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((2 * k + 1 : ℕ) : ℝ) := by
  rw [resolvent_eigenvalue_inv_eq_one_add_lambda (I := I) (M := M) g r s i]
  unfold Tensor.SobolevScale.tensorSobolevWeight
  rw [Real.rpow_natCast]

omit [NeZero (Module.finrank ℝ E)] in
private lemma garding_l1_sum_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ)
    {p : ℝ}
    (h_tail_summable :
      Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p)))
    {σ : ℝ} (hσ_def : σ = 2 * (2 * k + 1 : ℕ) + p)
    (T : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    (∑ i ∈ hT_fs.toFinset,
        |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1)) ≤
      Real.sqrt (∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p)) * ‖T‖ := by
  classical
  let b := Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := r) (s := s) σ
  let w : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => (i.fst.val)⁻¹ ^ (2 * k + 1) /
      Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ)
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i
    exact div_nonneg (by
      rw [resolvent_pow_eq_weight (I := I) (M := M) g r s k i]
      exact Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i _) (Real.sqrt_nonneg _)
  have hw_sq : ∀ i, w i ^ 2 = Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p) := by
    intro i
    have hsqrt_pos : 0 < Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) :=
      Real.sqrt_pos.mpr (Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ)
    have hsqrt_sq : Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) ^ 2 =
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ :=
      Real.sq_sqrt (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    have hr : (i.fst.val)⁻¹ ^ (2 * k + 1) =
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((2 * k + 1 : ℕ) : ℝ) :=
      resolvent_pow_eq_weight (I := I) (M := M) g r s k i
    have hr_sq : ((i.fst.val)⁻¹ ^ (2 * k + 1)) ^ 2 =
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
          (2 * ((2 * k + 1 : ℕ) : ℝ)) := by
      rw [hr, sq]
      rw [show (2 * ((2 * k + 1 : ℕ) : ℝ)) =
          ((2 * k + 1 : ℕ) : ℝ) + ((2 * k + 1 : ℕ) : ℝ) by ring]
      exact (Tensor.SobolevScale.TensorHs.tensorSobolevWeight_add (I := I) (M := M) i
        ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 1 : ℕ) : ℝ)).symm
    have hdiv : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
          (2 * ((2 * k + 1 : ℕ) : ℝ)) /
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ =
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p) := by
      have hne : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ ≠ 0 :=
        ne_of_gt (Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ)
      rw [div_eq_iff hne]
      rw [← Tensor.SobolevScale.TensorHs.tensorSobolevWeight_add (I := I) (M := M) i (-p) σ]
      congr 1
      rw [hσ_def]
      ring
    dsimp only [w]
    rw [div_pow, hsqrt_sq, hr_sq, hdiv]
  have hsum_w : Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
      w i ^ 2) := by
    have hcongr : (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        w i ^ 2) =
        (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p)) := funext hw_sq
    rwa [hcongr]
  have hmain := tsum_abs_inner_mul_le_sqrt_mul_norm (b := b) hw_nonneg hsum_w T
  have hprod_eq : ∀ i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      |⟪b i, T⟫_ℝ| * w i =
        |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1) := by
    intro i
    have hsqrt_pos : 0 < Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) :=
      Real.sqrt_pos.mpr (Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ)
    have hinner : ⟪b i, T⟫_ℝ =
        Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) * T.coeff i := by
      rw [← HilbertBasis.repr_apply_apply b T i]
      simpa only [b] using Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply
        (I := I) (M := M) (g := g) (r := r) (s := s) σ T i
    rw [hinner, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [w]
    rw [← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt hsqrt_pos)]
  have hprod_summ : Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
      |⟪b i, T⟫_ℝ| * w i) := by
    have hc_summ : Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        (⟪b i, T⟫_ℝ) ^ 2) := by
      have h := b.summable_inner_mul_inner T T
      simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using h
    have hdom : Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        (1 / 2) * (⟪b i, T⟫_ℝ) ^ 2 + (1 / 2) * w i ^ 2) :=
      (hc_summ.mul_left (1 / 2)).add (hsum_w.mul_left (1 / 2))
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
    · exact mul_nonneg (abs_nonneg _) (hw_nonneg i)
    · have h := two_mul_le_add_sq |⟪b i, T⟫_ℝ| (w i)
      have hx2 : |⟪b i, T⟫_ℝ| ^ 2 = (⟪b i, T⟫_ℝ) ^ 2 := sq_abs _
      have h' : 2 * (|⟪b i, T⟫_ℝ| * w i) ≤
          (⟪b i, T⟫_ℝ) ^ 2 + (w i) ^ 2 := by
        calc
          2 * (|⟪b i, T⟫_ℝ| * w i) = 2 * |⟪b i, T⟫_ℝ| * w i := by ring
          _ ≤ |⟪b i, T⟫_ℝ| ^ 2 + (w i) ^ 2 := h
          _ = (⟪b i, T⟫_ℝ) ^ 2 + (w i) ^ 2 := by rw [hx2]
      have h'' : |⟪b i, T⟫_ℝ| * w i ≤
          (1 / 2) * (⟪b i, T⟫_ℝ) ^ 2 + (1 / 2) * (w i) ^ 2 := by
        linarith [h']
      exact h''
  calc
    (∑ i ∈ hT_fs.toFinset,
        |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1))
        = ∑ i ∈ hT_fs.toFinset, |⟪b i, T⟫_ℝ| * w i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hprod_eq i]
    _ ≤ ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          |⟪b i, T⟫_ℝ| * w i :=
        hprod_summ.sum_le_tsum _ (fun i _ => mul_nonneg (abs_nonneg _) (hw_nonneg i))
    _ ≤ Real.sqrt (∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          w i ^ 2) * ‖T‖ := hmain
    _ = Real.sqrt (∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p)) * ‖T‖ := by
        rw [tsum_congr hw_sq]

theorem iteratedGardingExtensionBound_of_eigenvalueTailSummable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_tail : Reconstruction.EigenvalueTailSummable (I := I) (M := M) g r s) :
    Reconstruction.IteratedGardingExtensionBound (I := I) (M := M) g r s := by
  classical
  obtain ⟨p, hp_pos, h_tail_p⟩ := h_tail
  have h_tail_summable :
      Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p)) := by
    have h_eq :
        (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
          (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p)) =
        (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p)) := by
      funext i; rfl
    rwa [h_eq] at h_tail_p
  set Stail : ℝ :=
    ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p) with hStail_def
  have hStail_nonneg : 0 ≤ Stail :=
    tsum_nonneg (fun i => Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i (-p))
  intro k
  obtain ⟨C₀, hC₀_nn, hC₀_bound⟩ :=
    tensorHsSmoothRepr_wtwokTwoNorm_le_uniform
      (I := I) (M := M) g r s k
  refine ⟨2 * (2 * k + 1 : ℕ) + p, by positivity, C₀ * Real.sqrt Stail,
    mul_nonneg hC₀_nn (Real.sqrt_nonneg _), ?_⟩
  intro T hT_fs
  have h_mem : MemWtwokTwo (I := I) (M := M) g k
      (tensorHsSmoothRepr (I := I) (M := M) T hT_fs) :=
    tensorHsSmoothRepr_memWtwokTwo (I := I) (M := M) T hT_fs k
  have hbd := hC₀_bound T hT_fs
  have h_l1_nn : 0 ≤ ∑ i ∈ hT_fs.toFinset,
      |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have h_pow_nn : 0 ≤ (i.fst.val)⁻¹ ^ (2 * k + 1) := by
      rw [resolvent_pow_eq_weight (I := I) (M := M) g r s k i]
      exact Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i _
    exact mul_nonneg (abs_nonneg _) h_pow_nn
  have hrhs_ne_top :
      ENNReal.ofReal C₀ *
          ENNReal.ofReal (∑ i ∈ hT_fs.toFinset,
            |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top <;> exact ENNReal.ofReal_ne_top
  have htoReal :
      (wtwokTwoNorm (I := I) (M := M) g k
        (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)).toReal ≤
      C₀ * (∑ i ∈ hT_fs.toFinset,
        |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
    have h := ENNReal.toReal_mono hrhs_ne_top hbd
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_nn,
      ENNReal.toReal_ofReal h_l1_nn] at h
  have hl1 := garding_l1_sum_le (I := I) (M := M) g r s k h_tail_summable
    (σ := 2 * (2 * k + 1 : ℕ) + p) rfl T hT_fs
  calc (wtwokTwoNorm (I := I) (M := M) g k
          (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)).toReal
      ≤ C₀ * (∑ i ∈ hT_fs.toFinset,
          |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1)) := htoReal
    _ ≤ C₀ * (Real.sqrt Stail * ‖T‖) :=
        mul_le_mul_of_nonneg_left hl1 hC₀_nn
    _ = C₀ * Real.sqrt Stail * ‖T‖ := by ring

theorem iteratedGardingExtensionBound_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : Counting.EigenvalueCountingBound (I := I) (M := M) g r s) :
    Reconstruction.IteratedGardingExtensionBound (I := I) (M := M) g r s :=
  iteratedGardingExtensionBound_of_eigenvalueTailSummable (I := I) (M := M) g r s
    (Counting.eigenvalueTailSummable_of_countingBound (I := I) (M := M) g r s h)

end Intrinsic.MetricRealization.Regularity
end Spectral
end Analysis
end DifferentialGeometry

end

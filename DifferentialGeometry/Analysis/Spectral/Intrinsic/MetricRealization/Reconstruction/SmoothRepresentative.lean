module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.HeatOutput
public import DifferentialGeometry.Analysis.Spectral.Sequence
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.Smoothing
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.UniformMulAction

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction




open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def MemAllTensorHs (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) : Prop :=
  ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
    ∃ v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ,
      Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) g r s) hσ v = u

theorem tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) {σ : ℝ} (hσ : 0 ≤ σ)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hv : Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        hσ v = u)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    v.coeff i = spectralCoeff (I := I) (M := M) g r s u i := by
  have h :=
    Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff
      (I := I) (M := M)
      (h_compact := tensorResolventL2_isCompactOperator
        (I := I) (M := M) g r s) hσ v i
  rw [hv] at h
  rw [spectralCoeff_apply]
  exact h.symm

theorem spectralWeighted_summable_of_mem (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (u : TensorL2 r s g) (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
        (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) := by
  obtain ⟨v, hv⟩ := h_mem σ hσ
  have hsumm := v.weighted_summable
  have h_eq :
      (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ * (v.coeff i) ^ 2) =
      (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
        (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) := by
    funext i
    rw [tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u hσ v hv i]
  rwa [h_eq] at hsumm

theorem chosenTensorHs_zero_coeff_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (Classical.choose (h_mem 0 (le_refl (0 : ℝ)))).coeff i =
      spectralCoeff (I := I) (M := M) g r s u i :=
  tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u (le_refl (0 : ℝ))
    (Classical.choose (h_mem 0 (le_refl (0 : ℝ))))
    (Classical.choose_spec (h_mem 0 (le_refl (0 : ℝ)))) i

theorem spectral_smooth_realizes_as_smooth_of_mem_all_and_finite_support
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (hu_fs : (Function.support (spectralCoeff (I := I) (M := M) g r s u)).Finite) :
    ∃ T : Integration.L2.SmoothSections.SmoothCcTensor g r s, (T : TensorL2 r s g) = u := by
  obtain ⟨v₀, hv₀⟩ := h_mem 0 (le_refl (0 : ℝ))
  have h_coeff : v₀.coeff = spectralCoeff (I := I) (M := M) g r s u := by
    funext i
    exact tensorHs_coeff_eq_spectralCoeff_of_toL2_eq (I := I) (M := M) g r s u (le_refl (0 : ℝ)) v₀ hv₀ i
  have hv₀_fs : (Function.support v₀.coeff).Finite := by
    rw [h_coeff]; exact hu_fs
  refine ⟨tensorHsSmoothRepr (I := I) (M := M) v₀ hv₀_fs, ?_⟩
  rw [tensorHsSmoothRepr_toL2 (I := I) (M := M)
    (le_refl (0 : ℝ)) v₀ hv₀_fs]
  exact hv₀

def IteratedGardingExtensionBound (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Prop :=
  ∀ k : ℕ, ∃ σ : ℝ, ∃ _hσ : 0 ≤ σ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
      (hT_fs : (Function.support T.coeff).Finite),
      (wtwokTwoNorm (I := I) (M := M) g k
          (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)).toReal ≤
        C * ‖T‖

def EigenvalueTailSummable (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∃ p : ℝ, 0 < p ∧
    Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p))

omit [NeZero (Module.finrank ℝ E)] in
private lemma eigenvalueTail_eq_weight
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (p : ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p) =
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p) := rfl

theorem spectralCoeff_weightedPow_summable
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    (h_mem : MemAllTensorHs (I := I) (M := M) g r s u)
    (h_tail : EigenvalueTailSummable (I := I) (M := M) g r s)
    (N : ℕ) :
    Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
      |spectralCoeff (I := I) (M := M) g r s u i| *
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (N : ℝ)) := by
  obtain ⟨p, hp_pos, h_tail_p⟩ := h_tail
  have hp_nonneg : (0 : ℝ) ≤ p := hp_pos.le
  have hσ_nonneg : (0 : ℝ) ≤ 2 * (N : ℝ) + p := by positivity
  have h_spec :
      Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 * (N : ℝ) + p) *
          (spectralCoeff (I := I) (M := M) g r s u i) ^ 2) :=
    spectralWeighted_summable_of_mem (I := I) (M := M) g r s u h_mem hσ_nonneg
  have h_tailp :
      Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (-p)) := by
    simpa only [eigenvalueTail_eq_weight] using h_tail_p
  let w : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i
  have hw : ∀ i, 0 < w i := fun i =>
    lt_of_lt_of_le zero_lt_one (Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) i)
  have hmain := DifferentialGeometry.Analysis.Spectral.summable_abs_mul_weight_of_summable_sq_mul_weight
    (a := fun i => spectralCoeff (I := I) (M := M) g r s u i) (w := w) hw
    (N := N) (p := p)
    (by simpa only [w, Tensor.SobolevScale.tensorSobolevWeight] using h_spec)
    (by simpa only [w, Tensor.SobolevScale.tensorSobolevWeight] using h_tailp)
  simpa only [w, Tensor.SobolevScale.tensorSobolevWeight, mul_comm] using hmain

def TensorSuperCriticalReconstruct (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Prop :=
  ∀ w : TensorL2 r s g,
    (∀ k : ℕ, ∀ (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (2 * k) 2
        (fun y => (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α P₀ y))
        (chartTargetEuclid (I := I) (M := M) α)) →
    ∃ T : Integration.L2.SmoothSections.SmoothCcTensor g r s, (T : TensorL2 r s g) = w

def SpectralChartRegularity (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∀ u : TensorL2 r s g, MemAllTensorHs (I := I) (M := M) g r s u →
    ∀ k : ℕ, ∀ (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (2 * k) 2
        (fun y => (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ y))
        (chartTargetEuclid (I := I) (M := M) α)

theorem spectralSmooth_realizesAsSmooth_of_reduction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_regularity : SpectralChartRegularity (I := I) (M := M) g r s)
    (h_recon : TensorSuperCriticalReconstruct (I := I) (M := M) g r s) :
    SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s := by
  intro u h_mem
  have h_memAll : MemAllTensorHs (I := I) (M := M) g r s u := h_mem
  exact h_recon u (fun k α P₀ => h_regularity u h_memAll k α P₀)




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

end

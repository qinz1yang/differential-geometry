module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real

public section

open DifferentialGeometry.Geometry.Metric.Perturbation

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding

open scoped ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M]

theorem realize_at_delta
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ T : SmoothCcTensor g 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
          metricCauchySchwarzBound (I := I) (M := M) g
            (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ := by
  obtain ⟨C, hC, hOp⟩ := hs2_op_bound (I := I) (M := M) hDim g
  refine ⟨δ / C, div_pos hδ hC, ?_⟩
  intro T hT
  rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at hT
  have htwo : Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T =
      smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) T :=
    SobolevScale.TensorHs.ext (funext (fun _ ↦ rfl))
  have hT' : ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ δ / C := by
    simpa only [htwo] using hT
  have hdelta : C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ δ := by
    calc
      C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
          ≤ C * (δ / C) := mul_le_mul_of_nonneg_left hT' hC.le
      _ = δ := by field_simp
  have hsmall := hOp T
  intro x v w
  refine (hsmall x v w).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdelta (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem exists_h2_metric_perturbation_radius
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧
      p.2 ≤ deTurckRemainderContractionThreshold (Module.finrank ℝ E) ∧
      ∀ (T : SmoothCcTensor g 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) T‖ ≤ p.1 →
        metricCauchySchwarzBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) p.2 := by
  obtain ⟨C, hC, hOp⟩ := hs2_op_bound (I := I) (M := M) hDim g
  let θ : ℝ := deTurckRemainderContractionThreshold (Module.finrank ℝ E)
  have hθ : 0 < θ := de_turck_remainder_contraction_threshold_pos (Module.finrank ℝ E)
  refine ⟨(θ / C, θ), div_pos hθ hC, le_rfl, ?_⟩
  intro T hT
  have htwo : Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T =
      smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) T :=
    SobolevScale.TensorHs.ext (funext (fun _ ↦ rfl))
  have hT' : ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ θ / C := by
    simpa only [htwo] using hT
  have hdelta : C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ θ := by
    calc
      C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
          ≤ C * (θ / C) := mul_le_mul_of_nonneg_left hT' hC.le
      _ = θ := by field_simp
  have hsmall := hOp T
  intro x v w
  refine (hsmall x v w).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdelta (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem exists_h3_metric_perturbation_radius
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧
      p.2 ≤ deTurckRemainderContractionThreshold (Module.finrank ℝ E) ∧
      ∀ (T : SmoothCcTensor g 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) T‖ ≤ p.1 →
        metricCauchySchwarzBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) p.2 := by
  obtain ⟨C, hC, hOp⟩ := hs2_op_bound (I := I) (M := M) hDim g
  let θ : ℝ := deTurckRemainderContractionThreshold (Module.finrank ℝ E)
  have hθ : 0 < θ := de_turck_remainder_contraction_threshold_pos (Module.finrank ℝ E)
  refine ⟨(θ / C, θ), div_pos hθ hC, le_rfl, ?_⟩
  intro T hT
  have htwo : Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T =
      smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) T :=
    SobolevScale.TensorHs.ext (funext (fun _ ↦ rfl))
  have hthree : Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T =
      smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) T :=
    SobolevScale.TensorHs.ext (funext (fun _ ↦ rfl))
  have hmono :
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ :=
    Sobolev.TensorHilbert.CovariantJet.ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T
  have hT' : ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ θ / C := by
    simpa only [hthree] using hT
  have hdelta :
      C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ θ := by
    calc
      C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
          ≤ C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ :=
        mul_le_mul_of_nonneg_left hmono hC.le
      _ ≤ C * (θ / C) := mul_le_mul_of_nonneg_left hT' hC.le
      _ = θ := by field_simp
  have hsmall := hOp T
  intro x v w
  refine (hsmall x v w).trans ?_
  have hsv : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have hsw : 0 ≤ Real.sqrt (g.inner x w w) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdelta hsv) hsw

end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem dualRepresentative_aestronglyMeasurable_of_hilbertBasis
    {ι : Type*} [Encodable ι] (b : HilbertBasis ι ℝ Y)
    (μ : Measure ℝ) (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, AEStronglyMeasurable (fun t => F t y) μ) :
    AEStronglyMeasurable (fun t => (InnerProductSpace.toDual ℝ Y).symm (F t)) μ := by
  classical
  let z : ℝ → Y := fun t => (InnerProductSpace.toDual ℝ Y).symm (F t)
  let s : ℕ → Finset ι := fun m =>
    (Finset.range m).preimage Encodable.encode Encodable.encode_injective.injOn
  let p : ℕ → ℝ → Y := fun m t => ∑ i ∈ s m, F t (b i) • b i
  have hs : Tendsto s atTop atTop :=
    (tendsto_finset_preimage_atTop_atTop Encodable.encode_injective).comp
      tendsto_finset_range
  have hp_meas : ∀ m, AEStronglyMeasurable (p m) μ := by
    intro m
    convert Finset.aestronglyMeasurable_sum (s m) (fun i _ =>
      (hF (b i)).smul_const (b i)) using 1
    funext t
    simp only [p, Finset.sum_apply]
  have hp_tendsto : ∀ t, Tendsto (fun m => p m t) atTop (𝓝 (z t)) := by
    intro t
    have hsum := (b.hasSum_repr (z t)).comp hs
    convert hsum using 1
    funext m
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [b.repr_apply_apply, real_inner_comm]
    symm
    exact InnerProductSpace.toDual_symm_apply (x := b i) (y := F t)
  exact aestronglyMeasurable_of_tendsto_ae atTop hp_meas
    (Eventually.of_forall hp_tendsto)

omit [CompleteSpace Y] in
theorem hilbertBasisIndex_countable
    {ι : Type*} (b : HilbertBasis ι ℝ Y) [TopologicalSpace.SeparableSpace Y] :
    Countable ι := by
  let B : ι → Set Y := fun i => Metric.ball (b i) (1 / 2 : ℝ)
  have hdisj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hinner : inner ℝ (b i) (b j) = 0 :=
      b.orthonormal.inner_eq_zero hij
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hinner, b.orthonormal.norm_eq_one,
        b.orthonormal.norm_eq_one]
      norm_num
    have hnorm : 1 ≤ ‖b i - b j‖ := by
      have hnonneg := norm_nonneg (b i - b j)
      nlinarith
    norm_num [B, dist_eq_norm]
    exact hnorm
  exact hdisj.countable_of_isOpen_disjoint
    (fun i => Metric.isOpen_ball) (fun i => Metric.nonempty_ball.2 (by norm_num))

theorem dualRepresentative_memLp_of_apply_aestronglyMeasurable_of_bound
    [TopologicalSpace.SeparableSpace Y]
    {μ : Measure ℝ} [IsFiniteMeasure μ] (F : ℝ → Y →L[ℝ] ℝ)
    (hF : ∀ y, AEStronglyMeasurable (fun t => F t y) μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖F t‖ ≤ C) :
    MemLp (fun t => (InnerProductSpace.toDual ℝ Y).symm (F t)) 2 μ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ Y
  let _ : Countable ι := hilbertBasisIndex_countable b
  let _ : Encodable ι := Encodable.ofCountable ι
  refine MemLp.of_bound
    (dualRepresentative_aestronglyMeasurable_of_hilbertBasis b μ F hF) C ?_
  filter_upwards [hC] with t ht
  simpa using ht

end DifferentialGeometry.Analysis

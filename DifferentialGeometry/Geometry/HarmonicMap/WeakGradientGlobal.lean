module

public import Mathlib.Topology.Compactness.Lindelof
public import DifferentialGeometry.Geometry.HarmonicMap.WeakGradientBound
public import DifferentialGeometry.Analysis.Integration.Measure.RestrictLocally

@[expose] public section

noncomputable section

open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*} [Fintype ι]

theorem exists_weak_gradient_norm_sq_le_pullback_metric
    (g : SmoothRiemannianMetric I M) {Φ : M → EuclideanSpace ℝ ι}
    (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ Φ)
    {r : EuclideanSpace ℝ ι → M} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ ι) I ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen Ω → ∀ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
        (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω),
      (∀ᵐ x ∂volume.restrict Ω, f x ∈ range Φ) →
      ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin d,
        ‖(WithLp.toLp 2 (fun i => (hf i).weakGrad x j) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
          (C : ℝ) ^ 2 * pullbackMetricCoefficients g r (f x)
            (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_weak_gradient_norm_sq_le_pullback_metric_on_ball
    g hΦ hU hr hΦU hleft
  refine ⟨C, hC, ?_⟩
  intro d Ω hΩ f hf hfK
  apply ae_all_iff.mpr
  intro j
  refine MeasureTheory.ae_restrict_of_locally_ae hΩ ?_
  intro x hx
  obtain ⟨a, ha, haΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  refine ⟨Metric.ball x (a / 2), Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos ha),
    (Metric.ball_subset_ball (half_le_self ha.le)).trans haΩ, ?_⟩
  exact hbound d Ω hΩ f hf hfK x (a / 2)
    ((Metric.closedBall_subset_ball (half_lt_self ha)).trans haΩ) j

end DifferentialGeometry.Geometry

end

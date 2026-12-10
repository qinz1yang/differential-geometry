module

public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated
public import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.Defs

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

namespace Embedding

variable {d : ℕ} [NeZero d]

local notation "EuN" => EuclideanSpace ℝ (Fin d)

open DifferentialGeometry.Analysis.Sobolev.Euclidean

abbrev pOne (d : ℕ) (p : ℝ) : ℝ := Sobolev.Manifold.Embedding.pOne d p

abbrev subcriticalConstant (k d : ℕ) [NeZero d] (p : ℝ) : ℝ :=
  Sobolev.Manifold.Embedding.subcriticalConstant k d p

theorem MemWkpHalfSpace_subcritical_iterated
    (k : ℕ) {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (d : ℝ))
    {Ω : Set EuN} (hΩ : IsHalfSpaceRelOpen (d := d) Ω)
    {f : EuN → ℝ}
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆ interiorHalfSpace Ω)
    (hf : MemWkpHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω) :
    MemWkpHalfSpace (d := d) k (ENNReal.ofReal (pOne d p)) f Ω ∧
      wkpNormHalfSpace (d := d) k (ENNReal.ofReal (pOne d p)) f Ω ≤
        ENNReal.ofReal (subcriticalConstant k d p) *
          wkpNormHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω := by
  have hΩ_int_open : IsOpen (interiorHalfSpace (d := d) Ω) :=
    interiorHalfSpace_isOpen hΩ
  have hf' : MemWkp (d := d) (k + 1) (ENNReal.ofReal p) f
      (interiorHalfSpace Ω) := hf
  exact Sobolev.Manifold.Embedding.MemWkp_subcritical_iterated (d := d) k hp_one hp_dim
    hΩ_int_open hf_compact hf_support hf'

theorem MemWkpHalfSpace_succ_subcritical_step
    {k : ℕ} {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (d : ℝ))
    {Ω : Set EuN} (hΩ : IsHalfSpaceRelOpen (d := d) Ω)
    {f : EuN → ℝ}
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆ interiorHalfSpace Ω)
    (hf : MemWkpHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω) :
    MemWkpHalfSpace (d := d) k
        (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) f Ω ∧
      ∃ C : ℝ, 0 ≤ C ∧
        wkpNormHalfSpace (d := d) k
            (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) f Ω ≤
          ENNReal.ofReal C *
            wkpNormHalfSpace (d := d) (k + 1) (ENNReal.ofReal p) f Ω := by
  obtain ⟨h_mem, h_norm⟩ :=
    MemWkpHalfSpace_subcritical_iterated (d := d) k hp_one hp_dim hΩ
      hf_compact hf_support hf
  have hpOne_eq : pOne d p = (d : ℝ) * p / ((d : ℝ) - p) := rfl
  refine ⟨?_, ?_⟩
  · rw [show (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) =
      ENNReal.ofReal (pOne d p) from by rw [hpOne_eq]]
    exact h_mem
  · refine ⟨subcriticalConstant k d p, DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.subcriticalConstant_nonneg k d p, ?_⟩
    rw [show (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) =
      ENNReal.ofReal (pOne d p) from by rw [hpOne_eq]]
    exact h_norm

end Embedding

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

theorem wkpNormChart_succ_subcritical_step_withBoundary_perChart
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ},
        (∀ α : M,
          HasCompactSupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)) →
        (∀ α : M,
          tsupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α)) →
        MemWkpChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u →
          MemWkpChart (n := n) (M := M) k
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ∧
            wkpNormChart (n := n) (M := M) k
                (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ≤
              ENNReal.ofReal C *
                wkpNormChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u := by
  classical
  set C : ℝ := WithBoundary.Embedding.subcriticalConstant k n p with hC_def
  have hC_nn : 0 ≤ C :=
    DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.subcriticalConstant_nonneg (d := n) k p
  refine ⟨C, hC_nn, ?_⟩
  intro u h_compact h_support hu
  have h_per_chart : ∀ α : M,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
          (d := n) k (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) k (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) ≤
        ENNReal.ofReal C *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
            (d := n) (k + 1) (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)
            (chartTargetEuclid (n := n) (M := M) α) := by
    intro α
    have h_iter :=
      WithBoundary.Embedding.MemWkpHalfSpace_subcritical_iterated (d := n) k
        hp_one hp_dim
        (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
        (h_compact α) (h_support α) (hu α)
    obtain ⟨h_mem_p1, h_norm_p1⟩ := h_iter
    have h_pOne_eq : WithBoundary.Embedding.pOne n p =
        (n : ℝ) * p / ((n : ℝ) - p) := rfl
    refine ⟨?_, ?_⟩
    · rw [show ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) =
        ENNReal.ofReal (WithBoundary.Embedding.pOne n p) from by rw [h_pOne_eq]]
      exact h_mem_p1
    · rw [show ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) =
        ENNReal.ofReal (WithBoundary.Embedding.pOne n p) from by rw [h_pOne_eq]]
      exact h_norm_p1
  refine ⟨fun α => (h_per_chart α).1, ?_⟩
  unfold wkpNormChart
  rw [show ENNReal.ofReal C * ∑' α : M,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) (k + 1) (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) =
      ∑' α : M, ENNReal.ofReal C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) (k + 1) (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) from
    (ENNReal.tsum_mul_left).symm]
  exact tsum_le_tsum (fun α => (h_per_chart α).2)

theorem wkpNormChart_succ_subcritical_step_withBoundary_perChart_smooth
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ},
        (∀ α : M,
          ContDiff ℝ (⊤ : ℕ∞)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)) →
        (∀ α : M,
          HasCompactSupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)) →
        (∀ α : M,
          tsupport
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α)) →
        MemWkpChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u →
          MemWkpChart (n := n) (M := M) k
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ∧
            wkpNormChart (n := n) (M := M) k
                (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) u ≤
              ENNReal.ofReal C *
                wkpNormChart (n := n) (M := M) (k + 1) (ENNReal.ofReal p) u := by
  obtain ⟨C, hC_nn, h⟩ :=
    wkpNormChart_succ_subcritical_step_withBoundary_perChart (n := n) (M := M)
      (k := k) hp_one hp_dim
  refine ⟨C, hC_nn, ?_⟩
  intro u _hu_smooth h_compact h_support hu
  exact h h_compact h_support hu

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry

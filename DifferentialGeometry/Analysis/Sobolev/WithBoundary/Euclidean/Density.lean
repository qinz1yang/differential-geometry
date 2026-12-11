module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.SupportAndDomain.IteratedSobolevHalfSpace

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary.Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem _root_.DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace.exists_smooth_compactSupport_approx
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen Ω)
    (k : ℕ) (p : ℝ≥0∞) (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Sobolev.Euclidean.MemWkpHalfSpace k p u Ω)
    (hu_compactSupport : HasCompactSupport u)
    (hu_support : tsupport u ⊆ Sobolev.Euclidean.interiorHalfSpace Ω)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ Sobolev.Euclidean.interiorHalfSpace Ω ∧
        Sobolev.Euclidean.wkpNormHalfSpace k p (fun x => u x - φ x) Ω ≤ ENNReal.ofReal ε := by
  have hΩ_open : IsOpen (Sobolev.Euclidean.interiorHalfSpace (d := d) Ω) :=
    Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ
  have hu' : Sobolev.Euclidean.MemWkp (d := d) k p u (Sobolev.Euclidean.interiorHalfSpace Ω) := hu
  obtain ⟨φ, hφ_smooth, hφ_compact, hφ_support, hφ_norm⟩ :=
    Sobolev.Euclidean.MemWkp.exists_smooth_compactSupport_approx (d := d)
      hΩ_open k p hp_one hp_top hu' hu_compactSupport hu_support ε hε
  refine ⟨φ, hφ_smooth, hφ_compact, hφ_support, ?_⟩
  change Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p (fun x => u x - φ x) (Sobolev.Euclidean.interiorHalfSpace Ω) ≤
    ENNReal.ofReal ε
  exact hφ_norm

theorem _root_.DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace.exists_smooth_compactSupport_approx_of_subset_openHalfSpace
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hsub : Ω ⊆ Sobolev.Euclidean.openHalfSpace)
    (k : ℕ) (p : ℝ≥0∞) (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Sobolev.Euclidean.MemWkpHalfSpace k p u Ω)
    (hu_compactSupport : HasCompactSupport u) (hu_support : tsupport u ⊆ Ω)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
        Sobolev.Euclidean.wkpNormHalfSpace k p (fun x => u x - φ x) Ω ≤ ENNReal.ofReal ε := by
  have hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω :=
    Sobolev.Euclidean.IsHalfSpaceRelOpen.of_isOpen_subset_open hΩ_open hsub
  have h_int_eq : Sobolev.Euclidean.interiorHalfSpace (d := d) Ω = Ω :=
    inter_eq_self_of_subset_left hsub
  have hu_support' : tsupport u ⊆ Sobolev.Euclidean.interiorHalfSpace (d := d) Ω := by
    rw [h_int_eq]
    exact hu_support
  obtain ⟨φ, hφ_smooth, hφ_compact, hφ_support, hφ_norm⟩ :=
    Sobolev.Euclidean.MemWkpHalfSpace.exists_smooth_compactSupport_approx
      hΩ k p hp_one hp_top hu hu_compactSupport hu_support' ε hε
  refine ⟨φ, hφ_smooth, hφ_compact, ?_, hφ_norm⟩
  rw [← h_int_eq]
  exact hφ_support

end WithBoundary.Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Comparison.RayChordInnerProduct
public import DifferentialGeometry.Geometry.Comparison.RayDensity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace DifferentialGeometry.MetricGeometry

open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fourPointComparison_zero_subtype (C : Set V) : fourPointComparison 0 (univ : Set C) := by
  rintro x - a - b - c - hax hbx hcx
  exact fourPointComparison_zero_of_innerProductSpace (x : V) trivial (a : V) trivial (b : V)
    trivial (c : V) trivial (fun h => hax (Subtype.ext h)) (fun h => hbx (Subtype.ext h))
    (fun h => hcx (Subtype.ext h))

theorem segments_of_convex {C : Set V} (hC : Convex ℝ C) (a b : C) :
    ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  refine ⟨fun t => ⟨(a : V) + (t : ℝ) • ((b : V) - a), hC.add_smul_sub_mem a.2 b.2 t.2⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _
  · ext
    simp
  · ext
    simp
  · intro s t
    rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_add_left, dist_eq_norm,
      ← sub_smul, norm_smul, Real.norm_eq_abs, dist_eq_norm, norm_sub_rev, Real.dist_eq,
      mul_comm]

variable [FiniteDimensional ℝ V]

theorem exists_ray_near_of_convex {C : Set V} (hC : Convex ℝ C) (hCc : IsClosed C) (q : C)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, ∀ x : C, r₀ ≤ dist q x → ∃ γ : ℝ≥0 → C, (Isometry γ ∧ γ 0 = q) ∧
      dist x (γ ⟨dist q x, dist_nonneg⟩) ≤ η * dist q x := by
  have : ProperSpace C := ProperSpace.of_isClosed hCc
  exact exists_ray_near (fourPointComparison_zero_subtype C) (segments_of_convex hC) q hη

theorem exists_uniform_rayChord_of_isClosed {C : Set V} (hCc : IsClosed C) (q : C) {η : ℝ}
    (hη : 0 < η) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, T ≤ t → ∀ γ σ : ℝ≥0 → C, (Isometry γ ∧ γ 0 = q) →
      (Isometry σ ∧ σ 0 = q) → dist (γ t) (σ t) / (t : ℝ) ≤ rayChordLimit γ σ + η := by
  have : ProperSpace C := ProperSpace.of_isClosed hCc
  exact exists_uniform_rayChord (fourPointComparison_zero_subtype C) q hη

theorem exists_uniform_dist_le_of_ray_of_isClosed {C : Set V} (hCc : IsClosed C) (q : C)
    {ω : ℝ} (hω : 0 < ω) (S : ℝ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ γ σ : ℝ≥0 → C, (Isometry γ ∧ γ 0 = q) →
      (Isometry σ ∧ σ 0 = q) → ∀ s u : ℝ≥0, (s : ℝ) ≤ S * R → (u : ℝ) ≤ S * R →
        dist (γ s) (σ u) ≤
          Real.sqrt (((s : ℝ) - u) ^ 2 + s * u * rayChordLimit γ σ ^ 2) + ω * R := by
  have : ProperSpace C := ProperSpace.of_isClosed hCc
  exact exists_uniform_dist_le_of_ray (fourPointComparison_zero_subtype C) q hω S

theorem isClosed_rayUnion_of_isClosed {C : Set V} (hCc : IsClosed C) (q : C) :
    IsClosed {x : C | ∃ γ : ℝ≥0 → C, (Isometry γ ∧ γ 0 = q) ∧ x ∈ range γ} := by
  have : ProperSpace C := ProperSpace.of_isClosed hCc
  exact isClosed_rayUnion q

end DifferentialGeometry.MetricGeometry

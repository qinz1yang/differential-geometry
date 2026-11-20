module

public import DifferentialGeometry.Geometry.Comparison.RayChordInnerProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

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

end DifferentialGeometry.MetricGeometry

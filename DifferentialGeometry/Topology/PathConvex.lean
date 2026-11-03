module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.UnitInterval

@[expose] public section

open Set

noncomputable section

namespace DifferentialGeometry
namespace Topology

def IsJoinConvexWith {M : Type*} [TopologicalSpace M]
    (join : M → M → ℝ → M) (S : Set M) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    ContinuousOn (join a b) unitInterval ∧ join a b 0 = a ∧ join a b 1 = b ∧
      ∀ t ∈ unitInterval, join a b t ∈ S

theorem isJoinConvexWith_lt_of_convexOn {M : Type*} [TopologicalSpace M]
    {join : M → M → ℝ → M} {f : M → ℝ} {r : ℝ}
    (h : ∀ a, f a < r → ∀ b, f b < r →
      ContinuousOn (join a b) unitInterval ∧ join a b 0 = a ∧ join a b 1 = b ∧
        ConvexOn ℝ unitInterval (fun t => f (join a b t))) :
    IsJoinConvexWith join {x | f x < r} := by
  intro a ha b hb
  obtain ⟨hcont, h0, h1, hconv⟩ := h a ha b hb
  refine ⟨hcont, h0, h1, fun t ht => ?_⟩
  have hseg : t ∈ segment ℝ (0 : ℝ) 1 := by
    rw [segment_eq_Icc zero_le_one]
    exact ht
  have hmax := hconv.le_on_segment unitInterval.zero_mem unitInterval.one_mem hseg
  rw [h0, h1] at hmax
  exact lt_of_le_of_lt hmax (max_lt ha hb)

end Topology
end DifferentialGeometry

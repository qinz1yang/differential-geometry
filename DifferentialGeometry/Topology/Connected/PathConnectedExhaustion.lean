module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Sets.Opens

@[expose] public section

open Filter Set TopologicalSpace

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem pathConnectedSpace_of_isOpen_exhaustion (b : X) (U : ℕ → Opens X)
    (hb : ∀ n, b ∈ U n) (hmono : Monotone U)
    (hex : ∀ K, IsCompact K → ∃ n, K ⊆ (U n : Set X))
    (hpath : ∃ᶠ n in atTop, IsPathConnected (U n : Set X)) :
    PathConnectedSpace X := by
  have hjoin : ∀ x : X, Joined b x := by
    intro x
    obtain ⟨n₀, hn₀⟩ := hex {x} (isCompact_singleton (x := x))
    obtain ⟨n, hpn, hn⟩ := (hpath.and_eventually (eventually_ge_atTop n₀)).exists
    exact ((hpn.joinedIn b (hb n) x (hmono hn (hn₀ (by simp)))).mono
      (subset_univ _)).joined
  exact ⟨⟨b⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

end DifferentialGeometry.Topology

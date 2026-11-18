module

public import Mathlib.Topology.ContinuousOn

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]

theorem exists_continuousOn_extension {U : Set E} (y₀ : Y) (sec : U → Y) (hsec : Continuous sec) :
    ∃ secE : E → Y, ContinuousOn secE U ∧ ∀ b (hb : b ∈ U), secE b = sec ⟨b, hb⟩ := by
  classical
  refine ⟨fun b => if hb : b ∈ U then sec ⟨b, hb⟩ else y₀, ?_, fun b hb => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hsec using 1
    funext b
    exact dite_eq_left b.2
  · exact dite_eq_left hb

end DifferentialGeometry.Topology

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology.Manifold

section Extend

variable {X D : Type*}

def isotopyExtend (ι : D → X) (Φ : ℝ → ℝ → D → D) (s t : ℝ) : X → X :=
  Function.extend ι (fun w => ι (Φ s t w)) id

variable {ι : D → X} {Φ : ℝ → ℝ → D → D}

theorem isotopyExtend_eq_function_extend (ι : D → X) (Φ : ℝ → ℝ → D → D) (s t : ℝ) :
    Function.extend ι (fun w => ι (Φ s t w)) id = isotopyExtend ι Φ s t := rfl

theorem isotopyExtend_apply (hι : Injective ι) (s t : ℝ) (w : D) :
    isotopyExtend ι Φ s t (ι w) = ι (Φ s t w) :=
  hι.extend_apply _ _ w

theorem isotopyExtend_of_not_range (s t : ℝ) {x : X} (hx : x ∉ range ι) :
    isotopyExtend ι Φ s t x = x := by
  have h : ¬ ∃ w, ι w = x := fun ⟨w, hw⟩ => hx ⟨w, hw⟩
  simp only [isotopyExtend, Function.extend_apply' _ _ _ h, id]

end Extend

end DifferentialGeometry.Topology.Manifold

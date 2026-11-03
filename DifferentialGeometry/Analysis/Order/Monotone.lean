module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Notation

@[expose] public section

namespace DifferentialGeometry.Analysis.Order

theorem monotoneOn_inv_sq_of_antitoneOn {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    {ρ : k → k} (hρ : AntitoneOn ρ (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) :
    MonotoneOn (fun t => (ρ t ^ 2)⁻¹) (Set.Ici 0) := by
  intro a ha b hb hab
  have hle : ρ b ≤ ρ a := hρ ha hb hab
  have hsq : ρ b ^ 2 ≤ ρ a ^ 2 :=
    pow_le_pow_left₀ (hpos b hb).le hle 2
  exact inv_anti₀ (pow_pos (hpos b hb) 2) hsq

end DifferentialGeometry.Analysis.Order

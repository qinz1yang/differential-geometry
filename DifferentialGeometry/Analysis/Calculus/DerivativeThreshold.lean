module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import DifferentialGeometry.Analysis.Calculus.MonotoneInverse

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem derivative_bound_of_antitone_threshold
    {u ρ : ℝ → ℝ} {C : ℝ≥0} {v t : ℝ}
    (hanti : AntitoneOn ρ (Set.Ici 0)) (hrho : 0 < ρ t)
    (hbound : (ρ v ^ 2)⁻¹ < u v →
      |derivWithin u (Set.Iic v) v| ≤ C * u v ^ 2)
    (hv : 0 ≤ v) (hvt : v ≤ t) (hu : (ρ t ^ 2)⁻¹ < u v) :
    |derivWithin u (Set.Iic v) v| ≤ C * u v ^ 2 := by
  have ht : 0 ≤ t := hv.trans hvt
  have hanti' : AntitoneOn ρ (Set.Icc 0 t) := fun a ha b hb hab =>
    hanti (mem_Ici.mpr ha.1) (mem_Ici.mpr hb.1) hab
  have hpos : ∀ x ∈ Set.Icc 0 t, 0 < ρ x := fun x hx =>
    lt_of_lt_of_le hrho (hanti (mem_Ici.mpr hx.1) (mem_Ici.mpr ht) hx.2)
  have hle : (ρ v ^ 2)⁻¹ ≤ (ρ t ^ 2)⁻¹ :=
    DifferentialGeometry.Analysis.Calculus.antitoneOn_inv_sq hanti' hpos (mem_Icc.mpr ⟨hv, hvt⟩) (mem_Icc.mpr ⟨ht, le_rfl⟩) hvt
  exact hbound (hle.trans_lt hu)

end DifferentialGeometry.Analysis

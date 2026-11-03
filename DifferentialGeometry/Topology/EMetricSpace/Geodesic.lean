module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

section

set_option autoImplicit false

open Set Filter

open scoped ENNReal NNReal Topology

namespace DifferentialGeometry
namespace Topology

theorem edist_eq_of_le_edist_of_endpoint {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {L : ℝ} (_hL : 0 ≤ L)
    (hγ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → edist (γ s) (γ t) ≤ ENNReal.ofReal (t - s))
    (hend : edist (γ 0) (γ L) = ENNReal.ofReal L) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → edist (γ s) (γ t) = ENNReal.ofReal (t - s) := by
  intro s t hs hst htL
  have hupper : edist (γ s) (γ t) ≤ ENNReal.ofReal (t - s) := hγ s t hs hst htL
  have htri : ENNReal.ofReal L ≤
      ENNReal.ofReal s + (edist (γ s) (γ t) + ENNReal.ofReal (L - t)) := by
    calc
      ENNReal.ofReal L = edist (γ 0) (γ L) := hend.symm
      _ ≤ edist (γ 0) (γ s) + edist (γ s) (γ L) := edist_triangle _ _ _
      _ ≤ edist (γ 0) (γ s) + (edist (γ s) (γ t) + edist (γ t) (γ L)) :=
        add_le_add le_rfl (edist_triangle _ _ _)
      _ ≤ ENNReal.ofReal s + (edist (γ s) (γ t) + ENNReal.ofReal (L - t)) :=
        add_le_add (by simpa using hγ 0 s le_rfl hs (hst.trans htL))
          (add_le_add le_rfl (hγ t L (hs.trans hst) htL le_rfl))
  have hsplit : ENNReal.ofReal L =
      ENNReal.ofReal s + (ENNReal.ofReal (t - s) + ENNReal.ofReal (L - t)) := by
    rw [← add_assoc, ← ENNReal.ofReal_add hs (sub_nonneg.mpr hst),
      ← ENNReal.ofReal_add (add_nonneg hs (sub_nonneg.mpr hst)) (sub_nonneg.mpr htL)]
    congr 1
    ring
  rw [hsplit] at htri
  rw [← add_assoc, ← add_assoc] at htri
  have hlower : ENNReal.ofReal (t - s) ≤ edist (γ s) (γ t) :=
    (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htri)
  exact le_antisymm hupper hlower

end Topology
end DifferentialGeometry

end

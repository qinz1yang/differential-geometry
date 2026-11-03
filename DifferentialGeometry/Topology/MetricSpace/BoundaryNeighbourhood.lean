module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Closure

@[expose] public section

set_option autoImplicit false

open Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem compl_interior_union_subset_of_ball_cover {X : Type*} [PseudoEMetricSpace X]
    {Bd C Z : Set X} {r : ℝ} (hC : Metric.thickening r Bd ⊆ C) :
    (interior (Z ∪ C))ᶜ ⊆ (Metric.thickening r Bd)ᶜ := by
  intro x hx hxthick
  have hxlt : Metric.infEDist x Bd < ENNReal.ofReal r := hxthick
  obtain ⟨y, hy, hxy⟩ := Metric.infEDist_lt_iff.mp hxlt
  obtain ⟨ρ, hρ, hρlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hxy
  have hed : edist x y < ⊤ := (ENNReal.add_lt_top.mp (hρlt.trans_le le_top)).1
  have hsubset : Metric.eball x ρ ⊆ C := by
    intro z hz
    apply hC
    rw [Metric.mem_thickening_iff_infEDist_lt]
    calc
      Metric.infEDist z Bd ≤ edist z y := Metric.infEDist_le_edist_of_mem hy
      _ ≤ edist z x + edist x y := edist_triangle z x y
      _ < ρ + edist x y := ENNReal.add_lt_add_of_lt_of_le hed.ne hz le_rfl
      _ = edist x y + ρ := add_comm _ _
      _ < ENNReal.ofReal r := hρlt
  exact hx (interior_maximal (hsubset.trans subset_union_right) Metric.isOpen_eball
    (Metric.mem_eball_self (ENNReal.coe_pos.mpr hρ)))

end DifferentialGeometry.Topology

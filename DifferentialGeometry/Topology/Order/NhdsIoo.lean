module

public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

variable {P : ℝ → Prop} {t : ℝ}

theorem exists_Ioo_of_eventually_nhdsLT (hP : ∀ᶠ u in 𝓝[<] t, P u) :
    ∃ δ > 0, ∀ u ∈ Ioo (t - δ) t, P u := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hP
  exact ⟨t - l, sub_pos.mpr hl, fun u hu => hsub ⟨by linarith [hu.1], hu.2⟩⟩

theorem exists_Ioo_of_eventually_nhdsGT (hP : ∀ᶠ u in 𝓝[>] t, P u) :
    ∃ δ > 0, ∀ u ∈ Ioo t (t + δ), P u := by
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  exact ⟨r - t, sub_pos.mpr hr, fun u hu => hsub ⟨hu.1, by linarith [hu.2]⟩⟩

end DifferentialGeometry.Topology

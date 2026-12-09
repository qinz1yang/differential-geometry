module

public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval

public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem not_mem_relativeInterior_of_isOpenMap_level {Y : Type*} [TopologicalSpace Y]
    {M E N : Set Y} {x : Y} {T F : Y → ℝ} {a : ℝ}
    (hmap : Filter.map (fun y => (T y - a, F y)) (𝓝 x) = 𝓝 (T x - a, F x))
    (hTx : T x = a) (hFx : F x = 0) (hN : N ∈ 𝓝 x)
    (hdef : ∀ p ∈ N, F p = 0 → p ∈ M) (hsub : ∀ p ∈ E, T p ≤ a) :
    x ∉ Subtype.val '' interior (Subtype.val ⁻¹' E : Set M) := by
  intro hx
  obtain ⟨-, O, hO, hxO, hOE⟩ := mem_image_interior_preimage_val_iff.mp hx
  have himg : (fun y => (T y - a, F y)) '' (O ∩ N) ∈ 𝓝 (T x - a, F x) := by
    rw [← hmap]
    exact Filter.image_mem_map (inter_mem (hO.mem_nhds hxO) hN)
  have hx0 : (T x - a, F x) = (0, 0) := by
    rw [hTx, hFx, sub_self]
  rw [hx0] at himg
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp himg
  have hv : ((r / 2, 0) : ℝ × ℝ) ∈ Metric.ball ((0, 0) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos (half_pos hr), abs_zero]
    exact max_lt (half_lt_self hr) hr
  obtain ⟨p, ⟨hpO, hpN⟩, hpΨ⟩ := hball hv
  have hp1 : T p - a = r / 2 := congrArg Prod.fst hpΨ
  have hp2 : F p = 0 := congrArg Prod.snd hpΨ
  have hpM : p ∈ M := hdef p hpN hp2
  have hpE : p ∈ E := hOE ⟨hpO, hpM⟩
  exact (not_lt_of_ge (hsub p hpE)) (sub_pos.mp (hp1.symm ▸ half_pos hr))

end DifferentialGeometry.Topology

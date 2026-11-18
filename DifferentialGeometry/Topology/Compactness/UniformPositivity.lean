module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace DifferentialGeometry
namespace Topology
namespace Continuous

theorem exists_pos_forall_mem_nhds_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : X × Y → ℝ} (hG : Continuous G) {K : Set Y} (hK : IsCompact K) {x₀ : X}
    (hpos : ∀ y ∈ K, 0 < G (x₀, y)) :
    ∃ U ∈ 𝓝 x₀, ∃ c > 0, ∀ x ∈ U, ∀ y ∈ K, c ≤ G (x, y) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨Set.univ, Filter.univ_mem, 1, one_pos, by simp⟩
  let W : Y → Set (X × Y) := fun y => {p | G (x₀, y) / 2 < G p}
  have hW : ∀ y (hy : y ∈ K), W y ∈ 𝓝 (x₀, y) := by
    intro y hy
    exact hG.continuousAt.eventually (Ioi_mem_nhds (by linarith [hpos y hy]))
  have hWprod : ∀ y (hy : y ∈ K), ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y, U ×ˢ V ⊆ W y := by
    intro y hy
    have hWy := hW y hy
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hWy
    exact hWy
  choose U hU V hV hUV using hWprod
  let Uset : Y → Set X := fun y => if hy : y ∈ K then U y hy else Set.univ
  let Vset : Y → Set Y := fun y => if hy : y ∈ K then V y hy else Set.univ
  have hUset : ∀ y ∈ K, Uset y ∈ 𝓝 x₀ := by
    intro y hy
    simp only [Uset, dite_eq_left hy]
    exact hU y hy
  have hVset : ∀ y ∈ K, Vset y ∈ 𝓝 y := by
    intro y hy
    simp only [Vset, dite_eq_left hy]
    exact hV y hy
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover Vset hVset
  have htne : t.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hKne
    rcases Set.mem_iUnion₂.mp (hcover hy₀) with ⟨y, hyt, _⟩
    exact ⟨y, hyt⟩
  let vals : Finset ℝ := t.image (fun y => G (x₀, y) / 2)
  have hvalsne : vals.Nonempty := Finset.image_nonempty.mpr htne
  let c : ℝ := vals.min' hvalsne
  have hcpos : 0 < c := by
    have hc_mem : c ∈ vals := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hc_mem with ⟨y, hyt, hyc⟩
    rw [← hyc]
    exact half_pos (hpos y (htK y hyt))
  refine ⟨⋂ y ∈ (t : Set Y), Uset y, Filter.biInter_mem t.finite_toSet |>.mpr (fun y hy => hUset y (htK y hy)),
    c, hcpos, ?_⟩
  intro x hx y hy
  have hxU : ∀ y ∈ (t : Set Y), x ∈ Uset y := Set.mem_iInter₂.mp hx
  rcases Set.mem_iUnion₂.mp (hcover hy) with ⟨z, hzt, hyz⟩
  have hzt' : z ∈ (t : Set Y) := by simpa using hzt
  have hxUz : x ∈ U z (htK z hzt) := by
    simpa only [Uset, dite_eq_left (htK z hzt)] using hxU z hzt'
  have hGz : G (x₀, z) / 2 < G (x, y) := by
    have hzV : y ∈ V z (htK z hzt) := by
      simpa only [Vset, dite_eq_left (htK z hzt)] using hyz
    exact hUV z (htK z hzt) ⟨hxUz, hzV⟩
  have hcz : c ≤ G (x₀, z) / 2 := by
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z, hzt, rfl⟩)
  exact hcz.trans hGz.le

theorem exists_pos_bounds_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (f : Y → ℝ)
    (hf : Continuous f) (hpos : ∀ p, 0 < f p) : ∃ m M : ℝ, 0 < m ∧ ∀ p, m ≤ f p ∧ f p ≤ M := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨1, 1, one_pos, fun p => (IsEmpty.false p).elim⟩
  · obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    obtain ⟨p₁, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
    exact ⟨f p₀, f p₁, hpos p₀, fun p => ⟨hmin (mem_univ p), hmax (mem_univ p)⟩⟩

end Continuous
end Topology
end DifferentialGeometry

end

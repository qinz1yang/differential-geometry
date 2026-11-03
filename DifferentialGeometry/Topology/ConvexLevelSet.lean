module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Analysis.Convex.LevelSet

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_mem_interior_fiber_of_convex {C : Set E} (hC : Convex ℝ C)
    (hinter : (interior C).Nonempty) {f : E → ℝ} (hf : Continuous f) {r : ℝ}
    (hbelow : ∃ x ∈ C, f x < r) (habove : ∃ y ∈ C, r < f y) :
    ∃ x ∈ interior C, f x = r := by
  exact Convex.exists_mem_interior_eq_of_exists_lt_of_lt
    hC hinter hf hbelow habove

theorem exists_mem_interior_preimage_Ioo_of_convex {C : Set E} (hC : Convex ℝ C)
    (hinter : (interior C).Nonempty) {f : E → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hbelow : ∃ x ∈ C, f x < b) (habove : ∃ y ∈ C, a < f y) :
    ∃ x ∈ interior C, f x ∈ Ioo a b := by
  obtain ⟨x, hx, hxb⟩ := hbelow
  obtain ⟨y, hy, hay⟩ := habove
  rcases lt_trichotomy (f x) (f y) with hxy | hxy | hyx
  · have hleft : max (f x) a < min (f y) b := by
      rw [max_lt_iff]
      exact ⟨lt_min hxy hxb, lt_min hay hab⟩
    obtain ⟨r, hrleft, hrright⟩ := exists_between hleft
    have hxr : f x < r := (le_max_left _ _).trans_lt hrleft
    have har : a < r := (le_max_right _ _).trans_lt hrleft
    have hry : r < f y := hrright.trans_le (min_le_left _ _)
    have hrb : r < b := hrright.trans_le (min_le_right _ _)
    obtain ⟨z, hz, hzr⟩ :=
      Convex.exists_mem_interior_eq_of_exists_lt_of_lt
        hC hinter hf ⟨x, hx, hxr⟩ ⟨y, hy, hry⟩
    exact ⟨z, hz, by rw [hzr]; exact ⟨har, hrb⟩⟩
  · have hax : a < f x := by linarith [hay, hxy]
    have hxb' : f x < b := hxb
    by_cases hne : ∃ z ∈ C, f z ≠ f x
    · obtain ⟨z, hz, hzx⟩ := hne
      rcases lt_or_gt_of_ne hzx with hzxlt | hzxgt
      · have hleft : max (f z) a < min (f x) b := by
          rw [max_lt_iff]
          exact ⟨lt_min hzxlt (hzxlt.trans hxb'), lt_min hax hab⟩
        obtain ⟨r, hrleft, hrright⟩ := exists_between hleft
        have hzr : f z < r := (le_max_left _ _).trans_lt hrleft
        have har : a < r := (le_max_right _ _).trans_lt hrleft
        have hrx : r < f x := hrright.trans_le (min_le_left _ _)
        have hrb : r < b := hrright.trans_le (min_le_right _ _)
        obtain ⟨w, hw, hwr⟩ :=
          Convex.exists_mem_interior_eq_of_exists_lt_of_lt
            hC hinter hf ⟨z, hz, hzr⟩ ⟨x, hx, hrx⟩
        exact ⟨w, hw, by rw [hwr]; exact ⟨har, hrb⟩⟩
      · have hleft : max (f x) a < min (f z) b := by
          rw [max_lt_iff]
          exact ⟨lt_min hzxgt hxb', lt_min (hax.trans hzxgt) hab⟩
        obtain ⟨r, hrleft, hrright⟩ := exists_between hleft
        have hxr : f x < r := (le_max_left _ _).trans_lt hrleft
        have har : a < r := (le_max_right _ _).trans_lt hrleft
        have hrz : r < f z := hrright.trans_le (min_le_left _ _)
        have hrb : r < b := hrright.trans_le (min_le_right _ _)
        obtain ⟨w, hw, hwr⟩ :=
          Convex.exists_mem_interior_eq_of_exists_lt_of_lt
            hC hinter hf ⟨x, hx, hxr⟩ ⟨z, hz, hrz⟩
        exact ⟨w, hw, by rw [hwr]; exact ⟨har, hrb⟩⟩
    · push Not at hne
      obtain ⟨w, hw⟩ := hinter
      exact ⟨w, hw, by rw [hne w (interior_subset hw)]; exact ⟨hax, hxb⟩⟩
  · have hax : a < f x := by linarith [hay, hyx]
    have hxb' : f x < b := hxb
    by_cases hne : ∃ z ∈ C, f z ≠ f x
    · obtain ⟨z, hz, hzx⟩ := hne
      rcases lt_or_gt_of_ne hzx with hzxlt | hzxgt
      · have hleft : max (f z) a < min (f x) b := by
          rw [max_lt_iff]
          exact ⟨lt_min hzxlt (hzxlt.trans hxb'), lt_min hax hab⟩
        obtain ⟨r, hrleft, hrright⟩ := exists_between hleft
        have hzr : f z < r := (le_max_left _ _).trans_lt hrleft
        have har : a < r := (le_max_right _ _).trans_lt hrleft
        have hrx : r < f x := hrright.trans_le (min_le_left _ _)
        have hrb : r < b := hrright.trans_le (min_le_right _ _)
        obtain ⟨w, hw, hwr⟩ :=
          Convex.exists_mem_interior_eq_of_exists_lt_of_lt
            hC hinter hf ⟨z, hz, hzr⟩ ⟨x, hx, hrx⟩
        exact ⟨w, hw, by rw [hwr]; exact ⟨har, hrb⟩⟩
      · have hleft : max (f x) a < min (f z) b := by
          rw [max_lt_iff]
          exact ⟨lt_min hzxgt hxb', lt_min (hax.trans hzxgt) hab⟩
        obtain ⟨r, hrleft, hrright⟩ := exists_between hleft
        have hxr : f x < r := (le_max_left _ _).trans_lt hrleft
        have har : a < r := (le_max_right _ _).trans_lt hrleft
        have hrz : r < f z := hrright.trans_le (min_le_left _ _)
        have hrb : r < b := hrright.trans_le (min_le_right _ _)
        obtain ⟨w, hw, hwr⟩ :=
          Convex.exists_mem_interior_eq_of_exists_lt_of_lt
            hC hinter hf ⟨x, hx, hxr⟩ ⟨z, hz, hrz⟩
        exact ⟨w, hw, by rw [hwr]; exact ⟨har, hrb⟩⟩
    · push Not at hne
      obtain ⟨w, hw⟩ := hinter
      exact ⟨w, hw, by rw [hne w (interior_subset hw)]; exact ⟨hax, hxb⟩⟩
end DifferentialGeometry.Topology

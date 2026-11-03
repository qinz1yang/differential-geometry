module

public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry

theorem eq_zero_of_ordered_pair_components_fin3
    (T : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (h_anti_first : forall i j k l, T j i k l = -T i j k l)
    (h_anti_last : forall i j k l, T i j l k = -T i j k l)
    (h_components : forall i j k l, i < j -> k < l -> T i j k l = 0) :
    forall i j k l, T i j k l = 0 := by
  intro i j k l
  by_cases hij_eq : i = j
  · subst j
    have h := h_anti_first i i k l
    linarith
  by_cases hkl_eq : k = l
  · subst l
    have h := h_anti_last i j k k
    linarith
  rcases lt_or_gt_of_ne hij_eq with hij_lt | hji_lt
  · rcases lt_or_gt_of_ne hkl_eq with hkl_lt | hlk_lt
    · exact h_components i j k l hij_lt hkl_lt
    · have hlast := h_anti_last i j l k
      have h0 := h_components i j l k hij_lt hlk_lt
      linarith
  · rcases lt_or_gt_of_ne hkl_eq with hkl_lt | hlk_lt
    · have hfirst := h_anti_first j i k l
      have h0 := h_components j i k l hji_lt hkl_lt
      linarith
    · have hfirst := h_anti_first j i k l
      have hlast := h_anti_last j i l k
      have h0 := h_components j i l k hji_lt hlk_lt
      linarith

end DifferentialGeometry

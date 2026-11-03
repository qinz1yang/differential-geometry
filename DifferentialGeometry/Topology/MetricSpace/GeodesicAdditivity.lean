module

public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

open Set
open scoped ENNReal

namespace DifferentialGeometry.Topology

theorem edist_eq_of_eq_edist_of_le_triangle_of_triangle {X : Type*}
    (edist : X → X → ℝ≥0∞)
    (htri : ∀ x y z : X, edist x z ≤ edist x y + edist y z)
    (p : X) (γ : ℝ → X) {T : ℝ} (hT : 0 < T)
    (hprefix : ∀ t ∈ Ioc 0 T, edist p (γ t) ≤ ENNReal.ofReal t)
    (hpair : ∀ s ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, s ≤ t →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (t - s))
    (hend : edist p (γ T) = ENNReal.ofReal T) :
    (∀ t ∈ Ioc 0 T, edist p (γ t) = ENNReal.ofReal t) ∧
      ∀ s ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, s ≤ t →
        edist (γ s) (γ t) = ENNReal.ofReal (t - s) := by
  have hsum (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      ENNReal.ofReal t = ENNReal.ofReal s + ENNReal.ofReal (t - s) :=
    (congrArg ENNReal.ofReal (by ring : t = s + (t - s))).trans
      (ENNReal.ofReal_add hs (sub_nonneg.mpr hst))
  have hprefixEq (t : ℝ) (ht : t ∈ Ioc 0 T) :
      edist p (γ t) = ENNReal.ofReal t := by
    have htri' := htri p (γ t) (γ T)
    rw [hend, hsum t T ht.1.le ht.2] at htri'
    have hupper := hpair t ht T ⟨hT, le_rfl⟩ ht.2
    have htri'' : ENNReal.ofReal t + ENNReal.ofReal (T - t) ≤
        edist p (γ t) + ENNReal.ofReal (T - t) :=
      htri'.trans (add_le_add le_rfl hupper)
    exact le_antisymm (hprefix t ht)
      ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htri'')
  have hpairEq (s : ℝ) (hs : s ∈ Ioc 0 T) (t : ℝ) (ht : t ∈ Ioc 0 T)
      (hst : s ≤ t) : edist (γ s) (γ t) = ENNReal.ofReal (t - s) := by
    have htri' := htri p (γ s) (γ t)
    rw [hprefixEq t ht, hprefixEq s hs, hsum s t hs.1.le hst] at htri'
    exact le_antisymm (hpair s hs t ht hst)
      ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htri')
  exact ⟨hprefixEq, hpairEq⟩

theorem edist_eq_of_eq_edist_of_le_triangle_Ioc {X : Type*} [PseudoEMetricSpace X]
    (p : X) (γ : ℝ → X) {T : ℝ} (hT : 0 < T)
    (hprefix : ∀ t ∈ Ioc 0 T, edist p (γ t) ≤ ENNReal.ofReal t)
    (hpair : ∀ s ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, s ≤ t →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (t - s))
    (hend : edist p (γ T) = ENNReal.ofReal T) :
    (∀ t ∈ Ioc 0 T, edist p (γ t) = ENNReal.ofReal t) ∧
      ∀ s ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, s ≤ t →
        edist (γ s) (γ t) = ENNReal.ofReal (t - s) :=
  edist_eq_of_eq_edist_of_le_triangle_of_triangle (fun x y => edist x y)
    edist_triangle p γ hT hprefix hpair hend

theorem edist_eq_of_eq_edist_of_le_triangle {X : Type*} [PseudoEMetricSpace X]
    (p : X) (γ : ℝ → X) {T : ℝ} (hT : 0 < T)
    (hprefix : ∀ t ∈ Icc 0 T, edist p (γ t) ≤ ENNReal.ofReal t)
    (hpair : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (t - s))
    (hend : edist p (γ T) = ENNReal.ofReal T) :
    (∀ t ∈ Icc 0 T, edist p (γ t) = ENNReal.ofReal t) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        edist (γ s) (γ t) = ENNReal.ofReal (t - s) := by
  have hmain := edist_eq_of_eq_edist_of_le_triangle_Ioc p γ hT
    (fun t ht => hprefix t ⟨ht.1.le, ht.2⟩)
    (fun s hs t ht hst => hpair s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩ hst)
    hend
  have hprefixZero : edist p (γ 0) = ENNReal.ofReal 0 :=
    le_antisymm (by simpa using hprefix 0 ⟨le_rfl, hT.le⟩) (by simp)
  refine ⟨?_, ?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact hprefixZero
    · exact hmain.1 t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
  · intro s hs t ht hst
    by_cases hs0 : s = 0
    · subst s
      have htprefix : edist p (γ t) = ENNReal.ofReal t := by
        by_cases ht0 : t = 0
        · subst t
          exact hprefixZero
        · exact hmain.1 t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
      have htri := edist_triangle p (γ 0) (γ t)
      rw [htprefix, hprefixZero, ENNReal.ofReal_zero, zero_add] at htri
      exact le_antisymm (by simpa only [sub_zero] using hpair 0 ⟨le_rfl, hT.le⟩ t ht hst)
        (by simpa only [sub_zero] using htri)
    · have hsT : s ∈ Ioc 0 T :=
        ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
      have htT : t ∈ Ioc 0 T := ⟨lt_of_lt_of_le hsT.1 hst, ht.2⟩
      exact hmain.2 s hsT t htT hst

end DifferentialGeometry.Topology

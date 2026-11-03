module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.WithBotTop

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.ODE

theorem le_add_of_forall_lt {f : ℝ → ℝ} {a t C X : ℝ} (hat : a ≤ t) (hC : 0 ≤ C)
    (hstep : ∀ s ∈ Icc a t, (∀ u ∈ Ioo s t, f u < X) → f s ≤ f t + C * (t - s))
    (hleft : ∀ s ∈ Ioc a t, f s < X → ∃ s₁ ∈ Ico a s, ∀ u ∈ Icc s₁ s, f u < X)
    (hmargin : f t + C * (t - a) < X) :
    ∀ s ∈ Icc a t, f s ≤ f t + C * (t - s) := by
  let S : Set ℝ := {s | a ≤ s ∧ s ≤ t ∧ ∀ s' ∈ Icc s t, f s' < X}
  have htS : t ∈ S := by
    refine ⟨hat, le_rfl, fun s' hs' => ?_⟩
    have h : s' = t := le_antisymm hs'.2 hs'.1
    rw [h]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hC (sub_nonneg.mpr hat))) hmargin
  have hne : S.Nonempty := ⟨t, htS⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1⟩
  have hastar : a ≤ sInf S := le_csInf hne fun s hs => hs.1
  have hstart : sInf S ≤ t := csInf_le hbdd htS
  have hup : ∀ s' ∈ Ioc (sInf S) t, f s' < X := by
    intro s' hs'
    obtain ⟨s, hsS, hss'⟩ := exists_lt_of_csInf_lt hne hs'.1
    exact hsS.2.2 s' ⟨hss'.le, hs'.2⟩
  have hmul : C * (t - sInf S) ≤ C * (t - a) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hstar_lt : f (sInf S) < X := by
    have h1 := hstep (sInf S) ⟨hastar, hstart⟩ (fun u hu => hup u ⟨hu.1, hu.2.le⟩)
    linarith only [h1, hmul, hmargin]
  have hstarS : sInf S ∈ S := by
    refine ⟨hastar, hstart, fun s' hs' => ?_⟩
    rcases eq_or_lt_of_le hs'.1 with h | h
    · rwa [← h]
    · exact hup s' ⟨h, hs'.2⟩
  have hstar_eq : sInf S = a := by
    by_contra hne'
    have hlt : a < sInf S := lt_of_le_of_ne hastar (Ne.symm hne')
    obtain ⟨s₁, hs₁, hnear⟩ := hleft (sInf S) ⟨hlt, hstart⟩ hstar_lt
    have hs₁S : s₁ ∈ S := by
      refine ⟨hs₁.1, hs₁.2.le.trans hstart, fun s' hs' => ?_⟩
      rcases le_or_gt s' (sInf S) with h | h
      · exact hnear s' ⟨hs'.1, h⟩
      · exact hup s' ⟨h, hs'.2⟩
    have hle := csInf_le hbdd hs₁S
    linarith only [hle, hs₁.2]
  intro s hs
  refine hstep s hs (fun u hu => ?_)
  exact hup u ⟨by rw [hstar_eq]; exact hs.1.trans_lt hu.1, hu.2.le⟩

theorem le_add_of_forall_lt_ennreal {f : ℝ → ℝ≥0∞} {a t C : ℝ} {X : ℝ≥0∞}
    (hat : a ≤ t) (hC : 0 ≤ C)
    (hstep : ∀ s ∈ Icc a t, (∀ u ∈ Ioo s t, f u < X) →
      f s ≤ f t + ENNReal.ofReal (C * (t - s)))
    (hleft : ∀ s ∈ Ioc a t, f s < X → ∃ s₁ ∈ Ico a s, ∀ u ∈ Icc s₁ s, f u < X)
    (hmargin : f t + ENNReal.ofReal (C * (t - a)) < X) :
    ∀ s ∈ Icc a t, f s ≤ f t + ENNReal.ofReal (C * (t - s)) := by
  let S : Set ℝ := {s | a ≤ s ∧ s ≤ t ∧ ∀ s' ∈ Icc s t, f s' < X}
  have htS : t ∈ S := by
    refine ⟨hat, le_rfl, fun s' hs' => ?_⟩
    have h : s' = t := le_antisymm hs'.2 hs'.1
    rw [h]
    exact lt_of_le_of_lt le_self_add hmargin
  have hne : S.Nonempty := ⟨t, htS⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1⟩
  have hastar : a ≤ sInf S := le_csInf hne fun s hs => hs.1
  have hstart : sInf S ≤ t := csInf_le hbdd htS
  have hup : ∀ s' ∈ Ioc (sInf S) t, f s' < X := by
    intro s' hs'
    obtain ⟨s, hsS, hss'⟩ := exists_lt_of_csInf_lt hne hs'.1
    exact hsS.2.2 s' ⟨hss'.le, hs'.2⟩
  have hmul : C * (t - sInf S) ≤ C * (t - a) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hstar_lt : f (sInf S) < X := by
    have h1 := hstep (sInf S) ⟨hastar, hstart⟩ (fun u hu => hup u ⟨hu.1, hu.2.le⟩)
    exact lt_of_le_of_lt (h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hmul)))
      hmargin
  have hstarS : sInf S ∈ S := by
    refine ⟨hastar, hstart, fun s' hs' => ?_⟩
    rcases eq_or_lt_of_le hs'.1 with h | h
    · rwa [← h]
    · exact hup s' ⟨h, hs'.2⟩
  have hstar_eq : sInf S = a := by
    by_contra hne'
    have hlt : a < sInf S := lt_of_le_of_ne hastar (Ne.symm hne')
    obtain ⟨s₁, hs₁, hnear⟩ := hleft (sInf S) ⟨hlt, hstart⟩ hstar_lt
    have hs₁S : s₁ ∈ S := by
      refine ⟨hs₁.1, hs₁.2.le.trans hstart, fun s' hs' => ?_⟩
      rcases le_or_gt s' (sInf S) with h | h
      · exact hnear s' ⟨hs'.1, h⟩
      · exact hup s' ⟨h, hs'.2⟩
    have hle := csInf_le hbdd hs₁S
    linarith only [hle, hs₁.2]
  intro s hs
  refine hstep s hs (fun u hu => ?_)
  exact hup u ⟨by rw [hstar_eq]; exact hs.1.trans_lt hu.1, hu.2.le⟩

end DifferentialGeometry.Analysis.ODE

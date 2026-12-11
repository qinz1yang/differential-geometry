module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def timeFold (a b α β : ℝ) (t : ℝ) : ℝ :=
  t - (t - α) * Real.smoothTransition ((a - t) / (a - α))
    + (β - t) * Real.smoothTransition ((t - b) / (β - b))

private theorem contDiff_timeFold (a b α β : ℝ) : ContDiff ℝ ∞ (timeFold a b α β) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (a - t) / (a - α)) :=
    (contDiff_const.sub contDiff_id).div_const (a - α)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((a - t) / (a - α))) :=
    Real.smoothTransition.contDiff.comp h1
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => (t - b) / (β - b)) :=
    (contDiff_id.sub contDiff_const).div_const (β - b)
  have h4 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t - b) / (β - b))) :=
    Real.smoothTransition.contDiff.comp h3
  have h5 : ContDiff ℝ ∞
      (fun t : ℝ => t - (t - α) * Real.smoothTransition ((a - t) / (a - α))) :=
    contDiff_id.sub ((contDiff_id.sub contDiff_const).mul h2)
  have h6 : ContDiff ℝ ∞
      (fun t : ℝ => (β - t) * Real.smoothTransition ((t - b) / (β - b))) :=
    (contDiff_const.sub contDiff_id).mul h4
  unfold timeFold
  exact h5.add h6

private theorem timeFold_eq_self {a b α β t : ℝ} (hα : α < a) (hβ : b < β)
    (ht : t ∈ Icc a b) : timeFold a b α β t = t := by
  have h1 : (a - t) / (a - α) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (sub_nonneg.mpr hα.le)
  have h2 : (t - b) / (β - b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (sub_nonneg.mpr hβ.le)
  rw [timeFold, Real.smoothTransition.zero_of_nonpos h1,
    Real.smoothTransition.zero_of_nonpos h2]
  simp only [mul_zero, add_zero, sub_zero]

private theorem timeFold_mem_Icc {a b α β t : ℝ} (hα : α < a) (hab : a ≤ b) (hβ : b < β) :
    timeFold a b α β t ∈ Icc α β := by
  have ha : 0 < a - α := sub_pos.mpr hα
  have hb : 0 < β - b := sub_pos.mpr hβ
  have hT1nn := Real.smoothTransition.nonneg ((a - t) / (a - α))
  have hT1le := Real.smoothTransition.le_one ((a - t) / (a - α))
  have hT2nn := Real.smoothTransition.nonneg ((t - b) / (β - b))
  have hT2le := Real.smoothTransition.le_one ((t - b) / (β - b))
  rcases le_total t α with ht | ht
  · have h2 : (t - b) / (β - b) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.trans (hα.le.trans hab))) hb.le
    have h1 : 1 ≤ (a - t) / (a - α) :=
      (le_div_iff₀ ha).mpr (by simpa only [one_mul] using sub_le_sub_left ht a)
    rw [timeFold, Real.smoothTransition.zero_of_nonpos h2,
      Real.smoothTransition.one_of_one_le h1]
    simp only [mul_one, mul_zero, add_zero, sub_sub_cancel]
    exact ⟨le_rfl, (hα.le.trans hab).trans hβ.le⟩
  · rcases le_total t a with hta | hta
    · have h2 : (t - b) / (β - b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hta.trans hab)) hb.le
      rw [timeFold, Real.smoothTransition.zero_of_nonpos h2]
      simp only [mul_zero, add_zero]
      have h1 : (t - α) * Real.smoothTransition ((a - t) / (a - α)) ≤ t - α :=
        mul_le_of_le_one_right (sub_nonneg.mpr ht) hT1le
      have h1' : 0 ≤ (t - α) * Real.smoothTransition ((a - t) / (a - α)) :=
        mul_nonneg (sub_nonneg.mpr ht) hT1nn
      exact ⟨(sub_sub_cancel t α).symm.trans_le (sub_le_sub_left h1 t),
        (sub_le_self t h1').trans ((hta.trans hab).trans hβ.le)⟩
    · rcases le_total t b with htb | htb
      · have h1 : (a - t) / (a - α) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) ha.le
        have h2 : (t - b) / (β - b) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htb) hb.le
        rw [timeFold, Real.smoothTransition.zero_of_nonpos h1,
          Real.smoothTransition.zero_of_nonpos h2]
        simp only [mul_zero, add_zero, sub_zero]
        exact ⟨hα.le.trans hta, htb.trans hβ.le⟩
      · have h1 : (a - t) / (a - α) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) ha.le
        rw [timeFold, Real.smoothTransition.zero_of_nonpos h1]
        simp only [mul_zero, sub_zero]
        rcases le_total β t with hbt | hbt
        · have h2 : 1 ≤ (t - b) / (β - b) :=
            (le_div_iff₀ hb).mpr (by simpa only [one_mul] using sub_le_sub_right hbt b)
          rw [Real.smoothTransition.one_of_one_le h2]
          simp only [mul_one]
          rw [add_sub_cancel]
          exact ⟨(hα.le.trans hab).trans hβ.le, le_rfl⟩
        · have h2 : (β - t) * Real.smoothTransition ((t - b) / (β - b)) ≤ β - t :=
            mul_le_of_le_one_right (sub_nonneg.mpr hbt) hT2le
          have h2' : 0 ≤ (β - t) * Real.smoothTransition ((t - b) / (β - b)) :=
            mul_nonneg (sub_nonneg.mpr hbt) hT2nn
          exact ⟨((hα.le.trans hab).trans htb).trans (le_add_of_nonneg_right h2'),
            (add_le_add_right h2 t).trans (le_of_eq (add_sub_cancel t β))⟩

theorem exists_globalSmoothExtension_of_smoothOn_superwindow {α β a b : ℝ}
    (hα : α < a) (hab : a ≤ b) (hβ : b < β) {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
      (Icc α β ×ˢ univ))
    (hemb : ∀ t ∈ Icc α β, Function.Injective (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => γ t z))
    (hi : ∀ (x t : ℝ), t ∈ Icc α β →
      deriv (fun y : ℝ => γ t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x ≠ 0) :
    ∃ γtilde : ℝ → ContinuousFreeLoop E,
      (∀ t ∈ Icc a b, γtilde t = γ t) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => γtilde q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ∧
      (∀ t, Function.Injective (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => γtilde t z)) ∧
      (∀ (x t : ℝ), deriv (fun y : ℝ => γtilde t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x ≠ 0) := by
  have hmaps : MapsTo (fun q : ℝ × ℝ => (timeFold a b α β q.1, q.2)) univ
      (Icc α β ×ˢ univ) :=
    fun q _ => ⟨by simpa using timeFold_mem_Icc (t := q.1) hα hab hβ, trivial⟩
  have hfold : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (timeFold a b α β q.1, q.2)) :=
    ((contDiff_timeFold a b α β).comp contDiff_fst).prodMk contDiff_snd
  have hsm : ContDiff ℝ ∞
      (fun q : ℝ × ℝ => γ (timeFold a b α β q.1) (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
    have hcomp := hγ.comp hfold.contDiffOn hmaps
    rw [contDiffOn_univ] at hcomp
    exact hcomp
  refine ⟨fun t => γ (timeFold a b α β t), ?_, hsm, ?_, ?_⟩
  · intro t ht
    change γ (timeFold a b α β t) = γ t
    rw [timeFold_eq_self hα hβ ht]
  · intro t
    change Function.Injective (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => γ (timeFold a b α β t) z)
    exact hemb _ (timeFold_mem_Icc (t := t) hα hab hβ)
  · intro x t
    change deriv (fun y : ℝ => γ (timeFold a b α β t) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x ≠ 0
    exact hi x _ (timeFold_mem_Icc (t := t) hα hab hβ)

end DifferentialGeometry.Analysis

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Closure

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

noncomputable def sInfAscending (S : Set ℝ) : ℕ → ℝ
  | 0 =>
      open Classical in
      if S.Nonempty then sInf S else 0
  | n + 1 =>
      let prev := sInfAscending S n
      open Classical in
      if (S ∩ Set.Ioi prev).Nonempty then sInf (S ∩ Set.Ioi prev) else 0

@[simp] lemma sInfAscending_zero (S : Set ℝ) :
    sInfAscending S 0 =
      (open Classical in if S.Nonempty then sInf S else 0) := rfl

@[simp] lemma sInfAscending_succ (S : Set ℝ) (n : ℕ) :
    sInfAscending S (n + 1) =
      (open Classical in
       if (S ∩ Set.Ioi (sInfAscending S n)).Nonempty then
         sInf (S ∩ Set.Ioi (sInfAscending S n))
       else 0) := rfl

private lemma csInf_mem_of_finite_slice
    {T : Set ℝ} (hT_bddBelow : BddBelow T) (a : ℝ) (ha : a ∈ T)
    (hT_slice_fin : Set.Finite (T ∩ Set.Iic a)) :
    sInf T ∈ T := by
  set Tslice : Set ℝ := T ∩ Set.Iic a
  have hTslice_nonempty : Tslice.Nonempty := ⟨a, ha, le_refl a⟩
  have h_csInf_in_slice : sInf Tslice ∈ Tslice :=
    hTslice_nonempty.csInf_mem hT_slice_fin
  have h_lb : ∀ x ∈ T, sInf Tslice ≤ x := by
    intro x hx
    by_cases hxa : x ≤ a
    · exact csInf_le hT_slice_fin.bddBelow ⟨hx, hxa⟩
    · push Not at hxa
      have h_le_a : sInf Tslice ≤ a :=
        csInf_le hT_slice_fin.bddBelow ⟨ha, le_refl a⟩
      linarith
  have h_eq : sInf T = sInf Tslice := by
    apply le_antisymm
    · exact csInf_le hT_bddBelow h_csInf_in_slice.1
    · exact le_csInf ⟨a, ha⟩ h_lb
  rw [h_eq]
  exact h_csInf_in_slice.1

private lemma inter_Ioi_infinite
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (t : ℝ) :
    (S ∩ Set.Ioi t).Infinite := by
  intro h_fin
  apply h_inf
  have h_below_fin : Set.Finite {x : ℝ | x ∈ S ∧ x ≤ t} := hfin t
  have h_S_eq :
      S = {x : ℝ | x ∈ S ∧ x ≤ t} ∪ (S ∩ Set.Ioi t) := by
    ext x
    constructor
    · intro hx
      by_cases hle : x ≤ t
      · left; exact ⟨hx, hle⟩
      · right; exact ⟨hx, lt_of_not_ge hle⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hx
      · exact hx
  rw [h_S_eq]
  exact h_below_fin.union h_fin

private lemma sInf_inter_Ioi_mem
    (S : Set ℝ) (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (t : ℝ)
    (h_nonempty : (S ∩ Set.Ioi t).Nonempty) :
    sInf (S ∩ Set.Ioi t) ∈ S ∩ Set.Ioi t := by
  obtain ⟨a, ha_S, ha_gt⟩ := h_nonempty
  set T : Set ℝ := S ∩ Set.Ioi t
  have ha_T : a ∈ T := ⟨ha_S, ha_gt⟩
  have hT_bddBelow : BddBelow T := by
    refine ⟨t, ?_⟩
    intro x hx
    exact (Set.mem_Ioi.mp hx.2).le
  have hT_slice_fin : Set.Finite (T ∩ Set.Iic a) := by
    apply (hfin a).subset
    rintro x ⟨⟨hx_S, _⟩, hx_a⟩
    exact ⟨hx_S, hx_a⟩
  exact csInf_mem_of_finite_slice hT_bddBelow a ha_T hT_slice_fin

lemma sInfAscending_mem_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (hS_bdd : BddBelow S)
    (n : ℕ) :
    sInfAscending S n ∈ S := by
  induction n with
  | zero =>
      rw [sInfAscending_zero, ite_eq_left h_inf.nonempty]
      obtain ⟨a, ha_S⟩ := h_inf.nonempty
      exact csInf_mem_of_finite_slice hS_bdd a ha_S (hfin a)
  | succ n ih =>
      rw [sInfAscending_succ]
      have h_inter_inf : (S ∩ Set.Ioi (sInfAscending S n)).Infinite :=
        inter_Ioi_infinite S h_inf hfin (sInfAscending S n)
      rw [ite_eq_left h_inter_inf.nonempty]
      exact (sInf_inter_Ioi_mem S hfin (sInfAscending S n) h_inter_inf.nonempty).1

lemma sInfAscending_strictMono_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) :
    StrictMono (sInfAscending S) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [sInfAscending_succ]
  have h_inter_inf : (S ∩ Set.Ioi (sInfAscending S n)).Infinite :=
    inter_Ioi_infinite S h_inf hfin (sInfAscending S n)
  rw [ite_eq_left h_inter_inf.nonempty]
  exact (sInf_inter_Ioi_mem S hfin (sInfAscending S n) h_inter_inf.nonempty).2

lemma sInfAscending_tendsto_atTop_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (hS_bdd : BddBelow S) :
    Tendsto (sInfAscending S) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  have h_strictMono := sInfAscending_strictMono_of_finite_Iic S h_inf hfin
  have h_mem := sInfAscending_mem_of_finite_Iic S h_inf hfin hS_bdd
  set Sbelow : Set ℝ := {lam | lam ∈ S ∧ lam ≤ N}
  have hSbelow_fin : Set.Finite Sbelow := hfin N
  refine ⟨hSbelow_fin.toFinset.card, ?_⟩
  intro n hn
  by_contra h_not
  push Not at h_not
  have h_le_N : ∀ k ≤ n, sInfAscending S k ≤ N := by
    intro k hk
    have h_mono : sInfAscending S k ≤ sInfAscending S n :=
      h_strictMono.monotone hk
    linarith
  have h_in_Sbelow : ∀ k ≤ n, sInfAscending S k ∈ Sbelow := by
    intro k hk
    exact ⟨h_mem k, h_le_N k hk⟩
  classical
  have h_card_le_fin : n + 1 ≤ hSbelow_fin.toFinset.card := by
    have h_inj_to_finset : ∀ k : Fin (n + 1),
        sInfAscending S k.val ∈ hSbelow_fin.toFinset := by
      intro k
      rw [Set.Finite.mem_toFinset]
      exact h_in_Sbelow k.val (Nat.lt_succ_iff.mp k.isLt)
    let g' : Fin (n + 1) → hSbelow_fin.toFinset := fun k =>
      ⟨sInfAscending S k.val, h_inj_to_finset k⟩
    have hg'_inj : Function.Injective g' := by
      intro a b hab
      have heq : sInfAscending S a.val = sInfAscending S b.val :=
        Subtype.mk_eq_mk.mp hab
      exact Fin.ext (h_strictMono.injective heq)
    have h_card := Fintype.card_le_of_injective g' hg'_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at h_card
    exact h_card
  omega

theorem exists_strictMono_enumeration_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (hS_bdd : BddBelow S) :
    ∃ e : ℕ → ℝ, (∀ n, e n ∈ S) ∧ StrictMono e ∧ Tendsto e atTop atTop :=
  ⟨sInfAscending S,
    sInfAscending_mem_of_finite_Iic S h_inf hfin hS_bdd,
    sInfAscending_strictMono_of_finite_Iic S h_inf hfin,
    sInfAscending_tendsto_atTop_of_finite_Iic S h_inf hfin hS_bdd⟩

end Spectral
end Analysis
end DifferentialGeometry

end

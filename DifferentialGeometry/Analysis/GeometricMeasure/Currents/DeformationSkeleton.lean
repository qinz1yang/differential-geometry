/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LipschitzPushforwardConvergence
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.PushforwardHomotopy
public import DifferentialGeometry.Analysis.GeometricMeasure.Deformation.PolyhedralSkeleton
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.Slicing
public import DifferentialGeometry.Analysis.Calculus.DiniComparison

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Deformation
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
open DifferentialGeometry.Analysis.Calculus


 
 
private theorem skeleton_facts :
    ∀ (m ℓ : ℕ) (a : Eucl (m + 1 + ℓ)), (∀ i, 1 / 4 < a i ∧ a i < 3 / 4) → ∀ La : Set (Eucl (m + 1 + ℓ)), La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧ ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} → IsClosed La ∧ (∀ (J : Finset (Fin (m + 1 + ℓ))) (c : Eucl (m + 1 + ℓ)), m + 2 ≤ J.card → (∀ i ∈ J, c i = a i) → c ∈ La) ∧ ∀ (J : Finset (Fin (m + 1 + ℓ))) (c x y : Eucl (m + 1 + ℓ)) (s : ℝ), (∀ i ∈ J, c i = a i) → (∀ i ∉ J, c i = 0 ∨ c i = 1) → (∀ i ∉ J, x i = c i) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → 0 < s → (∀ i, y i - c i = s * (x i - c i)) → y ∈ La → x ∈ La := by
  intro m ℓ a ha La hLa
  refine ⟨?_, ?_, ?_⟩
  · have hLa' : La = ⋃ J ∈ {J : Finset (Fin (m + 1 + ℓ)) | J.card = m + 2},
        ⋂ i ∈ J, (fun y : Eucl (m + 1 + ℓ) => y i - a i) ⁻¹' range ((↑) : ℤ → ℝ) := by
      rw [hLa]
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, mem_range, exists_prop]
      exact exists_congr fun J => and_congr_right fun _ =>
        forall₂_congr fun i _ => exists_congr fun k => eq_comm
    rw [hLa']
    refine (toFinite _).isClosed_biUnion fun J _ => isClosed_biInter fun i _ => ?_
    exact Real.isClosed_range_intCast.preimage (by fun_prop)
  · intro J c hJ hc
    obtain ⟨J', hJ'J, hJ'⟩ := Finset.exists_subset_card_eq hJ
    rw [hLa]
    exact ⟨J', hJ', fun i hi => ⟨0, by rw [hc i (hJ'J hi), sub_self, Int.cast_zero]⟩⟩
  · intro J c x y s hcJ hc01 hxc hy hs hyx hyLa
    rw [hLa] at hyLa ⊢
    obtain ⟨J', hJ', hyJ'⟩ := hyLa
    refine ⟨J', hJ', fun i hi => ⟨0, ?_⟩⟩
    obtain ⟨k, hk⟩ := hyJ' i hi
    obtain ⟨ha1, ha2⟩ := ha i
    obtain ⟨hy0, hy1⟩ := hy i
    
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < k := by linarith
      have h2 : (k : ℝ) < 1 := by linarith
      have h1' : -1 < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero] at hk
    rw [Int.cast_zero]
    have h := hyx i
    by_cases hiJ : i ∈ J
    · rw [hcJ i hiJ, hk] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hs.ne'
    · rw [hxc i hiJ, sub_self, mul_zero] at h
      rcases hc01 i hiJ with h0 | h0 <;> linarith

 
private theorem cube_retraction_construction :
    ∀ m ℓ : ℕ, 1 ≤ ℓ → ∀ a : Eucl (m + 1 + ℓ), (∀ i, 1 / 4 < a i ∧ a i < 3 / 4) →
      ∀ La : Set (Eucl (m + 1 + ℓ)),
        La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧
          ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} →
        ∃ ψ₀ : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ),
          (∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La →
            (∀ i, 0 ≤ ψ₀ x i ∧ ψ₀ x i ≤ 1) ∧
              ∃ I : Finset (Fin (m + 1 + ℓ)), I.card = ℓ ∧ ∀ i ∈ I, ψ₀ x i = 0 ∨ ψ₀ x i = 1) ∧
          (∀ x x' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La →
            (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → x' ∉ La → (∀ i, ∃ k : ℤ, x' i - x i = k) →
              ∀ i, ψ₀ x' i - ψ₀ x i = x' i - x i) ∧
          (∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La →
            (∃ I : Finset (Fin (m + 1 + ℓ)), I.card = ℓ ∧ ∀ i ∈ I, x i = 0 ∨ x i = 1) →
              ψ₀ x = x) ∧
          ∀ (J : Finset (Fin (m + 1 + ℓ))) (c x y : Eucl (m + 1 + ℓ)) (s : ℝ), m + 2 ≤ J.card →
            (∀ i ∈ J, c i = a i) → (∀ i ∉ J, c i = 0 ∨ c i = 1) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
            x ∉ La → (∀ i ∉ J, x i = c i) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → 0 < s →
            (∀ i, y i - c i = s * (x i - c i)) → (∃ i ∈ J, y i = 0 ∨ y i = 1) → ψ₀ y = ψ₀ x := by
  intro m ℓ _ a ha La hLa
  classical
  
  
  obtain ⟨-, -, hcone⟩ := skeleton_facts m ℓ a ha La hLa
  have ha1 : ∀ i, 0 < a i := fun i => by linarith [(ha i).1]
  have ha2 : ∀ i, 0 < 1 - a i := fun i => by linarith [(ha i).2]
  
  obtain ⟨Jx, hJx⟩ : ∃ Jx : Eucl (m + 1 + ℓ) → Finset (Fin (m + 1 + ℓ)),
      ∀ y i, i ∈ Jx y ↔ (0 < y i ∧ y i < 1) :=
    ⟨fun y => Finset.univ.filter (fun i => 0 < y i ∧ y i < 1), fun y i => by simp⟩
  have hoff01 : ∀ y : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ y i ∧ y i ≤ 1) → ∀ i, i ∉ Jx y →
      y i = 0 ∨ y i = 1 := by
    intro y hy i hi
    rw [hJx] at hi
    rcases (hy i).1.lt_or_eq with h0 | h0
    · exact Or.inr (le_antisymm (hy i).2 (not_lt.1 fun h1 => hi ⟨h0, h1⟩))
    · exact Or.inl h0.symm
  
  obtain ⟨N, hNle, hNex⟩ : ∃ N : Eucl (m + 1 + ℓ) → ℝ,
      (∀ y, ∀ i ∈ Jx y, max ((y i - a i) / (1 - a i)) ((a i - y i) / a i) ≤ N y) ∧
      (∀ y, (Jx y).Nonempty → ∃ i ∈ Jx y,
        N y = max ((y i - a i) / (1 - a i)) ((a i - y i) / a i)) := by
    refine ⟨fun y => if h : (Jx y).Nonempty then
      (Jx y).sup' h (fun i => max ((y i - a i) / (1 - a i)) ((a i - y i) / a i)) else 0, ?_, ?_⟩
    · intro y i hi
      have h : (Jx y).Nonempty := ⟨i, hi⟩
      simp only [dite_eq_left h]
      exact Finset.le_sup' (fun i => max ((y i - a i) / (1 - a i)) ((a i - y i) / a i)) hi
    · intro y h
      obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' h
        (fun i => max ((y i - a i) / (1 - a i)) ((a i - y i) / a i))
      exact ⟨i, hi, by simp only [dite_eq_left h]; exact he⟩
  
  
  obtain ⟨R, hRa, hRn⟩ : ∃ R : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ),
      (∀ y, ((∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y ∉ La ∧ m + 2 ≤ (Jx y).card) →
        ∀ i, R y i = if i ∈ Jx y then a i + (y i - a i) / N y else y i) ∧
      (∀ y, ¬((∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y ∉ La ∧ m + 2 ≤ (Jx y).card) → R y = y) := by
    refine ⟨fun y => if ((∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y ∉ La ∧ m + 2 ≤ (Jx y).card) then
      WithLp.toLp 2 (fun i => if i ∈ Jx y then a i + (y i - a i) / N y else y i) else y, ?_, ?_⟩
    · intro y hy i
      dsimp only
      rw [ite_eq_left hy]
    · intro y hy
      dsimp only
      rw [ite_eq_right hy]
  
  have step : ∀ y, ((∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y ∉ La ∧ m + 2 ≤ (Jx y).card) →
      0 < N y ∧ (∀ i, 0 ≤ R y i ∧ R y i ≤ 1) ∧ R y ∉ La ∧ (Jx (R y)).card + 1 ≤ (Jx y).card := by
    intro y hact
    have hRi := hRa y hact
    obtain ⟨hyC, hyL, hyJ⟩ := hact
    
    have hNpos : 0 < N y := by
      by_contra hle
      rw [not_lt] at hle
      apply hyL
      rw [hLa]
      obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq hyJ
      refine ⟨J', hJ'card, fun i hi => ⟨0, ?_⟩⟩
      have hi' := hJ'sub hi
      have h := (hNle y i hi').trans hle
      have h1 : (y i - a i) / (1 - a i) ≤ 0 := (le_max_left _ _).trans h
      have h2 : (a i - y i) / a i ≤ 0 := (le_max_right _ _).trans h
      rw [div_le_iff₀ (ha2 i), zero_mul] at h1
      rw [div_le_iff₀ (ha1 i), zero_mul] at h2
      simp only [Int.cast_zero]
      linarith
    have hbd : ∀ i ∈ Jx y, 0 ≤ a i + (y i - a i) / N y ∧ a i + (y i - a i) / N y ≤ 1 := by
      intro i hi
      have h := hNle y i hi
      have h1 : (y i - a i) / (1 - a i) ≤ N y := (le_max_left _ _).trans h
      have h2 : (a i - y i) / a i ≤ N y := (le_max_right _ _).trans h
      rw [div_le_iff₀ (ha2 i)] at h1
      rw [div_le_iff₀ (ha1 i)] at h2
      constructor
      · have h3 : (a i - y i) / N y ≤ a i := by rw [div_le_iff₀ hNpos]; linarith
        have e : (y i - a i) / N y = -((a i - y i) / N y) := by ring
        linarith
      · have h3 : (y i - a i) / N y ≤ 1 - a i := by rw [div_le_iff₀ hNpos]; linarith
        linarith
    have hRC : ∀ i, 0 ≤ R y i ∧ R y i ≤ 1 := by
      intro i
      rw [hRi]
      split_ifs with hi
      · exact hbd i hi
      · exact hyC i
    
    have hne : (Jx y).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i₀, hi₀, hNi₀⟩ := hNex y hne
    have hext : R y i₀ = 0 ∨ R y i₀ = 1 := by
      rw [hRi, ite_eq_left hi₀]
      rcases max_cases ((y i₀ - a i₀) / (1 - a i₀)) ((a i₀ - y i₀) / a i₀) with ⟨hm, _⟩ | ⟨hm, _⟩
      · right
        rw [hm] at hNi₀
        have h4 : (y i₀ - a i₀) / N y = 1 - a i₀ := by
          rw [div_eq_iff hNpos.ne', hNi₀, mul_comm, div_mul_cancel₀ _ (ha2 i₀).ne']
        linarith
      · left
        rw [hm] at hNi₀
        have h4 : (a i₀ - y i₀) / N y = a i₀ := by
          rw [div_eq_iff hNpos.ne', hNi₀, mul_comm, div_mul_cancel₀ _ (ha1 i₀).ne']
        have e : (y i₀ - a i₀) / N y = -((a i₀ - y i₀) / N y) := by ring
        linarith
    have hsub : Jx (R y) ⊆ (Jx y).erase i₀ := by
      intro i hi
      rw [hJx] at hi
      rw [Finset.mem_erase]
      constructor
      · rintro rfl
        rcases hext with h | h <;> rw [h] at hi <;> linarith [hi.1, hi.2]
      · by_contra hni
        rw [hRi, ite_eq_right hni] at hi
        exact hni ((hJx y i).2 hi)
    have hcard : (Jx (R y)).card + 1 ≤ (Jx y).card := by
      have h5 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hi₀] at h5
      have : 0 < (Jx y).card := Finset.card_pos.2 hne
      omega
    
    have hRL : R y ∉ La := by
      intro hRyL
      apply hyL
      let c : Eucl (m + 1 + ℓ) := WithLp.toLp 2 (fun i => if i ∈ Jx y then a i else y i)
      have hc : ∀ i, c i = if i ∈ Jx y then a i else y i := fun i => rfl
      refine hcone (Jx y) c y (R y) (N y)⁻¹ (fun i hi => by rw [hc, ite_eq_left hi])
        (fun i hi => by rw [hc, ite_eq_right hi]; exact hoff01 y hyC i hi)
        (fun i hi => by rw [hc, ite_eq_right hi]) hRC (inv_pos.2 hNpos) (fun i => ?_) hRyL
      rw [hRi, hc]
      split_ifs with hi
      · ring
      · ring
    exact ⟨hNpos, hRC, hRL, hcard⟩
  
  have iter : ∀ k : ℕ, ∀ y : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ y i ∧ y i ≤ 1) → y ∉ La →
      (∀ i, 0 ≤ R^[k] y i ∧ R^[k] y i ≤ 1) ∧ R^[k] y ∉ La ∧
        ((Jx (R^[k] y)).card ≤ m + 1 ∨ (Jx (R^[k] y)).card + k ≤ (Jx y).card) := by
    intro k
    induction k with
    | zero => intro y hyC hyL; exact ⟨hyC, hyL, Or.inr (by simp)⟩
    | succ k ih =>
      intro y hyC hyL
      obtain ⟨hzC, hzL, hzJ⟩ := ih y hyC hyL
      rw [Function.iterate_succ_apply']
      by_cases hact : ((∀ i, 0 ≤ R^[k] y i ∧ R^[k] y i ≤ 1) ∧ R^[k] y ∉ La ∧
          m + 2 ≤ (Jx (R^[k] y)).card)
      · obtain ⟨-, hC', hL', hJ'⟩ := step _ hact
        refine ⟨hC', hL', ?_⟩
        have := hact.2.2
        omega
      · rw [hRn _ hact]
        refine ⟨hzC, hzL, Or.inl ?_⟩
        by_contra h
        exact hact ⟨hzC, hzL, by omega⟩
  
  have hfinal : ∀ y : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ y i ∧ y i ≤ 1) → y ∉ La →
      (Jx (R^[ℓ] y)).card ≤ m + 1 := by
    intro y hyC hyL
    obtain ⟨-, -, h⟩ := iter ℓ y hyC hyL
    have := Finset.card_le_univ (Jx y)
    rw [Fintype.card_fin] at this
    omega
  refine ⟨R^[ℓ], ?_, ?_, ?_, ?_⟩
  · intro x hx hxL
    obtain ⟨hC, -, -⟩ := iter ℓ x hx hxL
    have hc := hfinal x hx hxL
    refine ⟨hC, ?_⟩
    have hcompl : ℓ ≤ (Finset.univ \ Jx (R^[ℓ] x)).card := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin]; omega
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hcompl
    exact ⟨I, hIcard, fun i hi => hoff01 _ hC i (Finset.mem_sdiff.1 (hIsub hi)).2⟩
  · have stepT : ∀ y y' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ y i ∧ y i ≤ 1) → y ∉ La →
        (∀ i, 0 ≤ y' i ∧ y' i ≤ 1) → y' ∉ La → (∀ i, ∃ k : ℤ, y' i - y i = k) →
        ∀ i, R y' i - R y i = y' i - y i := by
      intro y y' hyC hyL hy'C hy'L hz
      have hsame : ∀ i, (0 < y i ∧ y i < 1) ∨ (0 < y' i ∧ y' i < 1) → y' i = y i := by
        intro i hi
        obtain ⟨k, hk⟩ := hz i
        have hk0 : k = 0 := by
          have hb : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := by
            rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · constructor <;> linarith [(hy'C i).1, (hy'C i).2]
            · constructor <;> linarith [(hyC i).1, (hyC i).2]
          have h1 : (-1 : ℤ) < k := by exact_mod_cast hb.1
          have h2 : k < 1 := by exact_mod_cast hb.2
          omega
        rw [hk0, Int.cast_zero] at hk
        linarith
      have hJeq : Jx y' = Jx y := by
        ext i
        rw [hJx, hJx]
        constructor
        · intro h; rw [← hsame i (Or.inr h)]; exact h
        · intro h; rw [hsame i (Or.inl h)]; exact h
      by_cases hact : ((∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y ∉ La ∧ m + 2 ≤ (Jx y).card)
      · have hact' : ((∀ i, 0 ≤ y' i ∧ y' i ≤ 1) ∧ y' ∉ La ∧ m + 2 ≤ (Jx y').card) :=
          ⟨hy'C, hy'L, by rw [hJeq]; exact hact.2.2⟩
        have hterm : ∀ i ∈ Jx y, max ((y' i - a i) / (1 - a i)) ((a i - y' i) / a i) =
            max ((y i - a i) / (1 - a i)) ((a i - y i) / a i) := by
          intro i hi
          rw [hsame i (Or.inl ((hJx y i).1 hi))]
        have hNeq : N y' = N y := by
          have hne : (Jx y).Nonempty := Finset.card_pos.1 (by have := hact.2.2; omega)
          obtain ⟨i₀, hi₀, h₀⟩ := hNex y hne
          obtain ⟨i₁, hi₁, h₁⟩ := hNex y' (by rw [hJeq]; exact hne)
          rw [hJeq] at hi₁
          apply le_antisymm
          · rw [h₁, hterm i₁ hi₁]; exact hNle y i₁ hi₁
          · rw [h₀, ← hterm i₀ hi₀]; exact hNle y' i₀ (by rw [hJeq]; exact hi₀)
        intro i
        rw [hRa y' hact' i, hRa y hact i, hJeq, hNeq]
        split_ifs with hi
        · rw [hsame i (Or.inl ((hJx y i).1 hi))]; ring
        · ring
      · have hact' : ¬((∀ i, 0 ≤ y' i ∧ y' i ≤ 1) ∧ y' ∉ La ∧ m + 2 ≤ (Jx y').card) := by
          rintro ⟨-, -, h⟩
          exact hact ⟨hyC, hyL, by rw [← hJeq]; exact h⟩
        intro i
        rw [hRn y hact, hRn y' hact']
    intro x x' hx hxL hx' hx'L hz
    have hk : ∀ k : ℕ, ∀ i, R^[k] x' i - R^[k] x i = x' i - x i := by
      intro k
      induction k with
      | zero => intro i; rfl
      | succ k ih =>
        intro i
        obtain ⟨hC, hL, -⟩ := iter k x hx hxL
        obtain ⟨hC', hL', -⟩ := iter k x' hx' hx'L
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hz' : ∀ j, ∃ k' : ℤ, R^[k] x' j - R^[k] x j = k' := fun j => by
          rw [ih j]; exact hz j
        rw [stepT _ _ hC hL hC' hL' hz' i, ih i]
    exact hk ℓ
  · rintro x hx hxL ⟨I, hIcard, hI⟩
    have hsub : Jx x ⊆ Finset.univ \ I := by
      intro i hi
      rw [hJx] at hi
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hiI => ?_⟩
      rcases hI i hiI with h | h <;> rw [h] at hi <;> linarith [hi.1, hi.2]
    have hc : (Jx x).card ≤ m + 1 := by
      have h5 := Finset.card_le_card hsub
      rw [Finset.card_univ_sdiff, Fintype.card_fin, hIcard] at h5
      omega
    have hR : R x = x := hRn x (fun h => by have := h.2.2; omega)
    exact Function.iterate_fixed hR ℓ
  · intro J c x y s hJ hcJ hc01 hx hxL hxc hy hs hray hext
    have hyoff : ∀ i ∉ J, y i = c i := fun i hi => by
      have := hray i
      rw [hxc i hi, sub_self, mul_zero] at this
      linarith
    by_cases hint : ∀ i ∈ J, 0 < x i ∧ x i < 1
    · have hJeq : Jx x = J := by
        ext i
        rw [hJx]
        constructor
        · intro h
          by_contra hiJ
          rw [hxc i hiJ] at h
          rcases hc01 i hiJ with h0 | h0 <;> rw [h0] at h <;> linarith [h.1, h.2]
        · exact hint i
      have hact : ((∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x ∉ La ∧ m + 2 ≤ (Jx x).card) :=
        ⟨hx, hxL, by rw [hJeq]; exact hJ⟩
      have hterm_le : ∀ i ∈ J, max ((x i - a i) / (1 - a i)) ((a i - x i) / a i) ≤ s⁻¹ := by
        intro i hi
        have hyi := hy i
        have hr := hray i
        rw [hcJ i hi] at hr
        apply max_le
        · rw [div_le_iff₀ (ha2 i)]
          have h6 : s * (x i - a i) ≤ 1 - a i := by linarith [hyi.2]
          calc x i - a i = s⁻¹ * (s * (x i - a i)) := by field_simp
            _ ≤ s⁻¹ * (1 - a i) := mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hs.le)
        · rw [div_le_iff₀ (ha1 i)]
          have h6 : s * (a i - x i) ≤ a i := by linarith [hyi.1]
          calc a i - x i = s⁻¹ * (s * (a i - x i)) := by field_simp
            _ ≤ s⁻¹ * a i := mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hs.le)
      have hNx : N x = s⁻¹ := by
        apply le_antisymm
        · obtain ⟨i₀, hi₀, h₀⟩ := hNex x (Finset.card_pos.1 (by rw [hJeq]; omega))
          rw [h₀]
          rw [hJeq] at hi₀
          exact hterm_le i₀ hi₀
        · obtain ⟨i₁, hi₁J, hi₁⟩ := hext
          have hle := hNle x i₁ (by rw [hJeq]; exact hi₁J)
          have hr := hray i₁
          rw [hcJ i₁ hi₁J] at hr
          rcases hi₁ with h0 | h1
          · have h7 : (a i₁ - x i₁) / a i₁ = s⁻¹ := by
              rw [div_eq_iff (ha1 i₁).ne']
              rw [h0] at hr
              field_simp
              linarith
            rw [← h7]
            exact (le_max_right _ _).trans hle
          · have h7 : (x i₁ - a i₁) / (1 - a i₁) = s⁻¹ := by
              rw [div_eq_iff (ha2 i₁).ne']
              rw [h1] at hr
              field_simp
              linarith
            rw [← h7]
            exact (le_max_left _ _).trans hle
      have hRx : R x = y := by
        ext i
        rw [hRa x hact i, hJeq]
        split_ifs with hi
        · rw [hNx]
          have hr := hray i
          rw [hcJ i hi] at hr
          rw [div_inv_eq_mul]
          linarith
        · rw [hyoff i hi, hxc i hi]
      rw [← hRx, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hc := hfinal x hx hxL
      exact hRn _ (fun h => by have := h.2.2; omega)
    · push Not at hint
      obtain ⟨i₂, hi₂J, hi₂⟩ := hint
      have hx01 : x i₂ = 0 ∨ x i₂ = 1 := by
        rcases (hx i₂).1.lt_or_eq with h0 | h0
        · right; exact le_antisymm (hx i₂).2 (hi₂ h0)
        · left; exact h0.symm
      have hs1 : s ≤ 1 := by
        have hr := hray i₂
        rw [hcJ i₂ hi₂J] at hr
        have hyi := hy i₂
        have hai1 := ha1 i₂
        have hai2 := ha2 i₂
        rcases hx01 with h0 | h1
        · rw [h0] at hr
          nlinarith
        · rw [h1] at hr
          nlinarith
      have hs1' : 1 ≤ s := by
        obtain ⟨i₁, hi₁J, hi₁⟩ := hext
        have hr := hray i₁
        rw [hcJ i₁ hi₁J] at hr
        have hxi := hx i₁
        have hai1 := ha1 i₁
        have hai2 := ha2 i₁
        rcases hi₁ with h0 | h1
        · rw [h0] at hr
          nlinarith [mul_nonneg hs.le hxi.1]
        · rw [h1] at hr
          nlinarith [mul_le_mul_of_nonneg_left hxi.2 hs.le]
      have hyx : y = x := by
        ext i
        have := hray i
        rw [le_antisymm hs1 hs1', one_mul] at this
        linarith
      rw [hyx]

 
private theorem lipschitzAt_comp : ∀ (X Y Z : Type) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] (f : X → Y) (g : Y → Z) (A : Set X) (B : Set Y) (x : X) (K₁ K₂ : ℝ), 0 ≤ K₁ → 0 ≤ K₂ → MapsTo f A B → (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' ∈ A, dist x' x < δ → dist (f x') (f x) ≤ (K₁ + ε) * dist x' x) → (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y' ∈ B, dist y' (f x) < δ → dist (g y') (g (f x)) ≤ (K₂ + ε) * dist y' (f x)) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' ∈ A, dist x' x < δ → dist (g (f x')) (g (f x)) ≤ (K₁ * K₂ + ε) * dist x' x := by
  intro X Y Z _ _ _ f g A B x K₁ K₂ hK₁ hK₂ hfAB hf hg ε hε
  
  have hS : 0 < K₁ + K₂ + 1 := by linarith
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * (K₁ + K₂ + 1) ≤ ε :=
    ⟨min 1 (ε / (K₁ + K₂ + 1)), lt_min one_pos (div_pos hε hS), min_le_left _ _,
      (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf η hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg η hη
  have hL : 0 < K₁ + η := by linarith
  refine ⟨min δ₁ (δ₂ / (K₁ + η)), lt_min hδ₁ (div_pos hδ₂ hL), fun x' hx' hd => ?_⟩
  
  have hfx : dist (f x') (f x) ≤ (K₁ + η) * dist x' x := h₁ x' hx' (hd.trans_le (min_le_left _ _))
  have hd₂ : (K₁ + η) * dist x' x < δ₂ := by
    rw [← lt_div_iff₀' hL]
    exact hd.trans_le (min_le_right _ _)
  have hgx := h₂ (f x') (hfAB hx') (hfx.trans_lt hd₂)
  
  have hη2 : η * (K₁ + K₂ + η) ≤ η * (K₁ + K₂ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  calc dist (g (f x')) (g (f x)) ≤ (K₂ + η) * dist (f x') (f x) := hgx
    _ ≤ (K₂ + η) * ((K₁ + η) * dist x' x) := mul_le_mul_of_nonneg_left hfx (by linarith)
    _ = (K₁ * K₂ + η * (K₁ + K₂ + η)) * dist x' x := by ring
    _ ≤ (K₁ * K₂ + ε) * dist x' x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

 
private theorem lipschitzAt_union : ∀ (X Y : Type) [PseudoMetricSpace X] [PseudoMetricSpace Y] (ι : Type) [Finite ι] (G : ι → Set X) (B : Set X) (g : X → Y) (y : X) (K : ℝ), (∀ k, IsClosed (G k)) → B ⊆ ⋃ k, G k → (∀ k, y ∈ G k → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y' ∈ G k ∩ B, dist y' y < δ → dist (g y') (g y) ≤ (K + ε) * dist y' y) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y' ∈ B, dist y' y < δ → dist (g y') (g y) ≤ (K + ε) * dist y' y := by
  intro X Y _ _ ι _ G B g y K hG hB hloc ε hε
  
  
  have hr : ∀ k, ∃ r : ℝ, 0 < r ∧
      ∀ y' ∈ G k ∩ B, dist y' y < r → dist (g y') (g y) ≤ (K + ε) * dist y' y := by
    intro k
    by_cases hyk : y ∈ G k
    · exact hloc k hyk ε hε
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hG k).isOpen_compl y hyk
      exact ⟨r, hr, fun y' hy' hdist => absurd hy'.1 (hball (Metric.mem_ball.2 hdist))⟩
  choose r hr0 hrb using hr
  
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ r k := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min r
      exact ⟨r k₀, hr0 k₀, hk₀⟩
  
  refine ⟨δ, hδ, fun y' hy' hdist => ?_⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hB hy')
  exact hrb k y' ⟨hk, hy'⟩ (hdist.trans_le (hδr k))

 
private theorem similarity_bound : ∀ (m ℓ : ℕ) (a : Eucl (m + 1 + ℓ)), (∀ i, 1 / 4 < a i ∧ a i < 3 / 4) → ∀ La : Set (Eucl (m + 1 + ℓ)), La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧ ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} → ∀ (J : Finset (Fin (m + 1 + ℓ))) (c x y : Eucl (m + 1 + ℓ)) (s : ℝ), (∀ i ∈ J, c i = a i) → (∀ i ∉ J, c i = 0 ∨ c i = 1) → (∀ i ∉ J, x i = c i) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → 0 < s → (∀ i, y i - c i = s * (x i - c i)) → min (1 / 4) (s * infDist x La) ≤ infDist y La := by
  intro m ℓ a ha La hLa J c x y s hcJ hcJc hxJc hy hs hrel
  
  rcases La.eq_empty_or_nonempty with hE | hne
  · simp [hE]
  rw [Metric.le_infDist hne]
  intro w hw
  
  rw [hLa, Set.mem_ofPred_eq] at hw
  obtain ⟨J', hJ'card, hJ'⟩ := hw
  
  have hcoord : ∀ i, 1 / 4 ≤ |y i - w i| → min (1 / 4) (s * infDist x La) ≤ dist y w := by
    intro i hi
    have hi' := PiLp.dist_apply_le y w i
    rw [Real.dist_eq] at hi'
    exact (min_le_left _ _).trans (hi.trans hi')
  by_cases h1 : ∃ i ∈ J', i ∉ J
  · obtain ⟨i, hiJ', hiJ⟩ := h1
    obtain ⟨k, hk⟩ := hJ' i hiJ'
    obtain ⟨ha1, ha2⟩ := ha i
    have hyi : y i = c i := by
      have hri := hrel i
      rw [hxJc i hiJ, sub_self, mul_zero, sub_eq_zero] at hri
      exact hri
    refine hcoord i ?_
    rcases hcJc i hiJ with hc | hc
    · have hk' : (k : ℝ) ≤ -1 ∨ (0 : ℝ) ≤ k := by
        rcases le_or_gt 0 k with h | h
        · right; exact_mod_cast h
        · left; exact_mod_cast (show k ≤ -1 by omega)
      rcases hk' with hk1 | hk1
      · exact (show (1 : ℝ) / 4 ≤ y i - w i by linarith).trans (le_abs_self _)
      · exact (show (1 : ℝ) / 4 ≤ -(y i - w i) by linarith).trans (neg_le_abs _)
    · have hk' : (k : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ k := by
        rcases le_or_gt 1 k with h | h
        · right; exact_mod_cast h
        · left; exact_mod_cast (show k ≤ 0 by omega)
      rcases hk' with hk1 | hk1
      · exact (show (1 : ℝ) / 4 ≤ y i - w i by linarith).trans (le_abs_self _)
      · exact (show (1 : ℝ) / 4 ≤ -(y i - w i) by linarith).trans (neg_le_abs _)
  push Not at h1
  by_cases h2 : ∃ i ∈ J', w i ≠ a i
  · obtain ⟨i, hiJ', hwi⟩ := h2
    obtain ⟨k, hk⟩ := hJ' i hiJ'
    obtain ⟨ha1, ha2⟩ := ha i
    obtain ⟨hy0, hy1⟩ := hy i
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, sub_eq_zero] at hk
      exact hwi hk
    have hk' : (k : ℝ) ≤ -1 ∨ (1 : ℝ) ≤ k := by
      rcases le_or_gt 1 k with h | h
      · right; exact_mod_cast h
      · left; exact_mod_cast (show k ≤ -1 by omega)
    refine hcoord i ?_
    rcases hk' with hk1 | hk1
    · exact (show (1 : ℝ) / 4 ≤ y i - w i by linarith).trans (le_abs_self _)
    · exact (show (1 : ℝ) / 4 ≤ -(y i - w i) by linarith).trans (neg_le_abs _)
  
  push Not at h2
  have hw' : c + s⁻¹ • (w - c) ∈ La := by
    rw [hLa, Set.mem_ofPred_eq]
    refine ⟨J', hJ'card, fun i hi => ⟨0, ?_⟩⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h2 i hi,
      hcJ i (h1 i hi), sub_self, mul_zero, add_zero, Int.cast_zero]
  have hyw : y - w = s • (x - (c + s⁻¹ • (w - c))) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    calc y i - w i = (y i - c i) - (w i - c i) := by ring
      _ = s * (x i - c i) - s * s⁻¹ * (w i - c i) := by rw [hrel i, mul_inv_cancel₀ hs.ne', one_mul]
      _ = s * (x i - (c i + s⁻¹ * (w i - c i))) := by ring
  have hdist : dist y w = s * dist x (c + s⁻¹ • (w - c)) := by
    rw [dist_eq_norm, dist_eq_norm, hyw, norm_smul, Real.norm_of_nonneg hs.le]
  rw [hdist]
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hw') hs.le)

 
private theorem radial_map : ∀ (D : ℕ) (a : Eucl D), (∀ i, 1 / 4 < a i ∧ a i < 3 / 4) → ∀ (J : Finset (Fin D)) (c : Eucl D), (∀ i ∈ J, c i = a i) → ∃ g : Eucl D → Eucl D, ∀ x : Eucl D, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i ∉ J, x i = c i) → x ≠ c → (∀ i, 0 ≤ g x i ∧ g x i ≤ 1) ∧ (∃ i ∈ J, g x i = 0 ∨ g x i = 1) ∧ ∃ s : ℝ, 0 < s ∧ (∀ i, g x i - c i = s * (x i - c i)) ∧ s * dist x c ≤ Real.sqrt (D : ℝ) ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl D, (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → (∀ i ∉ J, x' i = c i) → dist x' x < δ → dist (g x') (g x) ≤ ((1 + 4 * Real.sqrt (D : ℝ)) * s + ε) * dist x' x := by
  intro D a ha J c hcJ
  
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · refine ⟨id, fun x _ hxJ hxc => absurd ?_ hxc⟩
    ext i
    exact hxJ i (by simp [hJ])
  
  have ha0 : ∀ i, 0 < a i := fun i => by linarith [(ha i).1]
  have ha1 : ∀ i, 0 < 1 - a i := fun i => by linarith [(ha i).2]
  have hcoord : ∀ (v : Eucl D) (i : Fin D), |v i| ≤ ‖v‖ := by
    intro v i
    have h := PiLp.norm_apply_le v i
    rwa [Real.norm_eq_abs] at h
  have hdiam : ∀ p q : Eucl D, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
      dist p q ≤ Real.sqrt D := by
    intro p q hp hq
    rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, dist (p i) (q i) ^ 2 ≤ ∑ _i : Fin D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : 0 ≤ 1 - p i + q i := by linarith [(hp i).2, (hq i).1]
          have h2 : 0 ≤ 1 + p i - q i := by linarith [(hp i).1, (hq i).2]
          rw [Real.dist_eq, sq_abs]
          nlinarith [mul_nonneg h1 h2]
      _ = D := by simp
  
  obtain ⟨f, hf⟩ : ∃ f : Eucl D → Fin D → ℝ,
      ∀ v i, f v i = max (v i / (1 - a i)) (-v i / a i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Eucl D → ℝ, ∀ v, N v = J.sup' hJ (f v) := ⟨_, fun _ => rfl⟩
  have hfN : ∀ v, ∀ i ∈ J, f v i ≤ N v := by
    intro v i hi
    rw [hN]
    exact Finset.le_sup' (f v) hi
  have hNatt : ∀ v, ∃ i ∈ J, N v = f v i := by
    intro v
    obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hJ (f v)
    exact ⟨i, hi, (hN v).trans h⟩
  
  have hfLip : ∀ v w : Eucl D, ∀ i, f w i ≤ f v i + 4 * ‖w - v‖ := by
    intro v w i
    have hwv : |w i - v i| ≤ ‖w - v‖ := hcoord (w - v) i
    have e1 : |w i / (1 - a i) - v i / (1 - a i)| ≤ 4 * |w i - v i| := by
      rw [← sub_div, abs_div, abs_of_pos (ha1 i), div_le_iff₀ (ha1 i)]
      nlinarith [abs_nonneg (w i - v i), (ha i).2]
    have e2 : |-w i / a i - -v i / a i| ≤ 4 * |w i - v i| := by
      rw [← sub_div, abs_div, abs_of_pos (ha0 i), div_le_iff₀ (ha0 i), neg_sub_neg,
        abs_sub_comm (v i) (w i)]
      nlinarith [abs_nonneg (w i - v i), (ha i).1]
    have e3 := (abs_le.mp (abs_max_sub_max_le_max (w i / (1 - a i)) (-w i / a i)
      (v i / (1 - a i)) (-v i / a i))).2
    have e4 := max_le e1 e2
    rw [hf, hf]
    linarith
  have hNle : ∀ v w : Eucl D, N w ≤ N v + 4 * ‖w - v‖ := by
    intro v w
    rw [hN w]
    exact Finset.sup'_le hJ (f w) fun i hi => (hfLip v w i).trans (by linarith [hfN v i hi])
  have hNlip : ∀ v w : Eucl D, |N w - N v| ≤ 4 * ‖w - v‖ := by
    intro v w
    rw [abs_le]
    constructor
    · have h := hNle w v
      rw [norm_sub_rev] at h
      linarith
    · linarith [hNle v w]
  
  
  have key : ∀ (ν μ ρ ε : ℝ) (V W : Eucl D), 0 < ν → ‖W‖ = ρ → |μ - ν| ≤ 4 * ρ →
      ν⁻¹ * ‖V‖ ≤ Real.sqrt D → ρ < ν / 8 → ρ < ε * ν ^ 2 / (8 * (1 + 4 * Real.sqrt D)) →
      ‖μ⁻¹ • W + (μ⁻¹ - ν⁻¹) • V‖ ≤ ((1 + 4 * Real.sqrt D) * ν⁻¹ + ε) * ρ := by
    intro ν μ ρ ε V W hν hW hμν hV hρ1 hρ2
    have hβ : 0 < 1 + 4 * Real.sqrt D := by positivity
    have hρ0 : 0 ≤ ρ := hW ▸ norm_nonneg W
    have hμ : ν / 2 < μ := by linarith [(abs_le.mp hμν).1]
    have hμ0 : 0 < μ := by linarith
    have ht : 0 < ν⁻¹ := inv_pos.mpr hν
    have hu : 0 < μ⁻¹ := inv_pos.mpr hμ0
    have htν : ν⁻¹ * ν = 1 := inv_mul_cancel₀ hν.ne'
    have huμ : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ0.ne'
    generalize ν⁻¹ = t at ht htν hV ⊢
    generalize μ⁻¹ = u at hu huμ ⊢
    
    have hut : u - t = u * t * (ν - μ) := by linear_combination (-u) * htν + t * huμ
    have habs : |u - t| ≤ 4 * u * t * ρ := by
      rw [hut, abs_mul, abs_of_pos (mul_pos hu ht), abs_sub_comm ν μ]
      have h := mul_le_mul_of_nonneg_left hμν (mul_pos hu ht).le
      linarith
    have hu2t : u < 2 * t := by
      have h1 : u * (μ * ν) = ν := by rw [← mul_assoc, huμ, one_mul]
      have h2 : 2 * t * (μ * ν) = 2 * μ := by
        have h : 2 * t * (μ * ν) = 2 * μ * (t * ν) := by ring
        rw [h, htν, mul_one]
      have h3 : u * (μ * ν) < 2 * t * (μ * ν) := by rw [h1, h2]; linarith
      exact lt_of_mul_lt_mul_right h3 (mul_pos hμ0 hν).le
    
    have hu_le : u ≤ t + 8 * t ^ 2 * ρ := by
      have h1 : u - t ≤ 4 * u * t * ρ := (le_abs_self _).trans habs
      have h2 := mul_le_mul_of_nonneg_right hu2t.le (by positivity : (0 : ℝ) ≤ 4 * t * ρ)
      nlinarith
    have h8 : 8 * (1 + 4 * Real.sqrt D) * t ^ 2 * ρ ≤ ε := by
      have h1 : ρ * (8 * (1 + 4 * Real.sqrt D)) < ε * ν ^ 2 := by
        rwa [lt_div_iff₀ (by positivity)] at hρ2
      calc 8 * (1 + 4 * Real.sqrt D) * t ^ 2 * ρ
          = t ^ 2 * (ρ * (8 * (1 + 4 * Real.sqrt D))) := by ring
        _ ≤ t ^ 2 * (ε * ν ^ 2) := mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ = ε * (t * ν) ^ 2 := by ring
        _ = ε := by rw [htν, one_pow, mul_one]
    
    calc ‖u • W + (u - t) • V‖ ≤ ‖u • W‖ + ‖(u - t) • V‖ := norm_add_le _ _
      _ = u * ρ + |u - t| * ‖V‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, hW]
      _ ≤ u * ρ + 4 * u * t * ρ * ‖V‖ := by
          have h := mul_le_mul_of_nonneg_right habs (norm_nonneg V)
          linarith
      _ = u * ρ * (1 + 4 * (t * ‖V‖)) := by ring
      _ ≤ u * ρ * (1 + 4 * Real.sqrt D) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hu.le hρ0)
          linarith
      _ = (1 + 4 * Real.sqrt D) * u * ρ := by ring
      _ ≤ (1 + 4 * Real.sqrt D) * (t + 8 * t ^ 2 * ρ) * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le hβ.le) hρ0
      _ = ((1 + 4 * Real.sqrt D) * t + 8 * (1 + 4 * Real.sqrt D) * t ^ 2 * ρ) * ρ := by ring
      _ ≤ ((1 + 4 * Real.sqrt D) * t + ε) * ρ := by
          refine mul_le_mul_of_nonneg_right ?_ hρ0
          linarith
  
  obtain ⟨g, hg⟩ : ∃ g : Eucl D → Eucl D, ∀ y, g y = c + (N (y - c))⁻¹ • (y - c) :=
    ⟨_, fun _ => rfl⟩
  have hgi : ∀ y i, g y i = c i + (N (y - c))⁻¹ * (y i - c i) := by
    intro y i
    rw [hg]
    rfl
  refine ⟨g, fun x hx hxJ hxc => ?_⟩
  
  have hxc_i : ∀ i, (x - c) i = x i - c i := fun i => rfl
  have hν : 0 < N (x - c) := by
    by_contra hle
    rw [not_lt] at hle
    apply hxc
    ext i
    by_cases hi : i ∈ J
    · have h := (hfN (x - c) i hi).trans hle
      rw [hf, max_le_iff, div_le_iff₀ (ha1 i), div_le_iff₀ (ha0 i), zero_mul, zero_mul,
        hxc_i] at h
      linarith [h.1, h.2]
    · exact hxJ i hi
  
  have hgx_cube : ∀ i, 0 ≤ g x i ∧ g x i ≤ 1 := by
    intro i
    rw [hgi]
    by_cases hi : i ∈ J
    · have h := hfN (x - c) i hi
      rw [hf, max_le_iff, div_le_iff₀ (ha1 i), div_le_iff₀ (ha0 i), hxc_i] at h
      have k1 : (N (x - c))⁻¹ * (x i - c i) ≤ 1 - a i := by
        rw [inv_mul_le_iff₀ hν]
        exact h.1
      have k2 : -((N (x - c))⁻¹ * (x i - c i)) ≤ a i := by
        rw [← mul_neg, inv_mul_le_iff₀ hν]
        exact h.2
      constructor <;> linarith [hcJ i hi]
    · rw [← hxJ i hi, sub_self, mul_zero, add_zero]
      exact hx i
  
  have hc_cube : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := by
    intro i
    by_cases hi : i ∈ J
    · rw [hcJ i hi]
      exact ⟨(ha0 i).le, by linarith [ha1 i]⟩
    · rw [← hxJ i hi]
      exact hx i
  have hR5 : (N (x - c))⁻¹ * ‖x - c‖ ≤ Real.sqrt D := by
    have h := hdiam (g x) c hgx_cube hc_cube
    rwa [hg, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hν)] at h
  refine ⟨hgx_cube, ?_, (N (x - c))⁻¹, inv_pos.mpr hν, fun i => by rw [hgi]; ring,
    by rw [dist_eq_norm]; exact hR5, ?_⟩
  · obtain ⟨i₀, hi₀, hmax⟩ := hNatt (x - c)
    refine ⟨i₀, hi₀, ?_⟩
    rw [hgi, hcJ i₀ hi₀]
    rw [hf, hxc_i, hcJ i₀ hi₀] at hmax
    rcases le_total (-(x i₀ - a i₀) / a i₀) ((x i₀ - a i₀) / (1 - a i₀)) with h | h
    · right
      rw [max_eq_left h] at hmax
      have e : x i₀ - a i₀ = N (x - c) * (1 - a i₀) := by
        rw [hmax, div_mul_cancel₀ _ (ha1 i₀).ne']
      rw [e, ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
      ring
    · left
      rw [max_eq_right h] at hmax
      have e : x i₀ - a i₀ = -(N (x - c) * a i₀) := by
        rw [hmax, div_mul_cancel₀ _ (ha0 i₀).ne', neg_neg]
      rw [e, mul_neg, ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
      ring
  · intro ε hε
    refine ⟨min (N (x - c) / 8) (ε * N (x - c) ^ 2 / (8 * (1 + 4 * Real.sqrt D))),
      lt_min (by linarith) (div_pos (mul_pos hε (pow_pos hν 2)) (by positivity)), ?_⟩
    intro x' _ _ hx'
    have hid : g x' - g x = (N (x' - c))⁻¹ • ((x' - c) - (x - c)) +
        ((N (x' - c))⁻¹ - (N (x - c))⁻¹) • (x - c) := by
      rw [hg, hg]
      module
    have hwv : ‖(x' - c) - (x - c)‖ = dist x' x := by
      rw [sub_sub_sub_cancel_right, dist_eq_norm]
    have hμν : |N (x' - c) - N (x - c)| ≤ 4 * dist x' x := by
      have h := hNlip (x - c) (x' - c)
      rwa [hwv] at h
    rw [dist_eq_norm (g x') (g x), hid]
    exact key (N (x - c)) (N (x' - c)) (dist x' x) ε (x - c) ((x' - c) - (x - c)) hν hwv hμν hR5
      (hx'.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_right _ _))

 
private theorem pointwise_lipschitz :
    ∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ a : Eucl (m + 1 + ℓ), (∀ i, 1 / 4 < a i ∧ a i < 3 / 4) →
      ∀ La : Set (Eucl (m + 1 + ℓ)),
        La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧
          ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} →
      ∀ ψ₀ : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ),
        (∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La →
          (∃ I : Finset (Fin (m + 1 + ℓ)), I.card = ℓ ∧ ∀ i ∈ I, x i = 0 ∨ x i = 1) → ψ₀ x = x) →
        (∀ (J : Finset (Fin (m + 1 + ℓ))) (c x y : Eucl (m + 1 + ℓ)) (s : ℝ), m + 2 ≤ J.card →
          (∀ i ∈ J, c i = a i) → (∀ i ∉ J, c i = 0 ∨ c i = 1) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
          x ∉ La → (∀ i ∉ J, x i = c i) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → 0 < s →
          (∀ i, y i - c i = s * (x i - c i)) → (∃ i ∈ J, y i = 0 ∨ y i = 1) → ψ₀ y = ψ₀ x) →
        ∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La → ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → x' ∉ La →
            dist x' x < δ → dist (ψ₀ x') (ψ₀ x) ≤ (c₁ / infDist x La + ε) * dist x' x := by
  intro m ℓ hℓ
  
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ) = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [← hr, Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ m + 1 + ℓ by omega)
  have hr0 : 0 ≤ r := by linarith
  have hβ : 0 < 1 + 4 * r := by linarith
  have hq : 0 < 4 * r * (1 + 4 * r) := mul_pos (by linarith) hβ
  have hβq : 1 + 4 * r ≤ 4 * r * (1 + 4 * r) := by nlinarith
  refine ⟨(1 + 4 * r) * r * (4 * r * (1 + 4 * r)) ^ (m + 1 + ℓ - (m + 2)), by positivity, ?_⟩
  intro a ha La hLa ψ₀ hS1 hS2
  
  
  obtain ⟨hLac, hcLa, hcone⟩ := skeleton_facts m ℓ a ha La hLa
  have hLane : La.Nonempty :=
    ⟨a, hcLa Finset.univ a (by rw [Finset.card_univ, Fintype.card_fin]; omega) fun i _ => rfl⟩
  have hdpos : ∀ z, z ∉ La → 0 < infDist z La := fun z hz =>
    (hLac.notMem_iff_infDist_pos hLane).1 hz
  
  
  
  have setup : ∀ (J : Finset (Fin (m + 1 + ℓ))) (c : Eucl (m + 1 + ℓ)), m + 2 ≤ J.card →
      (∀ i ∈ J, c i = a i) → (∀ i ∉ J, c i = 0 ∨ c i = 1) →
      ∃ g : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ),
        (∀ x' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → (∀ i ∉ J, x' i = c i) →
          x' ∉ La → (∀ i, 0 ≤ g x' i ∧ g x' i ≤ 1) ∧ (∀ i ∉ J, g x' i = c i) ∧
            (∃ i ∈ J, g x' i = 0 ∨ g x' i = 1) ∧ g x' ∉ La ∧ ψ₀ (g x') = ψ₀ x') ∧
        ∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i ∉ J, x i = c i) → x ∉ La →
          ∃ s : ℝ, 0 < s ∧ (∀ i, g x i - c i = s * (x i - c i)) ∧ s * infDist x La ≤ r ∧
            ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl (m + 1 + ℓ),
              (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → (∀ i ∉ J, x' i = c i) → dist x' x < δ →
              dist (g x') (g x) ≤ ((1 + 4 * r) * s + ε) * dist x' x := by
    intro J c hJ hcJ hcJc
    obtain ⟨g, hg⟩ := radial_map (m + 1 + ℓ) a ha J c hcJ
    have hc : c ∈ La := hcLa J c hJ hcJ
    refine ⟨g, fun x' hx'C hx'F hx'La => ?_, fun x hxC hxF hxLa => ?_⟩
    · obtain ⟨hgC, hgJ, s', hs', hscale, -⟩ := hg x' hx'C hx'F fun h => hx'La (h ▸ hc)
      have hgF : ∀ i ∉ J, g x' i = c i := fun i hi => by
        have h := hscale i
        rwa [hx'F i hi, sub_self, mul_zero, sub_eq_zero] at h
      exact ⟨hgC, hgF, hgJ, fun h => hx'La (hcone J c x' (g x') s' hcJ hcJc hx'F hgC hs' hscale h),
        hS2 J c x' (g x') s' hJ hcJ hcJc hx'C hx'La hx'F hgC hs' hscale hgJ⟩
    · obtain ⟨-, -, s, hs, hscale, hsr, hlip⟩ := hg x hxC hxF fun h => hxLa (h ▸ hc)
      rw [hr] at hsr hlip
      exact ⟨s, hs, hscale,
        (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hc) hs.le).trans hsr, hlip⟩
  
  
  have key : ∀ j : ℕ, m + 2 ≤ j → ∀ (J : Finset (Fin (m + 1 + ℓ))) (c : Eucl (m + 1 + ℓ)),
      J.card = j → (∀ i ∈ J, c i = a i) → (∀ i ∉ J, c i = 0 ∨ c i = 1) →
      ∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i ∉ J, x i = c i) → x ∉ La →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl (m + 1 + ℓ),
        (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → (∀ i ∉ J, x' i = c i) → x' ∉ La → dist x' x < δ →
        dist (ψ₀ x') (ψ₀ x) ≤
          ((1 + 4 * r) * r * (4 * r * (1 + 4 * r)) ^ (j - (m + 2)) / infDist x La + ε) *
            dist x' x := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      
      
      intro J c hJc hcJ hcJc x hxC hxF hxLa ε hε
      obtain ⟨g, hgA, hgx⟩ := setup J c hJc.ge hcJ hcJc
      have hψg : ∀ z : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) → (∀ i ∉ J, z i = c i) →
          z ∉ La → ψ₀ z = g z := by
        intro z hzC hzF hzLa
        obtain ⟨hgzC, hgzF, ⟨i, hiJ, hi⟩, hgzLa, hψ⟩ := hgA z hzC hzF hzLa
        rw [← hψ]
        refine hS1 (g z) hgzC hgzLa ⟨insert i (Finset.univ \ J), ?_, fun k hk => ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hiJ]), Finset.card_univ_sdiff,
            Fintype.card_fin, hJc]
          omega
        · rcases Finset.mem_insert.1 hk with rfl | hk
          · exact hi
          · have hkJ : k ∉ J := (Finset.mem_sdiff.1 hk).2
            rw [hgzF k hkJ]
            exact hcJc k hkJ
      obtain ⟨s, hs, -, hsr, hlip⟩ := hgx x hxC hxF hxLa
      obtain ⟨δ, hδ, hδlip⟩ := hlip ε hε
      refine ⟨δ, hδ, fun x' hx'C hx'F hx'La hx'x => ?_⟩
      rw [hψg x' hx'C hx'F hx'La, hψg x hxC hxF hxLa]
      refine (hδlip x' hx'C hx'F hx'x).trans
        (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) dist_nonneg)
      rw [Nat.sub_self, pow_zero, mul_one, le_div_iff₀ (hdpos x hxLa)]
      nlinarith [mul_le_mul_of_nonneg_left hsr hβ.le]
    | succ j hj ih =>
      intro J c hJc hcJ hcJc x hxC hxF hxLa
      obtain ⟨g, hgA, hgx⟩ := setup J c (by omega) hcJ hcJc
      obtain ⟨s, hs, hscale, hsr, hlip⟩ := hgx x hxC hxF hxLa
      obtain ⟨hyC, hyF, -, hyLa, hψy⟩ := hgA x hxC hxF hxLa
      have hdx := hdpos x hxLa
      have hdy := hdpos (g x) hyLa
      
      
      have hψB : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y' ∈ {y' : Eucl (m + 1 + ℓ) |
          (∀ i, 0 ≤ y' i ∧ y' i ≤ 1) ∧ (∀ i ∉ J, y' i = c i) ∧ (∃ i ∈ J, y' i = 0 ∨ y' i = 1) ∧
            y' ∉ La}, dist y' (g x) < δ → dist (ψ₀ y') (ψ₀ (g x)) ≤
          ((1 + 4 * r) * r * (4 * r * (1 + 4 * r)) ^ (j - (m + 2)) / infDist (g x) La + ε) *
            dist y' (g x) := by
        have hcoord : ∀ k : Fin (m + 1 + ℓ), Continuous fun y' : Eucl (m + 1 + ℓ) => y' k :=
          fun k => PiLp.continuous_apply 2 _ k
        refine lipschitzAt_union (Eucl (m + 1 + ℓ)) (Eucl (m + 1 + ℓ))
          (Fin (m + 1 + ℓ) × Bool) (fun p => {y' : Eucl (m + 1 + ℓ) | (∀ i, 0 ≤ y' i ∧ y' i ≤ 1) ∧
            (∀ i ∉ J, y' i = c i) ∧ p.1 ∈ J ∧ y' p.1 = if p.2 then 1 else 0}) _ ψ₀ (g x) _
          (fun p => ?_) ?_ ?_
        · have h1 : IsClosed {y' : Eucl (m + 1 + ℓ) | ∀ i, 0 ≤ y' i ∧ y' i ≤ 1} := by
            simp only [Set.ofPred_forall]
            exact isClosed_iInter fun i => (isClosed_le continuous_const (hcoord i)).inter
              (isClosed_le (hcoord i) continuous_const)
          have h2 : IsClosed {y' : Eucl (m + 1 + ℓ) | ∀ i ∉ J, y' i = c i} := by
            simp only [Set.ofPred_forall]
            exact isClosed_iInter fun i =>
              isClosed_iInter fun _ => isClosed_eq (hcoord i) continuous_const
          exact h1.inter (h2.inter
            (isClosed_const.inter (isClosed_eq (hcoord p.1) continuous_const)))
        · rintro y' ⟨hy'C, hy'F, ⟨i, hiJ, hi | hi⟩, -⟩
          · exact Set.mem_iUnion.2 ⟨(i, false), hy'C, hy'F, hiJ, by simp [hi]⟩
          · exact Set.mem_iUnion.2 ⟨(i, true), hy'C, hy'F, hiJ, by simp [hi]⟩
        · rintro ⟨i, b⟩ hy ε hε
          obtain ⟨-, -, hiJ, hyi⟩ : (∀ k, 0 ≤ g x k ∧ g x k ≤ 1) ∧ (∀ k ∉ J, g x k = c k) ∧
              i ∈ J ∧ g x i = if b then 1 else 0 := hy
          obtain ⟨c', hc'i, hc'k⟩ : ∃ c' : Eucl (m + 1 + ℓ),
              c' i = (if b then 1 else 0) ∧ ∀ k ≠ i, c' k = c k :=
            ⟨WithLp.toLp 2 fun k => if k = i then (if b then 1 else 0) else c k, by simp,
              fun k hk => by simp [hk]⟩
          have hF' : ∀ z : Eucl (m + 1 + ℓ), (∀ k ∉ J, z k = c k) →
              z i = (if b then 1 else 0) → ∀ k ∉ J.erase i, z k = c' k := by
            intro z hzF hzi k hk
            by_cases hki : k = i
            · rw [hki, hzi, hc'i]
            · rw [hzF k fun h => hk (Finset.mem_erase.2 ⟨hki, h⟩), hc'k k hki]
          obtain ⟨δ, hδ, hδlip⟩ := ih (J.erase i) c'
            (by rw [Finset.card_erase_of_mem hiJ, hJc, Nat.add_sub_cancel])
            (fun k hk => by
              obtain ⟨hki, hkJ⟩ := Finset.mem_erase.1 hk
              rw [hc'k k hki]
              exact hcJ k hkJ)
            (fun k hk => by
              by_cases hki : k = i
              · rw [hki, hc'i]
                cases b <;> simp
              · rw [hc'k k hki]
                exact hcJc k fun h => hk (Finset.mem_erase.2 ⟨hki, h⟩))
            (g x) hyC (hF' (g x) hyF hyi) hyLa ε hε
          refine ⟨δ, hδ, fun y' hy' hy'y => ?_⟩
          obtain ⟨⟨hy'C, hy'F, -, hy'i⟩, -, -, -, hy'La⟩ := hy'
          exact hδlip y' hy'C (hF' y' hy'F hy'i) hy'La hy'y
      
      have hcomp := lipschitzAt_comp (Eucl (m + 1 + ℓ)) (Eucl (m + 1 + ℓ))
        (Eucl (m + 1 + ℓ)) g ψ₀
        {x' : Eucl (m + 1 + ℓ) | (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) ∧ (∀ i ∉ J, x' i = c i) ∧ x' ∉ La}
        {y' : Eucl (m + 1 + ℓ) | (∀ i, 0 ≤ y' i ∧ y' i ≤ 1) ∧ (∀ i ∉ J, y' i = c i) ∧
          (∃ i ∈ J, y' i = 0 ∨ y' i = 1) ∧ y' ∉ La}
        x ((1 + 4 * r) * s)
        ((1 + 4 * r) * r * (4 * r * (1 + 4 * r)) ^ (j - (m + 2)) / infDist (g x) La)
        (by positivity) (by positivity)
        (fun x' hx' => by
          obtain ⟨hx'C, hx'F, hx'La⟩ := hx'
          obtain ⟨h1, h2, h3, h4, -⟩ := hgA x' hx'C hx'F hx'La
          exact ⟨h1, h2, h3, h4⟩)
        (fun ε hε => by
          obtain ⟨δ, hδ, h⟩ := hlip ε hε
          exact ⟨δ, hδ, fun x' hx' hx'x => h x' hx'.1 hx'.2.1 hx'x⟩)
        hψB
      
      
      have hsim := similarity_bound m ℓ a ha La hLa J c x (g x) s hcJ hcJc hxF
        hyC hs hscale
      have hkey : (1 + 4 * r) * s * infDist x La ≤ 4 * r * (1 + 4 * r) * infDist (g x) La := by
        rcases le_total (1 / 4) (s * infDist x La) with h14 | h14
        · rw [min_eq_left h14] at hsim
          nlinarith [mul_le_mul_of_nonneg_left hsr hβ.le, mul_le_mul_of_nonneg_left hsim hq.le]
        · rw [min_eq_right h14] at hsim
          nlinarith [mul_le_mul_of_nonneg_left hsim hq.le,
            mul_le_mul_of_nonneg_right hβq (mul_nonneg hs.le hdx.le)]
      have hQ : 0 ≤ (1 + 4 * r) * r * (4 * r * (1 + 4 * r)) ^ (j - (m + 2)) := by positivity
      intro ε hε
      obtain ⟨δ, hδ, hδlip⟩ := hcomp ε hε
      refine ⟨δ, hδ, fun x' hx'C hx'F hx'La hx'x => ?_⟩
      have h := hδlip x' ⟨hx'C, hx'F, hx'La⟩ hx'x
      rw [(hgA x' hx'C hx'F hx'La).2.2.2.2, hψy] at h
      refine h.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) dist_nonneg)
      rw [show j + 1 - (m + 2) = j - (m + 2) + 1 by omega, pow_succ, mul_div_assoc',
        div_le_div_iff₀ hdy hdx]
      nlinarith [mul_le_mul_of_nonneg_left hkey hQ]
  
  intro x hxC hxLa ε hε
  obtain ⟨δ, hδ, h⟩ := key (m + 1 + ℓ) (by omega) Finset.univ a
    (by rw [Finset.card_univ, Fintype.card_fin]) (fun i _ => rfl)
    (fun i hi => absurd (Finset.mem_univ i) hi) x hxC (fun i hi => absurd (Finset.mem_univ i) hi)
    hxLa ε hε
  exact ⟨δ, hδ, fun x' hx'C hx'La hx'x =>
    h x' hx'C (fun i hi => absurd (Finset.mem_univ i) hi) hx'La hx'x⟩

 
theorem exists_unitCube_skeleton_retraction_lipschitz : ∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ a : Eucl (m + 1 + ℓ), (∀ i, 1 / 4 < a i ∧ a i < 3 / 4) → ∀ La : Set (Eucl (m + 1 + ℓ)), La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧ ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} → ∃ ψ₀ : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ), (∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La → (∀ i, 0 ≤ ψ₀ x i ∧ ψ₀ x i ≤ 1) ∧ ∃ I : Finset (Fin (m + 1 + ℓ)), I.card = ℓ ∧ ∀ i ∈ I, ψ₀ x i = 0 ∨ ψ₀ x i = 1) ∧ (∀ x x' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La → (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → x' ∉ La → (∀ i, ∃ k : ℤ, x' i - x i = k) → ∀ i, ψ₀ x' i - ψ₀ x i = x' i - x i) ∧ ∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → x' ∉ La → dist x' x < δ → dist (ψ₀ x') (ψ₀ x) ≤ (c₁ / infDist x La + ε) * dist x' x := by
  intro m ℓ hℓ
  
  obtain ⟨c₁, hc₁, hlip⟩ := pointwise_lipschitz m ℓ hℓ
  refine ⟨c₁, hc₁, fun a ha La hLa => ?_⟩
  
  obtain ⟨ψ₀, hα, hβ, hS1, hS2⟩ := cube_retraction_construction m ℓ hℓ a ha La hLa
  
  exact ⟨ψ₀, hα, hβ, hlip a ha La hLa ψ₀ hS1 hS2⟩

 
theorem exists_periodic_skeleton_retraction_of_cube_core : ∀ (m ℓ : ℕ) (c₁ : ℝ) (a : Eucl (m + 1 + ℓ)) (La : Set (Eucl (m + 1 + ℓ))), La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧ ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} → ∀ ψ₀ : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ), (∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La → (∀ i, 0 ≤ ψ₀ x i ∧ ψ₀ x i ≤ 1) ∧ ∃ I : Finset (Fin (m + 1 + ℓ)), I.card = ℓ ∧ ∀ i ∈ I, ψ₀ x i = 0 ∨ ψ₀ x i = 1) → (∀ x x' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La → (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → x' ∉ La → (∀ i, ∃ k : ℤ, x' i - x i = k) → ∀ i, ψ₀ x' i - ψ₀ x i = x' i - x i) → (∀ x : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∉ La → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl (m + 1 + ℓ), (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) → x' ∉ La → dist x' x < δ → dist (ψ₀ x') (ψ₀ x) ≤ (c₁ / infDist x La + ε) * dist x' x) → ∃ ψ : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ), (∀ x, x ∉ La → ∃ I : Finset (Fin (m + 1 + ℓ)), I.card = ℓ ∧ ∀ i ∈ I, ∃ k : ℤ, ψ x i = k) ∧ (∀ (z : Fin (m + 1 + ℓ) → ℤ) (x : Eucl (m + 1 + ℓ)), x ∉ La → (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) → ∀ i, (z i : ℝ) ≤ ψ x i ∧ ψ x i ≤ z i + 1) ∧ ∀ (z : Fin (m + 1 + ℓ) → ℤ) (x : Eucl (m + 1 + ℓ)), x ∉ La → (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl (m + 1 + ℓ), x' ∉ La → (∀ i, (z i : ℝ) ≤ x' i ∧ x' i ≤ z i + 1) → dist x' x < δ → dist (ψ x') (ψ x) ≤ (c₁ / infDist x La + ε) * dist x' x := by
  intro m ℓ c₁ a La hLa ψ₀ hα hβ hγ
  
  have hper : ∀ y y' : Eucl (m + 1 + ℓ), (∀ i, ∃ k : ℤ, y' i - y i = k) → y ∈ La → y' ∈ La := by
    intro y y' hyy' hy
    rw [hLa] at hy ⊢
    obtain ⟨J, hJ, hJk⟩ := hy
    refine ⟨J, hJ, fun i hi => ?_⟩
    obtain ⟨k, hk⟩ := hJk i hi
    obtain ⟨k', hk'⟩ := hyy' i
    exact ⟨k + k', by push_cast; linarith⟩
  
  let zv : (Fin (m + 1 + ℓ) → ℤ) → Eucl (m + 1 + ℓ) := fun z => WithLp.toLp 2 (fun i => (z i : ℝ))
  have zv_apply : ∀ z i, zv z i = (z i : ℝ) := fun z i => rfl
  have hsub_notin : ∀ (z : Fin (m + 1 + ℓ) → ℤ) (x : Eucl (m + 1 + ℓ)), x ∉ La → x - zv z ∉ La := by
    intro z x hx hxz
    refine hx (hper (x - zv z) x (fun i => ⟨z i, ?_⟩) hxz)
    simp [PiLp.sub_apply, zv_apply]
  
  have hdist : ∀ (z : Fin (m + 1 + ℓ) → ℤ) (x : Eucl (m + 1 + ℓ)),
      infDist (x - zv z) La = infDist x La := by
    intro z x
    have himg : (IsometryEquiv.subRight (zv z)) '' La = La := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine hper v _ (fun i => ⟨-z i, ?_⟩) hv
        simp [PiLp.sub_apply, zv_apply]
      · intro hw
        refine ⟨w + zv z, hper w _ (fun i => ⟨z i, ?_⟩) hw, ?_⟩
        · simp [PiLp.add_apply, zv_apply]
        · simp
    have := Metric.infDist_image (x := x) (t := La) (IsometryEquiv.subRight (zv z)).isometry
    rw [himg] at this
    simpa using this
  
  let fl : Eucl (m + 1 + ℓ) → (Fin (m + 1 + ℓ) → ℤ) := fun x i => ⌊x i⌋
  let ψ : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ) := fun x => zv (fl x) + ψ₀ (x - zv (fl x))
  have hflC : ∀ x : Eucl (m + 1 + ℓ), ∀ i, 0 ≤ (x - zv (fl x)) i ∧ (x - zv (fl x)) i ≤ 1 := by
    intro x i
    simp only [PiLp.sub_apply, zv_apply, fl]
    constructor
    · linarith [Int.floor_le (x i)]
    · linarith [Int.lt_floor_add_one (x i)]
  have hzC : ∀ (z : Fin (m + 1 + ℓ) → ℤ) (x : Eucl (m + 1 + ℓ)),
      (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) → ∀ i, 0 ≤ (x - zv z) i ∧ (x - zv z) i ≤ 1 := by
    intro z x hx i
    simp only [PiLp.sub_apply, zv_apply]
    constructor <;> linarith [(hx i).1, (hx i).2]
  
  have hkey : ∀ (z : Fin (m + 1 + ℓ) → ℤ) (x : Eucl (m + 1 + ℓ)), x ∉ La →
      (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) → ∀ i, ψ x i = z i + ψ₀ (x - zv z) i := by
    intro z x hx hxz i
    have hb := hβ (x - zv z) (x - zv (fl x)) (hzC z x hxz) (hsub_notin z x hx) (hflC x)
      (hsub_notin (fl x) x hx) (fun j => ⟨z j - fl x j, by simp [PiLp.sub_apply, zv_apply]⟩) i
    simp only [PiLp.sub_apply, zv_apply] at hb
    simp only [ψ, PiLp.add_apply, zv_apply]
    linarith
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, I, hI, hI01⟩ := hα (x - zv (fl x)) (hflC x) (hsub_notin (fl x) x hx)
    refine ⟨I, hI, fun i hi => ?_⟩
    rcases hI01 i hi with h | h
    · exact ⟨fl x i, by simp only [ψ, PiLp.add_apply, zv_apply, h, add_zero]⟩
    · exact ⟨fl x i + 1, by simp only [ψ, PiLp.add_apply, zv_apply, h]; push_cast; ring⟩
  · intro z x hx hxz i
    rw [hkey z x hx hxz i]
    have := ((hα (x - zv z) (hzC z x hxz) (hsub_notin z x hx)).1 i)
    constructor <;> linarith [this.1, this.2]
  · intro z x hx hxz ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hγ (x - zv z) (hzC z x hxz) (hsub_notin z x hx) ε hε
    refine ⟨δ, hδ, fun x' hx' hx'z hxx' => ?_⟩
    have hdd : dist (x' - zv z) (x - zv z) = dist x' x := dist_sub_right _ _ _
    have hψ : ψ x' - ψ x = ψ₀ (x' - zv z) - ψ₀ (x - zv z) := by
      ext i
      simp only [PiLp.sub_apply]
      rw [hkey z x' hx' hx'z i, hkey z x hx hxz i]
      ring
    have h1 := hδ' (x' - zv z) (hzC z x' hx'z) (hsub_notin z x' hx') (by rw [hdd]; exact hxx')
    rw [hdd, hdist z x] at h1
    rw [dist_eq_norm, hψ, ← dist_eq_norm]
    exact h1

 
theorem lipschitzOnWith_of_cube_pointwise_lipschitz : ∀ (N : ℕ) (c₁ : ℝ), 0 ≤ c₁ → ∃ c : ℝ≥0, ∀ (L : Set (Eucl N)) (ψ : Eucl N → Eucl N), (∀ (z : Fin N → ℤ) (x : Eucl N), x ∉ L → (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) → ∀ i, (z i : ℝ) ≤ ψ x i ∧ ψ x i ≤ z i + 1) → (∀ (z : Fin N → ℤ) (x : Eucl N), x ∉ L → (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Eucl N, x' ∉ L → (∀ i, (z i : ℝ) ≤ x' i ∧ x' i ≤ z i + 1) → dist x' x < δ → dist (ψ x') (ψ x) ≤ (c₁ / infDist x L + ε) * dist x' x) → ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 → LipschitzOnWith (c / Real.toNNReal σ) ψ {x | σ ≤ infDist x L} := by
  intro N c₁ hc₁
  
  
  have cube_ray : ∀ p v : Eucl N, ∃ z : Fin N → ℤ, ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 ≤ t → t < τ →
      ∀ i, (z i : ℝ) ≤ p i + t * v i ∧ p i + t * v i ≤ z i + 1 := by
    intro p v
    classical
    let z : Fin N → ℤ := fun i => if 0 ≤ v i then ⌊p i⌋ else ⌈p i⌉ - 1
    have hev : ∀ i, ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        (z i : ℝ) ≤ p i + t * v i ∧ p i + t * v i ≤ z i + 1 := by
      intro i
      have hlim : Tendsto (fun t : ℝ => p i + t * v i) (𝓝 0) (𝓝 (p i)) := by
        have hcont : Continuous fun t : ℝ => p i + t * v i := by fun_prop
        simpa using hcont.tendsto 0
      by_cases hvi : 0 ≤ v i
      · have hz : z i = ⌊p i⌋ := by simp [z, hvi]
        have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), p i + t * v i < (⌊p i⌋ : ℝ) + 1 :=
          hlim.eventually (eventually_lt_nhds (Int.lt_floor_add_one (p i)))
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht0
        have ht0' : (0 : ℝ) ≤ t := ht0
        have htv : 0 ≤ t * v i := mul_nonneg ht0' hvi
        rw [hz]
        exact ⟨by linarith [Int.floor_le (p i)], ht.le⟩
      · have hz : z i = ⌈p i⌉ - 1 := by simp [z, hvi]
        have hlt : (⌈p i⌉ : ℝ) - 1 < p i := by linarith [Int.ceil_lt_add_one (p i)]
        have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (⌈p i⌉ : ℝ) - 1 < p i + t * v i :=
          hlim.eventually (eventually_gt_nhds hlt)
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht0
        have ht0' : (0 : ℝ) ≤ t := ht0
        have htv : t * v i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0' (le_of_not_ge hvi)
        rw [hz]
        push_cast
        exact ⟨ht.le, by linarith [Int.le_ceil (p i)]⟩
    obtain ⟨τ, hτ, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (Filter.eventually_all.2 hev)
    exact ⟨z, τ, hτ, fun t ht htτ => hsub ⟨ht, htτ⟩⟩
  
  have hsqrt : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  refine ⟨.mk (max (2 * c₁) (1 / 4 + 4 * Real.sqrt N)) (le_max_of_le_left (by linarith)), ?_⟩
  intro L ψ H1 H2 σ hσ hσ4
  
  have notL : ∀ w : Eucl N, 0 < infDist w L → w ∉ L := fun w hw hwL => by
    rw [infDist_zero_of_mem hwL] at hw
    exact lt_irrefl 0 hw
  
  have displacement : ∀ y : Eucl N, y ∉ L → dist (ψ y) y ≤ Real.sqrt N := by
    intro y hy
    have hy' : ∀ i, ((fun i => ⌊y i⌋ : Fin N → ℤ) i : ℝ) ≤ y i ∧
        y i ≤ ((fun i => ⌊y i⌋ : Fin N → ℤ) i : ℝ) + 1 :=
      fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have hψ := H1 (fun i => ⌊y i⌋) y hy hy'
    rw [EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    have hle : ∀ i, dist (ψ y i) (y i) ^ 2 ≤ 1 := by
      intro i
      obtain ⟨a1, a2⟩ := hψ i
      obtain ⟨b1, b2⟩ := hy' i
      rw [Real.dist_eq]
      have h : |ψ y i - y i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h0 := abs_nonneg (ψ y i - y i)
      nlinarith
    calc ∑ i, dist (ψ y i) (y i) ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hle i
      _ = N := by simp
  
  
  
  have segment_slope : ∀ (K : ℝ) (x v : Eucl N),
      (∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∉ L ∧ c₁ / infDist (x + s • v) L ≤ K) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ Icc (0 : ℝ) 1,
        |s' - s| < δ → ‖ψ (x + s' • v) - ψ (x + s • v)‖ ≤ (K * ‖v‖ + ε) * |s' - s| := by
    intro K x v hseg s hs ε hε
    by_cases hv : v = 0
    · refine ⟨1, one_pos, fun s' _ _ => ?_⟩
      subst hv
      simp only [smul_zero, add_zero, sub_self, norm_zero, mul_zero, zero_add]
      positivity
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨hpL, hpK⟩ := hseg s hs
    obtain ⟨zp, τp, hτp, hzp⟩ := cube_ray (x + s • v) v
    obtain ⟨zm, τm, hτm, hzm⟩ := cube_ray (x + s • v) (-v)
    have hpzp : ∀ i, (zp i : ℝ) ≤ (x + s • v) i ∧ (x + s • v) i ≤ zp i + 1 := by
      intro i
      simpa using hzp 0 le_rfl hτp i
    have hpzm : ∀ i, (zm i : ℝ) ≤ (x + s • v) i ∧ (x + s • v) i ≤ zm i + 1 := by
      intro i
      simpa using hzm 0 le_rfl hτm i
    have hε' : 0 < ε / ‖v‖ := div_pos hε hvpos
    obtain ⟨δp, hδp, hp2⟩ := H2 zp (x + s • v) hpL hpzp (ε / ‖v‖) hε'
    obtain ⟨δm, hδm, hm2⟩ := H2 zm (x + s • v) hpL hpzm (ε / ‖v‖) hε'
    refine ⟨min (min τp τm) (min (δp / ‖v‖) (δm / ‖v‖)), by positivity, ?_⟩
    intro s' hs' hss'
    have hτp' : |s' - s| < τp := lt_of_lt_of_le hss' ((min_le_left _ _).trans (min_le_left _ _))
    have hτm' : |s' - s| < τm := lt_of_lt_of_le hss' ((min_le_left _ _).trans (min_le_right _ _))
    have hδp' : |s' - s| < δp / ‖v‖ :=
      lt_of_lt_of_le hss' ((min_le_right _ _).trans (min_le_left _ _))
    have hδm' : |s' - s| < δm / ‖v‖ :=
      lt_of_lt_of_le hss' ((min_le_right _ _).trans (min_le_right _ _))
    have hq : x + s' • v = (x + s • v) + (s' - s) • v := by rw [sub_smul]; abel
    have hqL : x + s' • v ∉ L := (hseg s' hs').1
    have hdist : dist (x + s' • v) (x + s • v) = |s' - s| * ‖v‖ := by
      rw [hq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    
    have key : ∀ (z : Fin N → ℤ) (δ' : ℝ), (∀ x' : Eucl N, x' ∉ L →
        (∀ i, (z i : ℝ) ≤ x' i ∧ x' i ≤ z i + 1) → dist x' (x + s • v) < δ' →
        dist (ψ x') (ψ (x + s • v)) ≤
          (c₁ / infDist (x + s • v) L + ε / ‖v‖) * dist x' (x + s • v)) →
        |s' - s| < δ' / ‖v‖ → (∀ i, (z i : ℝ) ≤ (x + s' • v) i ∧ (x + s' • v) i ≤ z i + 1) →
        ‖ψ (x + s' • v) - ψ (x + s • v)‖ ≤ (K * ‖v‖ + ε) * |s' - s| := by
      intro z δ' h2 hlt hmem
      have hd : dist (x + s' • v) (x + s • v) < δ' := by
        rw [hdist]
        rwa [lt_div_iff₀ hvpos] at hlt
      rw [← dist_eq_norm]
      calc dist (ψ (x + s' • v)) (ψ (x + s • v))
          ≤ (c₁ / infDist (x + s • v) L + ε / ‖v‖) * dist (x + s' • v) (x + s • v) :=
            h2 _ hqL hmem hd
        _ ≤ (K + ε / ‖v‖) * dist (x + s' • v) (x + s • v) := by gcongr
        _ = (K * ‖v‖ + ε) * |s' - s| := by rw [hdist]; field_simp
    rcases le_or_gt s s' with hle | hlt
    · refine key zp δp hp2 hδp' fun i => ?_
      have hts : 0 ≤ s' - s := sub_nonneg.2 hle
      have h := hzp (s' - s) hts (by rwa [abs_of_nonneg hts] at hτp') i
      have hcoord : (x + s' • v) i = (x + s • v) i + (s' - s) * v i := by
        rw [hq]
        simp
      rw [hcoord]
      exact h
    · refine key zm δm hm2 hδm' fun i => ?_
      have hts : 0 ≤ s - s' := by linarith
      have h := hzm (s - s') hts (by rw [abs_sub_comm, abs_of_nonneg hts] at hτm'; exact hτm') i
      have hcoord : (x + s' • v) i = (x + s • v) i + (s - s') * (-v) i := by
        rw [hq]
        simp
        ring
      rw [hcoord]
      exact h
  
  
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx x' hx'
  have hx0 : σ ≤ infDist x L := hx
  have hx0' : σ ≤ infDist x' L := hx'
  rw [NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal σ hσ.le]
  set c : ℝ := max (2 * c₁) (1 / 4 + 4 * Real.sqrt N) with hc
  have hc1 : 2 * c₁ ≤ c := le_max_left _ _
  have hc2 : 1 / 4 + 4 * Real.sqrt N ≤ c := le_max_right _ _
  have hxL : x ∉ L := notL x (lt_of_lt_of_le hσ hx0)
  have hx'L : x' ∉ L := notL x' (lt_of_lt_of_le hσ hx0')
  have hd0 : 0 ≤ dist x x' := dist_nonneg
  rcases le_or_gt (σ / 2) (dist x x') with hfar | hnear
  · have d1 := displacement x hxL
    have d2 := displacement x' hx'L
    have tri : dist (ψ x) (ψ x') ≤ dist x x' + 2 * Real.sqrt N := by
      calc dist (ψ x) (ψ x') ≤ dist (ψ x) x + dist x x' + dist x' (ψ x') :=
            dist_triangle4 _ _ _ _
        _ ≤ Real.sqrt N + dist x x' + Real.sqrt N := by rw [dist_comm x' (ψ x')]; gcongr
        _ = dist x x' + 2 * Real.sqrt N := by ring
    refine tri.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    have e1 : dist x x' * σ ≤ dist x x' * (1 / 4) := mul_le_mul_of_nonneg_left hσ4 hd0
    have e2 : Real.sqrt N * σ ≤ Real.sqrt N * (2 * dist x x') :=
      mul_le_mul_of_nonneg_left (by linarith) hsqrt
    have e3 : (1 / 4 + 4 * Real.sqrt N) * dist x x' ≤ c * dist x x' :=
      mul_le_mul_of_nonneg_right hc2 hd0
    nlinarith
  · set v := x' - x with hv
    have hnv : ‖v‖ = dist x x' := by rw [hv, ← dist_eq_norm, dist_comm]
    
    
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        x + s • v ∉ L ∧ c₁ / infDist (x + s • v) L ≤ 2 * c₁ / σ := by
      intro s hs
      have hdist : dist x (x + s • v) = s * dist x x' := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs.1, hnv]
      have h1 := infDist_le_infDist_add_dist (x := x) (y := x + s • v) (s := L)
      rw [hdist] at h1
      have h2 : s * dist x x' ≤ dist x x' := by nlinarith [hs.2]
      have hlow : σ / 2 < infDist (x + s • v) L := by linarith
      have hpos : 0 < infDist (x + s • v) L := by linarith
      refine ⟨notL _ hpos, ?_⟩
      calc c₁ / infDist (x + s • v) L ≤ c₁ / (σ / 2) :=
            div_le_div_of_nonneg_left hc₁ (by positivity) hlow.le
        _ = 2 * c₁ / σ := by field_simp
    
    
    have segment_estimate : ∀ (N : ℕ) (γ : ℝ → Eucl N) (K : ℝ),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ Icc (0 : ℝ) 1,
          |s' - s| < δ → ‖γ s' - γ s‖ ≤ (K + ε) * |s' - s|) → ‖γ 1 - γ 0‖ ≤ K := by
      intro N γ K h
      have hcont : ContinuousOn γ (Icc 0 1) := by
        intro s hs
        obtain ⟨δ, hδ, hδs⟩ := h s hs 1 one_pos
        rw [Metric.continuousWithinAt_iff]
        intro e he
        have hc : 0 < |K + 1| + 1 := by positivity
        refine ⟨min δ (e / (|K + 1| + 1)), lt_min hδ (div_pos he hc), fun x hx hxs => ?_⟩
        rw [Real.dist_eq] at hxs
        rw [dist_eq_norm]
        have h2 : |x - s| * (|K + 1| + 1) < e :=
          (lt_div_iff₀ hc).1 (lt_of_lt_of_le hxs (min_le_right _ _))
        calc ‖γ x - γ s‖ ≤ (K + 1) * |x - s| := hδs x hx (lt_of_lt_of_le hxs (min_le_left _ _))
          _ ≤ |K + 1| * |x - s| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
          _ < e := by nlinarith [abs_nonneg (x - s)]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hcont' : ContinuousOn (fun s : ℝ => ‖γ s - γ 0‖ - (K + ε) * s) (Icc 0 1) :=
        (hcont.sub continuousOn_const).norm.sub (continuousOn_const.mul continuousOn_id)
      have hdini : ∀ x ∈ Ico (0 : ℝ) 1,
          UpperRightDiniLE (fun s : ℝ => ‖γ s - γ 0‖ - (K + ε) * s) x 0 := by
        intro x hx η hη
        obtain ⟨δ, hδ, hδx⟩ := h x ⟨hx.1, hx.2.le⟩ ε hε
        have hx1 : x < 1 := hx.2
        filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right x hδ) hx1)] with y hy
        have hyx : 0 < y - x := sub_pos.2 hy.1
        have hya : y - x < δ := by
          have := lt_of_lt_of_le hy.2 (min_le_left _ _); linarith
        have hy1 : y ≤ 1 := (lt_of_lt_of_le hy.2 (min_le_right _ _)).le
        have hy0 : 0 ≤ y := le_trans hx.1 hy.1.le
        have hstep := hδx y ⟨hy0, hy1⟩ (by rw [abs_of_pos hyx]; exact hya)
        have hnorm : ‖γ y - γ 0‖ - ‖γ x - γ 0‖ ≤ ‖γ y - γ x‖ := by
          simpa using norm_sub_norm_le (γ y - γ 0) (γ x - γ 0)
        have hmain : ‖γ y - γ 0‖ - ‖γ x - γ 0‖ - (K + ε) * (y - x) ≤ 0 := by
          have h1 : ‖γ y - γ x‖ ≤ (K + ε) * (y - x) := by
            rw [abs_of_pos hyx] at hstep; exact hstep
          linarith
        have hsq : (‖γ y - γ 0‖ - (K + ε) * y) - (‖γ x - γ 0‖ - (K + ε) * x) ≤ η * (y - x) := by
          have hyx' : 0 ≤ y - x := hyx.le
          nlinarith [hmain, hη.le, hyx']
        rw [slope_def_field, div_le_iff₀ hyx]
        linarith
      have hanti := antitoneOn_of_upperRightDiniLE hcont' hdini
      have h10 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have h10' : ‖γ 1 - γ 0‖ ≤ K + ε := by simpa using h10
      linarith
    have hd := segment_estimate N (fun s => ψ (x + s • v))
      (2 * c₁ / σ * ‖v‖) (segment_slope (2 * c₁ / σ) x v hseg)
    simp only [one_smul, zero_smul, add_zero] at hd
    have hxv : x + v = x' := by rw [hv]; abel
    rw [hxv, hnv] at hd
    rw [dist_comm, dist_eq_norm]
    calc ‖ψ x' - ψ x‖ ≤ 2 * c₁ / σ * dist x x' := hd
      _ ≤ c / σ * dist x x' := by gcongr

 
theorem mem_unit_lattice_skeleton_of_int_coords : ∀ (m ℓ : ℕ) (x : Eucl (m + 1 + ℓ)), (∃ I : Finset (Fin (m + 1 + ℓ)), I.card = ℓ ∧ ∀ i ∈ I, ∃ k : ℤ, x i = k) → x ∈ ⋃ F : LatticeFaceIndex (m + 1) (m + 1 + ℓ), latticeFace 1 F := by
  rintro m ℓ x ⟨I, hIcard, hI⟩
  
  have hc : Iᶜ.card = m + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hIcard, Nat.add_sub_cancel]
  refine mem_iUnion.2 ⟨(fun i => ⌊x i⌋, Iᶜ.orderEmbOfFin hc), fun i => ⟨fun _ => ?_, fun hi => ?_⟩⟩
  · simp only [one_mul]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have hiI : i ∈ I := by
      by_contra h
      exact hi (by simpa [Finset.range_orderEmbOfFin] using h)
    obtain ⟨k, hk⟩ := hI i hiI
    simp only [one_mul, hk, Int.floor_intCast]

 
theorem exists_skeleton_deformation_retraction : ∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ c : ℝ≥0, ∀ a : Eucl (m + 1 + ℓ), ∑ i, (a i - 1 / 2) ^ 2 < 1 / 16 → ∀ La : Set (Eucl (m + 1 + ℓ)), La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧ ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} → ∃ ψ : Eucl (m + 1 + ℓ) → Eucl (m + 1 + ℓ), (∀ x, x ∉ La → ψ x ∈ ⋃ F : LatticeFaceIndex (m + 1) (m + 1 + ℓ), latticeFace 1 F) ∧ (∀ (z : Fin (m + 1 + ℓ) → ℤ) (x : Eucl (m + 1 + ℓ)), x ∉ La → (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) → ∀ i, (z i : ℝ) ≤ ψ x i ∧ ψ x i ≤ z i + 1) ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 → LipschitzOnWith (c / Real.toNNReal σ) ψ {x | σ ≤ infDist x La} := by
  intro m ℓ hℓ
  
  obtain ⟨c₁, hc₁, hcore⟩ := exists_unitCube_skeleton_retraction_lipschitz m ℓ hℓ
  obtain ⟨c, hc⟩ := lipschitzOnWith_of_cube_pointwise_lipschitz (m + 1 + ℓ) c₁ hc₁
  refine ⟨c, fun a ha La hLa => ?_⟩
  
  have ha' : ∀ i, 1 / 4 < a i ∧ a i < 3 / 4 := by
    intro i
    have hi : (a i - 1 / 2) ^ 2 < (1 / 4) ^ 2 :=
      calc (a i - 1 / 2) ^ 2 ≤ ∑ j, (a j - 1 / 2) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (a j - 1 / 2)) (Finset.mem_univ i)
        _ < 1 / 16 := ha
        _ = (1 / 4) ^ 2 := by norm_num
    obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' hi (by norm_num)
    constructor <;> linarith
  
  obtain ⟨ψ₀, hα, hβ, hγ⟩ := hcore a ha' La hLa
  obtain ⟨ψ, hskel, hcube, hloc⟩ :=
    exists_periodic_skeleton_retraction_of_cube_core m ℓ c₁ a La hLa ψ₀ hα hβ hγ
  
  
  exact ⟨ψ, fun x hx => mem_unit_lattice_skeleton_of_int_coords m ℓ (ψ x) (hskel x hx),
    hcube, hc La ψ hcube hloc⟩

 
private theorem tube_cover :
    ∀ (d k : ℕ), k ≤ d → ∀ (a : Eucl d) (La : Set (Eucl d)), La = {y | ∃ J : Finset (Fin d), J.card = k ∧ ∀ i ∈ J, ∃ n : ℤ, y i - a i = n} → ∀ (σ : ℝ) (x : Eucl d), infDist x La < σ → ∃ J : Finset (Fin d), J.card = k ∧ ∃ z : J → ℤ, ∑ i : J, (x i - a i - z i) ^ 2 < σ ^ 2 := by
  classical
  intro d k hkd a La hLa σ x hx
  subst hLa
  
  have hne : {y : Eucl d | ∃ J : Finset (Fin d), J.card = k ∧
      ∀ i ∈ J, ∃ n : ℤ, y i - a i = n}.Nonempty := by
    obtain ⟨J₀, -, hJ₀⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d))) (by simpa using hkd)
    exact ⟨a, J₀, hJ₀, fun i _ => ⟨0, by simp⟩⟩
  
  obtain ⟨y, ⟨J, hJ, hy⟩, hxy⟩ := (infDist_lt_iff hne).1 hx
  choose n hn using hy
  refine ⟨J, hJ, fun i => n i.1 i.2, ?_⟩
  calc ∑ i : J, (x i - a i - (n i.1 i.2 : ℝ)) ^ 2 = ∑ i ∈ J, (x i - y i) ^ 2 := by
        rw [← Finset.sum_coe_sort J]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hn i.1 i.2]
        ring
    _ ≤ ∑ i, (x i - y i) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    _ = dist x y ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        simp [Real.dist_eq, sq_abs]
    _ < σ ^ 2 := by gcongr

 
 
private theorem lattice_tubes_disjoint :
    ∀ (ι : Type) [Fintype ι] (g₀ b b' : EuclideanSpace ℝ ι) (σ σ' : ℝ), dist b g₀ < 1 / 4 → dist b' g₀ < 1 / 4 → 0 < σ → σ < 1 / 4 → 0 < σ' → σ' < 1 / 4 → Disjoint (closedBall b σ) (closedBall b' σ') → Disjoint {y : EuclideanSpace ℝ ι | ∃ z : ι → ℤ, ∑ i, (y i - b i - z i) ^ 2 < σ ^ 2} {y : EuclideanSpace ℝ ι | ∃ z : ι → ℤ, ∑ i, (y i - b' i - z i) ^ 2 < σ' ^ 2} := by
  intro ι _ g₀ b b' σ σ' hb hb' hσ hσ4 hσ' hσ'4 hbb'
  rw [Set.disjoint_left]
  rintro y ⟨z, hz⟩ ⟨z', hz'⟩
  
  obtain ⟨w, hw⟩ : ∃ w : (ι → ℤ) → EuclideanSpace ℝ ι, ∀ z i, w z i = y i - z i :=
    ⟨fun z => WithLp.toLp 2 fun i => y i - z i, fun _ _ => rfl⟩
  
  have hdist : ∀ (c : EuclideanSpace ℝ ι) (z : ι → ℤ) (τ : ℝ), 0 < τ →
      ∑ i, (y i - c i - z i) ^ 2 < τ ^ 2 → dist (w z) c < τ := by
    intro c z τ hτ h
    refine lt_of_pow_lt_pow_left₀ 2 hτ.le ?_
    rw [EuclideanSpace.dist_sq_eq]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ => ?_) h
    rw [Real.dist_eq, sq_abs, hw]
    ring
  have h1 := hdist b z σ hσ hz
  have h2 := hdist b' z' σ' hσ' hz'
  by_cases hzz : z = z'
  · subst hzz
    exact Set.disjoint_left.1 hbb' (mem_closedBall.2 h1.le) (mem_closedBall.2 h2.le)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hzz
    have hint : (1 : ℝ) ≤ |(z j : ℝ) - z' j| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj)
    have hcoord : |(z j : ℝ) - z' j| ≤ dist (w z') (w z) := by
      have h := PiLp.dist_apply_le (w z') (w z) j
      rw [Real.dist_eq, hw, hw] at h
      convert h using 2
      ring
    have hg : dist (w z) g₀ < 1 / 2 := by
      calc dist (w z) g₀ ≤ dist (w z) b + dist b g₀ := dist_triangle _ _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add (h1.trans hσ4) hb
        _ = 1 / 2 := by norm_num
    have hg' : dist (w z') g₀ < 1 / 2 := by
      calc dist (w z') g₀ ≤ dist (w z') b' + dist b' g₀ := dist_triangle _ _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add (h2.trans hσ'4) hb'
        _ = 1 / 2 := by norm_num
    have hzz' : dist (w z') (w z) < 1 := by
      calc dist (w z') (w z) ≤ dist (w z') g₀ + dist (w z) g₀ := dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hg' hg
        _ = 1 := by norm_num
    linarith

 
 
theorem volume_bad_periodic_tube_centers_le :
    ∀ (ι : Type) [Fintype ι] (X : Type) [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ →
      ∀ p : X → EuclideanSpace ℝ ι, Measurable p → ∀ (g₀ : EuclideanSpace ℝ ι) (β : ℝ), 0 < β →
        volume {g : EuclideanSpace ℝ ι | dist g g₀ < 1 / 4 ∧ ∃ σ : ℝ, 0 < σ ∧ σ < 1 / 4 ∧
          ENNReal.ofReal (β * σ ^ Fintype.card ι) * μ univ <
            μ {x | ∃ z : ι → ℤ, ∑ i, (p x i - g i - z i) ^ 2 < σ ^ 2}} ≤
          ENNReal.ofReal (10 ^ Fintype.card ι / β) := by
  intro ι _ X _ μ hμ p hp g₀ β hβ
  set Bad := {g : EuclideanSpace ℝ ι | dist g g₀ < 1 / 4 ∧ ∃ σ : ℝ, 0 < σ ∧ σ < 1 / 4 ∧
    ENNReal.ofReal (β * σ ^ Fintype.card ι) * μ univ <
      μ {x | ∃ z : ι → ℤ, ∑ i, (p x i - g i - z i) ^ 2 < σ ^ 2}}
  
  have hmeas : ∀ (g : EuclideanSpace ℝ ι) (σ : ℝ),
      MeasurableSet {x | ∃ z : ι → ℤ, ∑ i, (p x i - g i - z i) ^ 2 < σ ^ 2} := by
    intro g σ
    have hopen : IsOpen
        {y : EuclideanSpace ℝ ι | ∃ z : ι → ℤ, ∑ i, (y i - g i - z i) ^ 2 < σ ^ 2} := by
      simp only [ofPred_exists]
      exact isOpen_iUnion fun z => isOpen_lt (continuous_finsetSum _ fun i _ =>
        (((PiLp.continuous_apply 2 _ i).sub continuous_const).sub continuous_const).pow 2)
        continuous_const
    exact hp hopen.measurableSet
  
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · have hempty : Bad = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun g hg => ?_
      obtain ⟨σ, -, -, hlt⟩ := hg.2
      rw [h0, mul_zero] at hlt
      exact hlt.ne' (measure_mono_null (subset_univ _) h0)
    rw [hempty, measure_empty]
    exact zero_le
  
  have hex : ∀ b : EuclideanSpace ℝ ι, ∃ σ : ℝ, b ∈ Bad → 0 < σ ∧ σ < 1 / 4 ∧
      ENNReal.ofReal (β * σ ^ Fintype.card ι) * μ univ <
        μ {x | ∃ z : ι → ℤ, ∑ i, (p x i - b i - z i) ^ 2 < σ ^ 2} := by
    intro b
    by_cases hb : b ∈ Bad
    · obtain ⟨σ, hσ⟩ := hb.2
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose r hr using hex
  have vitali_volume_bound :
      ∀ (ι : Type) [Fintype ι] (S : Set (EuclideanSpace ℝ ι)) (r : EuclideanSpace ℝ ι → ℝ)
        (R M : ℝ), (∀ b ∈ S, 0 < r b ∧ r b ≤ R) →
        (∀ u ⊆ S, u.PairwiseDisjoint (fun b => closedBall b (r b)) →
          u.Countable ∧ ∑' b : u, ENNReal.ofReal (r b ^ Fintype.card ι) ≤ ENNReal.ofReal M) →
        volume S ≤ ENNReal.ofReal (10 ^ Fintype.card ι * M) := by
    intro ι _ S r R M hr hpack
  
    obtain ⟨u, huS, hdisj, hcov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S (fun b => b) r R
        (fun a ha => (hr a ha).2) 5 (by norm_num)
    obtain ⟨hcount, hsum⟩ := hpack u huS hdisj
    have hSsub : S ⊆ ⋃ b ∈ u, closedBall b (5 * r b) := by
      intro a ha
      obtain ⟨b, hb, hsub⟩ := hcov a ha
      exact mem_biUnion hb (hsub (mem_closedBall_self (hr a ha).1.le))
  
    have hball : ∀ b ∈ u, volume (closedBall b (5 * r b)) ≤
        ENNReal.ofReal (10 ^ Fintype.card ι) * ENNReal.ofReal (r b ^ Fintype.card ι) := by
      intro b hb
      have hrb := (hr b (huS hb)).1
      calc volume (closedBall b (5 * r b))
          ≤ ENNReal.ofReal ((2 * (5 * r b)) ^ Fintype.card ι) :=
            have hsub : closedBall b (5 * r b) ⊆
                WithLp.ofLp ⁻¹' closedBall (WithLp.ofLp b) (5 * r b) := fun w hw =>
              (dist_pi_le_iff (by positivity)).2 fun i =>
                (PiLp.dist_apply_le w b i).trans (mem_closedBall.1 hw)
            calc volume (closedBall b (5 * r b))
                ≤ volume (WithLp.ofLp ⁻¹' closedBall (WithLp.ofLp b) (5 * r b)) := measure_mono hsub
              _ = volume (closedBall (WithLp.ofLp b) (5 * r b)) :=
                  (PiLp.volume_preserving_ofLp ι).measure_preimage
                    measurableSet_closedBall.nullMeasurableSet
              _ = ENNReal.ofReal ((2 * (5 * r b)) ^ Fintype.card ι) :=
                  Real.volume_pi_closedBall _ (by positivity)
        _ = ENNReal.ofReal (10 ^ Fintype.card ι) * ENNReal.ofReal (r b ^ Fintype.card ι) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          ring_nf
    calc volume S ≤ volume (⋃ b ∈ u, closedBall b (5 * r b)) := measure_mono hSsub
      _ ≤ ∑' b : u, volume (closedBall (b : EuclideanSpace ℝ ι) (5 * r b)) :=
          measure_biUnion_le _ hcount _
      _ ≤ ∑' b : u, ENNReal.ofReal (10 ^ Fintype.card ι) * ENNReal.ofReal (r b ^ Fintype.card ι) :=
          ENNReal.tsum_le_tsum fun b => hball b b.2
      _ = ENNReal.ofReal (10 ^ Fintype.card ι) * ∑' b : u, ENNReal.ofReal (r b ^ Fintype.card ι) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (10 ^ Fintype.card ι) * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (10 ^ Fintype.card ι * M) := (ENNReal.ofReal_mul (by positivity)).symm
  have key := vitali_volume_bound ι Bad r (1 / 4) (1 / β)
    (fun b hb => ⟨(hr b hb).1, (hr b hb).2.1.le⟩) ?_
  · rwa [mul_one_div] at key
  
  intro u hu hdisj
  set A : u → Set X := fun b =>
    {x | ∃ z : ι → ℤ, ∑ i, (p x i - (b : EuclideanSpace ℝ ι) i - z i) ^ 2 < r b ^ 2}
  have hAm : ∀ b, MeasurableSet (A b) := fun b => hmeas _ _
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro b b' hne
    exact (lattice_tubes_disjoint ι g₀ b b' (r b) (r b') (hu b.2).1 (hu b'.2).1
      (hr b (hu b.2)).1 (hr b (hu b.2)).2.1 (hr b' (hu b'.2)).1 (hr b' (hu b'.2)).2.1
      (hdisj b.2 b'.2 (Subtype.coe_injective.ne hne))).preimage p
  have hApos : ∀ b : u, 0 < μ (A b) := fun b => zero_le.trans_lt (hr b (hu b.2)).2.2
  
  have hcount : u.Countable := by
    have h : (univ : Set u).Countable :=
      (Measure.countable_meas_pos_of_disjoint_iUnion hAm hAd).mono fun b _ => hApos b
    exact countable_coe_iff.1 (countable_univ_iff.1 h)
  refine ⟨hcount, ?_⟩
  
  have hsum : (∑' b : u, ENNReal.ofReal (β * r b ^ Fintype.card ι)) * μ univ ≤ 1 * μ univ := by
    rw [← ENNReal.tsum_mul_right, one_mul]
    calc ∑' b : u, ENNReal.ofReal (β * r b ^ Fintype.card ι) * μ univ
        ≤ ∑' b : u, μ (A b) := ENNReal.tsum_le_tsum fun b => (hr b (hu b.2)).2.2.le
      _ ≤ μ (⋃ b, A b) := tsum_meas_le_meas_iUnion_of_disjoint μ hAm hAd
      _ ≤ μ univ := measure_mono (subset_univ _)
  have h1 := (ENNReal.mul_le_mul_iff_left h0 (measure_ne_top μ univ)).1 hsum
  simp_rw [ENNReal.ofReal_mul hβ.le, ENNReal.tsum_mul_left] at h1
  rw [one_div, ENNReal.ofReal_inv_of_pos hβ, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact h1

 
theorem volume_unitCube_proj_preimage_le :
    ∀ (ι : Type) [Fintype ι] (J : Finset ι) (B : Set (EuclideanSpace ℝ J)),
      volume {a : EuclideanSpace ℝ ι | (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
        WithLp.toLp 2 (fun i : J => a i) ∈ B} ≤ volume B := by
  intro ι _ J B
  classical
  
  
  
  let e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ J))
  have he : MeasurePreserving e := by
    convert (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).trans
      (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ J))
  
  let B' : Set (J → ℝ) := MeasurableEquiv.toLp 2 (J → ℝ) ⁻¹' B
  let C : Set ({i // i ∉ J} → ℝ) := univ.pi fun _ => Icc 0 1
  have hsub : {a : EuclideanSpace ℝ ι | (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
      WithLp.toLp 2 (fun i : J => a i) ∈ B} ⊆ e ⁻¹' (B' ×ˢ C) :=
    fun a ha => ⟨ha.2, fun i _ => ha.1 i⟩
  
  have hB' : volume B' = volume B :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp J).symm.measure_preimage_equiv B
  have hC : volume C = 1 := by
    simp only [C, volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      Finset.prod_const_one]
  
  calc volume {a : EuclideanSpace ℝ ι | (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
        WithLp.toLp 2 (fun i : J => a i) ∈ B}
      ≤ volume (e ⁻¹' (B' ×ˢ C)) := measure_mono hsub
    _ = volume B' * volume C := by
      rw [he.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
    _ = volume B := by rw [hB', hC, mul_one]

 
theorem isClosed_lattice_skeleton :
    ∀ (n N : ℕ) (ρ : ℝ), 0 < ρ → IsClosed (⋃ F : LatticeFaceIndex n N, latticeFace ρ F) := by
  intro n N ρ hρ
  
  have hclosed : ∀ F : LatticeFaceIndex n N, IsClosed (latticeFace ρ F) := by
    intro F
    rw [latticeFace, ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have hc : Continuous fun x : Eucl N => x i := PiLp.continuous_apply 2 _ i
    by_cases hi : i ∈ range F.2
    · simpa [hi, ofPred_and] using
        (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    · simpa [hi] using isClosed_eq hc continuous_const
  
  refine LocallyFinite.isClosed_iUnion (fun x => ?_) hclosed
  refine ⟨ball x ρ, ball_mem_nhds x hρ, ?_⟩
  let T : Fin N → Set ℤ := fun i => ((↑) : ℤ → ℝ) ⁻¹' Ioo (x i / ρ - 2) (x i / ρ + 2)
  have hT : ∀ i, (T i).Finite := fun i => by
    simp only [T, Int.preimage_Ioo]
    exact finite_Ioo _ _
  refine ((Finite.pi hT).prod (toFinite (univ : Set (IncreasingMultiIndex n N)))).subset ?_
  rintro ⟨z, α⟩ ⟨y, hyF, hyB⟩
  refine ⟨fun i _ => ?_, mem_univ _⟩
  
  have hy : ρ * (z i : ℝ) ≤ y i ∧ y i ≤ ρ * (z i : ℝ) + ρ := by
    by_cases hi : i ∈ range α
    · have h : ρ * (z i : ℝ) ≤ y i ∧ y i ≤ ρ * ((z i : ℝ) + 1) := (hyF i).1 hi
      exact ⟨h.1, by linarith [h.2]⟩
    · have h : y i = ρ * (z i : ℝ) := (hyF i).2 hi
      exact ⟨h.ge, by linarith⟩
  
  have hxy : |y i - x i| < ρ := by
    have h1 : dist y x < ρ := hyB
    have h2 : dist (y i) (x i) ≤ dist y x := PiLp.dist_apply_le y x i
    rw [Real.dist_eq] at h2
    linarith
  obtain ⟨hxy1, hxy2⟩ := abs_lt.1 hxy
  change x i / ρ - 2 < (z i : ℝ) ∧ (z i : ℝ) < x i / ρ + 2
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hρ]
    linarith [hy.2]
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hρ]
    linarith [hy.1]

 
theorem exists_good_slice_radius_of_lintegral_le :
    ∀ (a b : ℝ) (g : ℝ → ℝ≥0∞) (K : ℝ≥0∞) (N : Set ℝ), a < b → Measurable g → ∫⁻ t in Ioo a b, g t ≤ K → volume N = 0 → ∃ t ∈ Ioo a b, t ∉ N ∧ g t ≤ 2 * K / ENNReal.ofReal (b - a) := by
  intro a b g K N hab hg hK hN
  
  set ℓ : ℝ≥0∞ := ENNReal.ofReal (b - a)
  have hℓ0 : ℓ ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have hℓtop : ℓ ≠ ∞ := ENNReal.ofReal_ne_top
  have hvol : volume (Ioo a b) = ℓ := Real.volume_Ioo
  set s : ℝ≥0∞ := 2 * K / ℓ with hsdef
  set B : Set ℝ := Ioo a b ∩ {t | s < g t} with hBdef
  
  have hB : volume B < ℓ := by
    rcases eq_or_ne K ∞ with hKtop | hKtop
    · have hs : s = ∞ := by
        rw [hsdef, hKtop, ENNReal.mul_top two_ne_zero, ENNReal.top_div_of_ne_top hℓtop]
      have hB0 : B = ∅ := by
        ext t
        simp [hBdef, hs]
      rw [hB0, measure_empty]
      exact pos_iff_ne_zero.2 hℓ0
    rcases eq_or_ne K 0 with hK0 | hK0
    · have hs : s = 0 := by rw [hsdef, hK0, mul_zero, ENNReal.zero_div]
      have hint : ∫⁻ t in Ioo a b, g t = 0 := le_antisymm (hK.trans hK0.le) zero_le
      have hae : g =ᵐ[volume.restrict (Ioo a b)] 0 := (lintegral_eq_zero_iff hg).1 hint
      have hB0 : volume B = 0 := by
        refine measure_mono_null (t := {t | g t ≠ 0} ∩ Ioo a b) ?_ ?_
        · rintro t ⟨htI, hts⟩
          exact ⟨(hs ▸ hts : (0 : ℝ≥0∞) < g t).ne', htI⟩
        · refine le_antisymm ((Measure.le_restrict_apply _ _).trans (le_of_eq ?_)) zero_le
          exact ae_iff.1 hae
      rw [hB0]
      exact pos_iff_ne_zero.2 hℓ0
    · have hsℓ : s * ℓ = 2 * K := ENNReal.div_mul_cancel hℓ0 hℓtop
      have hmarkov : s * volume.restrict (Ioo a b) {t | s ≤ g t} ≤ K :=
        (mul_meas_ge_le_lintegral hg s).trans hK
      have hBsub : B ⊆ {t | s ≤ g t} ∩ Ioo a b := fun t ht =>
        ⟨show s ≤ g t from le_of_lt ht.2, ht.1⟩
      have hBle : volume B ≤ volume.restrict (Ioo a b) {t | s ≤ g t} :=
        (measure_mono hBsub).trans (Measure.le_restrict_apply _ _)
      refine hBle.trans_lt (lt_of_not_ge fun hle => hK0 ?_)
      have h2K : K + K ≤ K + 0 := by
        rw [add_zero, ← two_mul, ← hsℓ]
        calc s * ℓ ≤ s * volume.restrict (Ioo a b) {t | s ≤ g t} := by gcongr
          _ ≤ K := hmarkov
      exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hKtop).1 h2K)
  
  have hsub : ¬ Ioo a b ⊆ B ∪ N := by
    intro h
    refine (lt_irrefl ℓ) (lt_of_le_of_lt ?_ hB)
    calc ℓ = volume (Ioo a b) := hvol.symm
      _ ≤ volume (B ∪ N) := measure_mono h
      _ ≤ volume B + volume N := measure_union_le _ _
      _ = volume B := by rw [hN, add_zero]
  
  obtain ⟨t, htI, htBN⟩ := not_subset.1 hsub
  exact ⟨t, htI, fun htN => htBN (Or.inr htN), not_lt.1 fun hts => htBN (Or.inl ⟨htI, hts⟩)⟩

 
theorem CurrentOn.exists_weak_limit_of_summable_increments : ∀ (N k : ℕ) (A B : ℕ → CurrentOn (univ : Set (Eucl N)) k), (∀ ν ω, A (ν + 1) ω = A ν ω + B ν ω) → (∑' ν, (B ν).mass) < ∞ → ∃ A' : CurrentOn (univ : Set (Eucl N)) k, WeaklyConvergesOn A A' ∧ A'.mass ≤ (A 0).mass + ∑' ν, (B ν).mass ∧ (∀ (ν : ℕ) (Dν : CurrentOn (univ : Set (Eucl N)) k), (∀ ω, Dν ω = A' ω - A ν ω) → Dν.mass ≤ ∑' μ, (B (μ + ν)).mass) ∧ ∀ F : Set (Eucl N), IsClosed F → (∀ ν, (A ν).support ⊆ F) → A'.support ⊆ F := by
  intro N k A B hAB hB
  
  
  have hS : ∀ ν : ℕ, ∃ S : CurrentOn (univ : Set (Eucl N)) k,
      (∀ ω, HasSum (fun μ => B (μ + ν) ω) (S ω)) ∧ S.mass ≤ ∑' μ, (B (μ + ν)).mass := by
    intro ν
    
    have hfin : ∀ W, IsCompactlyContainedOpen W (univ : Set (Eucl N)) →
        (∑' μ, (((fun _ : ℕ => (1 : ℤ)) μ).natAbs : ℝ≥0∞) * (B (μ + ν)).massOn W) < ∞ := by
      intro W _
      simp only [Int.natAbs_one, Nat.cast_one, one_mul]
      calc ∑' μ, (B (μ + ν)).massOn W ≤ ∑' μ, (B (μ + ν)).mass :=
            ENNReal.tsum_le_tsum fun μ => (B (μ + ν)).massOn_mono (subset_univ W)
        _ ≤ ∑' μ, (B μ).mass :=
            ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective ν) fun μ => (B μ).mass
        _ < ∞ := hB
    obtain ⟨S, hsum, hmass⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_series_current N k univ isOpen_univ
      (fun μ => B (μ + ν)) (fun _ => 1) hfin
    refine ⟨S, fun ω => ?_, ?_⟩
    · simpa only [Int.cast_one, one_mul] using hsum ω
    · simpa only [CurrentOn.mass, Int.natAbs_one, Nat.cast_one, one_mul] using hmass univ
  choose S hSsum hSmass using hS
  have hS0 : ∀ ω, HasSum (fun μ => B μ ω) (S 0 ω) := fun ω => by
    simpa only [add_zero] using hSsum 0 ω
  
  obtain ⟨A', hA'⟩ : ∃ A' : CurrentOn (univ : Set (Eucl N)) k,
      ∀ ω, A' ω = A 0 ω + S 0 ω :=
    ⟨⟨(A 0).toAlgebraicCurrent + (S 0).toAlgebraicCurrent, fun ωs h => by
      simpa only [LinearMap.add_apply, add_zero] using
        ((A 0).continuous' ωs h).add ((S 0).continuous' ωs h)⟩, fun ω => rfl⟩
  
  have htel : ∀ ν ω, A ν ω = A 0 ω + ∑ μ ∈ Finset.range ν, B μ ω := by
    intro ν ω
    induction ν with
    | zero => simp
    | succ ν ih => rw [hAB, ih, Finset.sum_range_succ, add_assoc]
  
  have hconv : WeaklyConvergesOn A A' := by
    intro ω
    rw [hA']
    exact ((hS0 ω).tendsto_sum_nat.const_add (A 0 ω)).congr fun ν => (htel ν ω).symm
  refine ⟨A', hconv, ?_, fun ν Dν hD => ?_, fun F hF hAF =>
    support_weak_limit_subset N k univ isOpen_univ F A A' hF hAF hconv⟩
  · have hS0mass : (S 0).mass ≤ ∑' ν, (B ν).mass := by
      simpa only [add_zero] using hSmass 0
    refine sSup_le ?_
    rintro _ ⟨ω, hω, rfl⟩
    calc ENNReal.ofReal (A' ω) = ENNReal.ofReal (A 0 ω + S 0 ω) := by rw [hA']
      _ ≤ ENNReal.ofReal (A 0 ω) + ENNReal.ofReal (S 0 ω) := ENNReal.ofReal_add_le
      _ ≤ (A 0).mass + (S 0).mass := add_le_add ((A 0).le_massOn hω) ((S 0).le_massOn hω)
      _ ≤ (A 0).mass + ∑' ν, (B ν).mass := add_le_add le_rfl hS0mass
  · have hDS : Dν = S ν := by
      ext ω
      have h := (hS0 ω).summable.sum_add_tsum_nat_add ν
      rw [(hSsum ν ω).tsum_eq, (hS0 ω).tsum_eq] at h
      rw [hD, hA', htel ν ω, ← h]
      ring
    rw [hDS]
    exact hSmass ν

 
theorem CurrentOn.IsIntegerMultiplicity.tendsto_contDiff_pushforward_eq_lipschitzPushforward : ∀ (P Q k : ℕ) (X : CurrentOn (univ : Set (Eucl P)) k) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) k), IsRectifiableTriple (univ : Set (Eucl P)) k M θ ξ → (∀ x ∈ M, ∃ j : ℕ, θ x = j) → (∀ ω : TestFormOn (univ : Set (Eucl P)) k, X ω = rectifiableCurrentIntegral k M θ ξ ω) → ∀ (g : Eucl P → Eucl Q) (Λ : ℝ≥0), LipschitzWith Λ g → (∀ K : Set (Eucl Q), IsCompact K → IsCompact (g ⁻¹' K ∩ X.support)) → ∃ S : CurrentOn (univ : Set (Eucl Q)) k, IsLipschitzPushforward X g S ∧ IsIntegerMultiplicity S ∧ ∀ (gj : ℕ → Eucl P → Eucl Q) (Λ' : ℝ≥0), (∀ j, ContDiff ℝ 1 (gj j)) → (∀ j, LipschitzWith Λ' (gj j)) → TendstoUniformly gj g atTop → ∀ ω : TestFormOn (univ : Set (Eucl Q)) k, Tendsto (fun j => ∫ x in M, θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) ((ω : EuclideanForm (Eucl Q) k) (gj j x)) ∂(μHE[k] : Measure (Eucl P))) atTop (𝓝 (S ω)) := by
  intro P Q k X M θ ξ hM hθ hX g Λ hg hprop
  have hLPF := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.lipschitz_pushforward_isIntegerMultiplicity
  
  obtain ⟨S, hSpush, hSint⟩ := hLPF P Q k univ univ isOpen_univ isOpen_univ X g
    ⟨M, θ, ξ, hM, hθ, hX⟩ (locallyLipschitzOn_univ.2 hg.locallyLipschitz) (mapsTo_univ g univ)
    fun K hK _ => hprop K hK
  refine ⟨S, hSpush, hSint, ?_⟩
  obtain ⟨M', θ', ξ', L', hM', hX', hL', hS⟩ := hSpush
  intro gj Λ' hgj hgjL hgjg ω
  
  
  obtain ⟨hMM', hθξ⟩ := IsRectifiableTriple.unique_on_open P k univ univ isOpen_univ subset_rfl
    M M' θ θ' ξ ξ' hM hM' fun ω _ => (hX ω).symm.trans (hX' ω)
  have hrestr : (μHE[k] : Measure (Eucl P)).restrict M =
      (μHE[k] : Measure (Eucl P)).restrict M' := by
    refine Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.1 ?_)
    simpa only [inter_univ] using hMM'
  have hθξM : ∀ᵐ x ∂((μHE[k] : Measure (Eucl P)).restrict M), θ x = θ' x ∧ ξ x = ξ' x := by
    simpa only [inter_univ] using hθξ
  
  
  have hL : ∀ᵐ x ∂((μHE[k] : Measure (Eucl P)).restrict M), ∀ Tx : Submodule ℝ (Eucl P),
      HasWeightedApproximateTangentSpaceAt k M θ x Tx →
        ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => g (x + t • v)) (L' x v) 0 := by
    have hL'M := hL'
    rw [← hrestr] at hL'M
    filter_upwards [hL'M, hθξM] with x hx hxθξ Tx hTx
    exact hx Tx (DifferentialGeometry.Analysis.GeometricMeasure.Currents.hasWeightedApproximateTangentSpaceAt_congr_on_open P k M M' θ θ' x univ isOpen_univ
      (mem_univ x) hMM' (hθξ.mono fun y hy => hy.1) hxθξ.1 Tx hTx)
  
  
  have hint : ∀ K : Set (Eucl Q), IsCompact K →
      IntegrableOn θ (M ∩ g ⁻¹' K) (μHE[k] : Measure (Eucl P)) := by
    intro K hK
    refine (hM.integrableOn _ (hprop K hK) (subset_univ _)).mono_set_ae (ae_le_set.2 ?_)
    refine measure_mono_null ?_ (DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.rectifiable_support_null P k univ X M θ ξ hM hX)
    rintro x ⟨⟨hxM, hxK⟩, hx⟩
    exact ⟨hxM, fun hxX => hx ⟨hxM, hxK, hxX⟩⟩
  
  have hconv := DifferentialGeometry.Analysis.GeometricMeasure.Currents.chart_convergence P Q k M θ ξ g Λ L' hM hg hL hint
    gj Λ' hgj hgjL hgjg (ω : EuclideanForm (Eucl Q) k) ω.property.1.1.continuous
    ω.property.1.2
  
  have hlim : ∫ x in M, θ x * nVectorPushforward k (L' x) (ξ x)
      ((ω : EuclideanForm (Eucl Q) k) (g x)) ∂(μHE[k] : Measure (Eucl P)) = S ω := by
    rw [hS ω, ← hrestr]
    refine integral_congr_ae ?_
    filter_upwards [hθξM] with x hx
    rw [hx.1, hx.2]
  rw [← hlim]
  exact hconv

 
theorem exists_good_dualSkeleton_center : ∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ c : ℝ≥0, ∀ μ₁ μ₂ : Measure (Eucl (m + 1 + ℓ)), IsFiniteMeasure μ₁ → IsFiniteMeasure μ₂ → ∃ a : Eucl (m + 1 + ℓ), ∑ i, (a i - 1 / 2) ^ 2 < 1 / 16 ∧ ∀ La : Set (Eucl (m + 1 + ℓ)), La = {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧ ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} → ∀ σ : ℝ, 0 < σ → σ < 1 / 4 → μ₁ {x | infDist x La < σ} ≤ c * ENNReal.ofReal (σ ^ (m + 2)) * μ₁ univ ∧ μ₂ {x | infDist x La < σ} ≤ c * ENNReal.ofReal (σ ^ (m + 2)) * μ₂ univ := by
  intro m ℓ hℓ
  have hkd : m + 2 ≤ m + 1 + ℓ := by omega
  generalize m + 1 + ℓ = d at hkd ⊢
  
  set 𝒥 : Finset (Finset (Fin d)) := Finset.univ.filter (fun J => J.card = m + 2)
  set N : ℕ := 𝒥.card
  
  set q : Eucl d := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hball_pos : 0 < volume (ball q (1 / 4 : ℝ)) := measure_ball_pos _ _ (by norm_num)
  have hball_lt : volume (ball q (1 / 4 : ℝ)) < ∞ := measure_ball_lt_top
  set V : ℝ := (volume (ball q (1 / 4 : ℝ))).toReal
  have hV : 0 < V := ENNReal.toReal_pos hball_pos.ne' hball_lt.ne
  have hVball : ENNReal.ofReal V = volume (ball q (1 / 4 : ℝ)) := ENNReal.ofReal_toReal hball_lt.ne
  
  set β : ℝ := (2 * N * 10 ^ (m + 2) + 1) / V with hβ_def
  have hβ : 0 < β := by positivity
  have hβV : 2 * N * (10 ^ (m + 2) / β) < V := by
    rw [hβ_def, div_div_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨Real.toNNReal (N * β), ?_⟩
  intro μ₁ μ₂ h₁ h₂
  
  
  let Bad : ∀ J : Finset (Fin d), Measure (Eucl d) → Set (EuclideanSpace ℝ J) := fun J μ =>
    {g : EuclideanSpace ℝ J | dist g (WithLp.toLp 2 (fun i : J => q i)) < 1 / 4 ∧
      ∃ σ : ℝ, 0 < σ ∧ σ < 1 / 4 ∧ ENNReal.ofReal (β * σ ^ Fintype.card J) * μ univ <
        μ {x | ∃ z : J → ℤ, ∑ i, ((WithLp.toLp 2 (fun i : J => x i) : EuclideanSpace ℝ J) i -
          g i - z i) ^ 2 < σ ^ 2}}
  let A : Finset (Fin d) → Measure (Eucl d) → Set (Eucl d) := fun J μ =>
    {a : Eucl d | (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ WithLp.toLp 2 (fun i : J => a i) ∈ Bad J μ}
  
  have hA : ∀ J ∈ 𝒥, ∀ μ : Measure (Eucl d), IsFiniteMeasure μ →
      volume (A J μ) ≤ ENNReal.ofReal (10 ^ (m + 2) / β) := by
    intro J hJ μ hμ
    have hJc : J.card = m + 2 := (Finset.mem_filter.mp hJ).2
    have hp : Measurable
        (fun x : Eucl d => (WithLp.toLp 2 (fun i : J => x i) : EuclideanSpace ℝ J)) :=
      Continuous.measurable (by fun_prop)
    have h1 := volume_unitCube_proj_preimage_le (Fin d) J (Bad J μ)
    have h2 := volume_bad_periodic_tube_centers_le J (Eucl d) μ hμ
      (fun x : Eucl d => (WithLp.toLp 2 (fun i : J => x i) : EuclideanSpace ℝ J)) hp
      (WithLp.toLp 2 (fun i : J => q i)) β hβ
    have h3 : ENNReal.ofReal (10 ^ Fintype.card J / β) = ENNReal.ofReal (10 ^ (m + 2) / β) := by
      rw [Fintype.card_coe, hJc]
    exact h1.trans (h2.trans_eq h3)
  
  have hU : volume (⋃ J ∈ 𝒥, (A J μ₁ ∪ A J μ₂)) < volume (ball q (1 / 4 : ℝ)) := by
    calc volume (⋃ J ∈ 𝒥, (A J μ₁ ∪ A J μ₂))
        ≤ ∑ J ∈ 𝒥, volume (A J μ₁ ∪ A J μ₂) := measure_biUnion_finset_le _ _
      _ ≤ ∑ J ∈ 𝒥, (ENNReal.ofReal (10 ^ (m + 2) / β) + ENNReal.ofReal (10 ^ (m + 2) / β)) :=
          Finset.sum_le_sum fun J hJ =>
            (measure_union_le _ _).trans (add_le_add (hA J hJ μ₁ h₁) (hA J hJ μ₂ h₂))
      _ = ENNReal.ofReal (2 * N * (10 ^ (m + 2) / β)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ < ENNReal.ofReal V := (ENNReal.ofReal_lt_ofReal_iff hV).mpr hβV
      _ = volume (ball q (1 / 4 : ℝ)) := hVball
  
  obtain ⟨a, haball, haA⟩ : ∃ a ∈ ball q (1 / 4 : ℝ), a ∉ ⋃ J ∈ 𝒥, (A J μ₁ ∪ A J μ₂) := by
    by_contra h
    push Not at h
    exact absurd (measure_mono (μ := volume) h) (not_le.mpr hU)
  have hdist : dist a q < 1 / 4 := mem_ball.mp haball
  have hqi : ∀ i, q i = 1 / 2 := fun i => rfl
  
  have hcube : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := by
    intro i
    have h := (PiLp.dist_apply_le a q i).trans_lt hdist
    rw [Real.dist_eq, hqi] at h
    have h' := abs_lt.mp h
    constructor <;> linarith [h'.1, h'.2]
  
  have hdistJ : ∀ J : Finset (Fin d), dist (WithLp.toLp 2 (fun i : J => a i) : EuclideanSpace ℝ J)
      (WithLp.toLp 2 (fun i : J => q i)) < 1 / 4 := by
    intro J
    refine lt_of_le_of_lt ?_ hdist
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_coe_sort J (fun i => dist (a i) (q i) ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  
  have hgood : ∀ J ∈ 𝒥, ∀ μ : Measure (Eucl d), a ∉ A J μ → ∀ σ : ℝ, 0 < σ → σ < 1 / 4 →
      μ {x | ∃ z : J → ℤ, ∑ i : J, (x i - a i - z i) ^ 2 < σ ^ 2} ≤
        ENNReal.ofReal (β * σ ^ (m + 2)) * μ univ := by
    intro J hJ μ haJ σ hσ hσ'
    have hJc : J.card = m + 2 := (Finset.mem_filter.mp hJ).2
    by_contra hlt
    push Not at hlt
    apply haJ
    refine ⟨hcube, hdistJ J, σ, hσ, hσ', ?_⟩
    rw [Fintype.card_coe, hJc]
    exact hlt
  have hnot : ∀ J ∈ 𝒥, a ∉ A J μ₁ ∧ a ∉ A J μ₂ := fun J hJ =>
    ⟨fun h => haA (mem_iUnion₂.mpr ⟨J, hJ, Or.inl h⟩),
      fun h => haA (mem_iUnion₂.mpr ⟨J, hJ, Or.inr h⟩)⟩
  
  have hfinal : ∀ μ : Measure (Eucl d), (∀ J ∈ 𝒥, a ∉ A J μ) →
      ∀ La : Set (Eucl d), La = {y | ∃ J : Finset (Fin d), J.card = m + 2 ∧
        ∀ i ∈ J, ∃ k : ℤ, y i - a i = k} → ∀ σ : ℝ, 0 < σ → σ < 1 / 4 →
      μ {x | infDist x La < σ} ≤
        (Real.toNNReal (N * β) : ℝ≥0∞) * ENNReal.ofReal (σ ^ (m + 2)) * μ univ := by
    intro μ hμa La hLa σ hσ hσ'
    have hsub : {x | infDist x La < σ} ⊆
        ⋃ J ∈ 𝒥, {x : Eucl d | ∃ z : J → ℤ, ∑ i : J, (x i - a i - z i) ^ 2 < σ ^ 2} := by
      intro x hx
      obtain ⟨J, hJ, z, hz⟩ := tube_cover d (m + 2) hkd a La hLa σ x hx
      exact mem_iUnion₂.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩, z, hz⟩
    calc μ {x | infDist x La < σ}
        ≤ μ (⋃ J ∈ 𝒥, {x : Eucl d | ∃ z : J → ℤ, ∑ i : J, (x i - a i - z i) ^ 2 < σ ^ 2}) :=
          measure_mono hsub
      _ ≤ ∑ J ∈ 𝒥, μ {x : Eucl d | ∃ z : J → ℤ, ∑ i : J, (x i - a i - z i) ^ 2 < σ ^ 2} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ J ∈ 𝒥, ENNReal.ofReal (β * σ ^ (m + 2)) * μ univ :=
          Finset.sum_le_sum fun J hJ => hgood J hJ μ (hμa J hJ) σ hσ hσ'
      _ = (Real.toNNReal (N * β) : ℝ≥0∞) * ENNReal.ofReal (σ ^ (m + 2)) * μ univ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          change (N : ℝ≥0∞) * _ = ENNReal.ofReal (N * β) * _ * _
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
          ring
  
  have hsum : ∑ i, (a i - 1 / 2) ^ 2 < 1 / 16 := by
    have h := hdist
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' (by norm_num)] at h
    simp only [Real.dist_eq, sq_abs, hqi] at h
    norm_num at h ⊢
    exact h
  exact ⟨a, hsum, fun La hLa σ hσ hσ' =>
    ⟨hfinal μ₁ (fun J hJ => (hnot J hJ).1) La hLa σ hσ hσ',
      hfinal μ₂ (fun J hJ => (hnot J hJ).2) La hLa σ hσ hσ'⟩⟩



 
private theorem normCont : ∀ N k : ℕ,
      Continuous (fun α : Covector (Eucl N) k => euclideanCovectorNorm α) := by
    intro N k
    unfold euclideanCovectorNorm
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun I _ => ?_)
    by_cases hI : StrictMono I
    · simp only [hI, ↓reduceIte]
      exact (continuous_eval_const _).pow 2
    · simp only [hI, ↓reduceIte]
      exact continuous_const
private theorem formBound : ∀ {N k : ℕ} {U : Set (Eucl N)} (ω : TestFormOn U k),
      ∃ C : ℝ, ∀ x, euclideanCovectorNorm ((ω : EuclideanForm (Eucl N) k) x) ≤ C := by
    intro N k U ω
    have hω' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (Eucl N) k) :=
      ω.property.1.1
    have hω : Continuous (ω : EuclideanForm (Eucl N) k) := hω'.continuous
    have hc : Continuous (fun x => euclideanCovectorNorm ((ω : EuclideanForm (Eucl N) k) x)) :=
      (normCont N k).comp hω
    have h2 : HasCompactSupport (ω : EuclideanForm (Eucl N) k) := ω.property.1.2
    have h0 : ∀ x, (ω : EuclideanForm (Eucl N) k) x = 0 →
        euclideanCovectorNorm ((ω : EuclideanForm (Eucl N) k) x) = 0 := by
      intro x hx
      rw [hx]
      simp [euclideanCovectorNorm]
    have hs : HasCompactSupport
        (fun x => euclideanCovectorNorm ((ω : EuclideanForm (Eucl N) k) x)) := by
      apply h2.mono'
      intro x hx
      apply subset_tsupport
      intro hx0
      exact hx (h0 x hx0)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    refine ⟨C, fun x => ?_⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC x))
private theorem vanishOfMassZero : ∀ {N k : ℕ} {U : Set (Eucl N)} (T : CurrentOn U k)
      {W : Set (Eucl N)}, T.massOn W = 0 → T.VanishesOn W := by
    intro N k U T W h ω hω
    obtain ⟨C, hC⟩ := formBound ω
    have := DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le N k U W T ω 0 C le_rfl
      (by rw [h, ENNReal.ofReal_zero]) hω hC
    rw [zero_mul] at this
    exact abs_nonpos_iff.mp this
private theorem absLeMass : ∀ {N k : ℕ} {U : Set (Eucl N)} (T : CurrentOn U k) {W : Set (Eucl N)}
      {ω : TestFormOn U k}, ω ∈ massAdmissibleOn U k W → ENNReal.ofReal |T ω| ≤ T.massOn W := by
    intro N k U T W ω hω
    have hneg : -ω ∈ massAdmissibleOn U k W := by
      refine ⟨?_, fun x => ?_⟩
      · change tsupport (-(ω : EuclideanForm (Eucl N) k)) ⊆ W
        rw [tsupport_neg]
        exact hω.1
      · change euclideanCovectorNorm (-((ω : EuclideanForm (Eucl N) k) x)) ≤ 1
        rw [euclideanCovectorNorm_neg]
        exact hω.2 x
    have hlin : T (-ω) = -T ω := map_neg T.toAlgebraicCurrent ω
    rcases abs_cases (T ω) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      exact T.le_massOn hω
    · rw [h, ← hlin]
      exact T.le_massOn hneg
private theorem massLinLe : ∀ {N k : ℕ} {U : Set (Eucl N)} (Z Y₁ Y₂ : CurrentOn U k) (a b : ℝ),
      (∀ ω, Z ω = a * Y₁ ω + b * Y₂ ω) → ∀ W : Set (Eucl N),
        Z.massOn W ≤ ENNReal.ofReal |a| * Y₁.massOn W + ENNReal.ofReal |b| * Y₂.massOn W := by
    intro N k U Z Y₁ Y₂ a b h W
    apply sSup_le
    rintro r ⟨ω, hω, rfl⟩
    calc ENNReal.ofReal (Z ω) ≤ ENNReal.ofReal (|a| * |Y₁ ω| + |b| * |Y₂ ω|) := by
          apply ENNReal.ofReal_le_ofReal
          rw [h ω, ← abs_mul, ← abs_mul]
          exact add_le_add (le_abs_self _) (le_abs_self _)
      _ = ENNReal.ofReal |a| * ENNReal.ofReal |Y₁ ω| +
            ENNReal.ofReal |b| * ENNReal.ofReal |Y₂ ω| := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ _ := by
          gcongr
          · exact absLeMass Y₁ hω
          · exact absLeMass Y₂ hω
private theorem massZero : ∀ {N k : ℕ} {U : Set (Eucl N)} (W : Set (Eucl N)),
      (0 : CurrentOn U k).massOn W = 0 := by
    intro N k U W
    refine le_antisymm (sSup_le ?_) bot_le
    rintro r ⟨ω, -, rfl⟩
    simp
  
private theorem supportRestr : ∀ {N k : ℕ} (μ : Measure (Eucl N))
      (X Y : CurrentOn (univ : Set (Eucl N)) k) (A : Set (Eucl N)),
      μ X.supportᶜ = 0 → (∀ W, IsOpen W → Y.massOn W = μ (W ∩ A)) →
        Y.support ⊆ X.support ∩ closure A := by
    intro N k μ X Y A hμ hY x hx
    by_contra hxn
    
    have key : ∃ r > 0, μ (ball x r ∩ A) = 0 := by
      by_cases hxX : x ∈ X.support
      · have hxA : x ∉ closure A := fun h => hxn ⟨hxX, h⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hxA
        refine ⟨r, hr, ?_⟩
        have : ball x r ∩ A = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun hy hyA => hball hy (subset_closure hyA)
        rw [this, measure_empty]
      · have hxZ : x ∈ X.zeroRegion := by
          by_contra h
          exact hxX ⟨mem_univ x, h⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 X.isOpen_zeroRegion x hxZ
        have hsub : ball x r ∩ A ⊆ X.supportᶜ := fun y hy hyS => hyS.2 (hball hy.1)
        exact ⟨r, hr, measure_mono_null hsub hμ⟩
    obtain ⟨r, hr, hr0⟩ := key
    apply hx.2
    refine mem_sUnion.2 ⟨ball x r, ⟨⟨isOpen_ball, ?_, subset_univ _⟩, ?_⟩, mem_ball_self hr⟩
    · rw [closure_ball x hr.ne']
      exact isCompact_closedBall x r
    · apply vanishOfMassZero
      rw [hY _ isOpen_ball, hr0]
private theorem bdrySucc : ∀ {N m : ℕ} (X : CurrentOn (univ : Set (Eucl N)) (m + 1)),
      X.boundary.mass < ∞ → ∀ (j : ℕ) (Y : CurrentOn (univ : Set (Eucl N)) (j + 1)),
        m + 1 = j + 1 → HEq Y X → Y.boundary.mass < ∞ := by
    intro N m X h j Y hj hY
    obtain rfl : m = j := by omega
    obtain rfl := eq_of_heq hY
    exact h
private theorem bdryLin : ∀ {N m : ℕ} (X X₁ X₂ : CurrentOn (univ : Set (Eucl N)) m) (a b : ℝ),
      (∀ ω, X ω = a * X₁ ω + b * X₂ ω) →
      (∀ (j : ℕ) (Y : CurrentOn (univ : Set (Eucl N)) (j + 1)), m = j + 1 →
        HEq Y X₁ → Y.boundary.mass < ∞) →
      (∀ (j : ℕ) (Y : CurrentOn (univ : Set (Eucl N)) (j + 1)), m = j + 1 →
        HEq Y X₂ → Y.boundary.mass < ∞) →
      ∀ (j : ℕ) (Y : CurrentOn (univ : Set (Eucl N)) (j + 1)), m = j + 1 → HEq Y X →
        Y.boundary.mass < ∞ := by
    intro N m X X₁ X₂ a b hX h₁ h₂ j Y hm hY
    subst hm
    obtain rfl := eq_of_heq hY
    have e₁ := h₁ j X₁ rfl HEq.rfl
    have e₂ := h₂ j X₂ rfl HEq.rfl
    have hle := massLinLe Y.boundary X₁.boundary X₂.boundary a b
      (fun ω => by simp only [CurrentOn.boundary_apply]; exact hX _) univ
    refine hle.trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top e₁
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top e₂
private theorem bdryBdry : ∀ {N m : ℕ} (X : CurrentOn (univ : Set (Eucl N)) (m + 1)) (j : ℕ)
      (Y : CurrentOn (univ : Set (Eucl N)) (j + 1)), m = j + 1 →
        HEq Y X.boundary → Y.boundary.mass < ∞ := by
    intro N m X j Y hm hY
    subst hm
    obtain rfl := eq_of_heq hY
    rw [CurrentOn.boundary_boundary]
    change (0 : CurrentOn (univ : Set (Eucl N)) j).massOn univ < ∞
    rw [massZero]
    exact ENNReal.zero_lt_top
private theorem tendstoZeroOfMass : ∀ {N k : ℕ} (Y : ℕ → CurrentOn (univ : Set (Eucl N)) k)
      (b : ℕ → ℝ), (∀ ν, 0 ≤ b ν) → Tendsto b atTop (𝓝 0) →
      (∀ ν, (Y ν).mass ≤ ENNReal.ofReal (b ν)) →
        ∀ ω : TestFormOn (univ : Set (Eucl N)) k, Tendsto (fun ν => Y ν ω) atTop (𝓝 0) := by
    intro N k Y b hb0 hb hY ω
    obtain ⟨C, hC⟩ := formBound ω
    have hbound : ∀ ν, |Y ν ω| ≤ b ν * C := fun ν =>
      DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le N k univ univ (Y ν) ω (b ν) C (hb0 ν) (hY ν)
        (subset_univ _) hC
    have hlim : Tendsto (fun ν => b ν * C) atTop (𝓝 0) := by
      simpa using hb.mul_const C
    exact squeeze_zero_norm (fun ν => by rw [Real.norm_eq_abs]; exact hbound ν) hlim
private theorem tailSmall : ∀ {N k : ℕ} (A : ℕ → CurrentOn (univ : Set (Eucl N)) k)
      (A' : CurrentOn (univ : Set (Eucl N)) k)
      (B : ℕ → CurrentOn (univ : Set (Eucl N)) k), (∑' ν, (B ν).mass) < ∞ →
      (∀ (ν : ℕ) (Dν : CurrentOn (univ : Set (Eucl N)) k),
        (∀ ω, Dν ω = A' ω - A ν ω) → Dν.mass ≤ ∑' μ, (B (μ + ν)).mass) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j → ∀ D : CurrentOn (univ : Set (Eucl N)) k,
        (∀ ω, D ω = A' ω - A j ω) → D.mass < ε := by
    intro N k A A' B hsum htail ε hε
    have hlim := ENNReal.tendsto_sum_nat_add (fun ν => (B ν).mass) hsum.ne
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
    exact ⟨J, fun j hj D hD => (htail j D hD).trans_lt (hJ j hj)⟩
private theorem tsumGeomLe : ∀ (f : ℕ → ℝ≥0∞) (A : ℝ), 0 ≤ A →
      (∀ ν, f ν ≤ ENNReal.ofReal (A * (1 / 2) ^ ν)) → ∑' ν, f ν ≤ ENNReal.ofReal (2 * A) := by
    intro f A hA hf
    calc ∑' ν, f ν ≤ ∑' ν, ENNReal.ofReal (A * (1 / 2 : ℝ) ^ ν) := ENNReal.tsum_le_tsum hf
      _ = ENNReal.ofReal (∑' ν, A * (1 / 2 : ℝ) ^ ν) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun ν => by positivity)
            (summable_geometric_two.mul_left A)).symm
      _ = ENNReal.ofReal (2 * A) := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]
private theorem boundP : ∀ (cK Λ : ℝ≥0) (k : ℕ) (MX Z : ℝ≥0∞) (r L : ℝ),
      MX ≤ ENNReal.ofReal r → (Λ : ℝ) ≤ L → Z ≤ (cK : ℝ≥0∞) * (Λ : ℝ≥0∞) ^ k * MX →
        Z ≤ ENNReal.ofReal (cK * L ^ k * r) := by
    intro cK Λ k MX Z r L hMX hΛ hZ
    have hL : 0 ≤ L := (NNReal.coe_nonneg Λ).trans hΛ
    refine hZ.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hL, ENNReal.ofReal_coe_nnreal]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hΛ
private theorem boundH : ∀ (cK Λ : ℝ≥0) (k : ℕ) (MX Z : ℝ≥0∞) (r L bb : ℝ), 0 ≤ bb → MX ≤ ENNReal.ofReal r →
      (Λ : ℝ) ≤ L → Z ≤ (cK : ℝ≥0∞) * ENNReal.ofReal bb * (1 + (Λ : ℝ≥0∞)) ^ k * MX →
        Z ≤ ENNReal.ofReal (cK * bb * (1 + L) ^ k * r) := by
    intro cK Λ k MX Z r L bb hbb hMX hΛ hZ
    have hL : 0 ≤ L := (NNReal.coe_nonneg Λ).trans hΛ
    refine hZ.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add zero_le_one hL, ENNReal.ofReal_one]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hΛ
  
  
  
private theorem nbNull : ∀ (_hSL : (∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∃ S : ℝ → CurrentOn U m, (∀ t, IsSlice T f t (S t)) ∧ (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧ (IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), IsIntegerMultiplicity (S t)) ∧ ∀ W, IsOpen W → W ⊆ U → ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) → ∀ a b : ℝ, a < b → ∀ R : CurrentOn U (m + 1), IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧ ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W)) (N m : ℕ)
      (T : CurrentOn (univ : Set (Eucl N)) (m + 1)), T.boundary.mass < ∞ →
      ∀ f : Eucl N → ℝ, LipschitzWith 1 f →
      ∀ rB : Set (Eucl N) → CurrentOn (univ : Set (Eucl N)) m,
      (∀ A, MeasurableSet A → IsRestriction T.boundary A (rB A) ∧
        (rB A).mass ≤ T.boundary.mass ∧ ∀ Y', IsRestriction T.boundary A Y' → Y' = rB A) →
      (∀ (k : ℕ) (A : Set (Eucl N)) (B : CurrentOn (univ : Set (Eucl N)) k),
        MeasurableSet A → IsRestriction 0 A B → B = 0) →
      ∀ a b : ℝ, a < b →
        volume {t : ℝ | t ∈ Ioo a b ∧
          ¬ ∀ (j : ℕ) (Y : CurrentOn (univ : Set (Eucl N)) (j + 1)),
            m = j + 1 → HEq Y (rB {x | x ∈ (univ : Set (Eucl N)) ∧ f x < t}) →
              Y.boundary.mass < ∞} = 0 := by
    intro hSL N m T hTb f hf rB hrB hR0 a b hab
    have hfm : Measurable f := hf.continuous.measurable
    have hfd : ∀ᵐ x ∂(volume : Measure (Eucl N)), x ∈ (univ : Set (Eucl N)) →
        ‖fderiv ℝ f x‖₊ ≤ 1 := by
      refine Eventually.of_forall fun x _ => ?_
      have h := norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact_mod_cast h
    cases m with
    | zero =>
      convert measure_empty (μ := (volume : Measure ℝ))
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ j Y hj
      exact absurd hj (by omega)
    | succ m' =>
      have hBB : T.boundary.boundary = 0 := CurrentOn.boundary_boundary T
      obtain ⟨S', hS'slice, -, -, hS'maj⟩ := hSL N m' univ isOpen_univ T.boundary
        (fun W _ => ⟨(T.boundary.massOn_mono (subset_univ W)).trans_lt hTb, by
          rw [hBB, massZero]; exact ENNReal.zero_lt_top⟩) f 1 hf.lipschitzOnWith
      have hAm : MeasurableSet {x | x ∈ (univ : Set (Eucl N)) ∧ a < f x ∧ f x < b} :=
        MeasurableSet.univ.inter
          ((measurableSet_lt measurable_const hfm).inter (measurableSet_lt hfm measurable_const))
      obtain ⟨g, hgm, hgmaj, hgint⟩ :=
        hS'maj univ isOpen_univ subset_rfl 1 hfd a b hab _ (hrB _ hAm).1
      have hgfin : ∫⁻ t in Ioo a b, g t ≠ ∞ := by
        refine ne_top_of_le_ne_top ?_ hgint
        rw [ENNReal.coe_one, one_mul]
        exact ((hrB _ hAm).2.1.trans_lt hTb).ne
      have hae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), g t < ∞ := ae_lt_top hgm hgfin
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae
      refine measure_mono_null ?_ hae
      intro t ht
      simp only [mem_ofPred_eq, not_imp, not_lt, top_le_iff]
      refine ⟨ht.1, ?_⟩
      by_contra hgt
      apply ht.2
      intro j Y hj hY
      obtain rfl : m' = j := by omega
      obtain rfl := eq_of_heq hY
      have hmeas : MeasurableSet {x | x ∈ (univ : Set (Eucl N)) ∧ f x < t} :=
        MeasurableSet.univ.inter (measurableSet_lt hfm measurable_const)
      obtain ⟨A, B, hA, hB, hSAB⟩ := hS'slice t
      have hA' := (hrB _ hmeas).2.2 A hA
      rw [hBB] at hB
      have hB' := hR0 m' _ B hmeas hB
      have hbd : (rB {x | x ∈ (univ : Set (Eucl N)) ∧ f x < t}).boundary = S' t := by
        ext ω
        rw [hSAB ω, hA', hB', CurrentOn.zero_apply, sub_zero]
      rw [hbd]
      exact (hgmaj t ht.1).trans_lt (lt_top_iff_ne_top.2 hgt)
  
private theorem lamLe : ∀ (cA : ℝ≥0) (s L : ℝ), 0 < L → L ≤ s →
      ((cA / (s / 2).toNNReal : ℝ≥0) : ℝ) ≤ 2 * cA / L := by
    intro cA s L hL hLs
    have hs : 0 < s := hL.trans_le hLs
    rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]
    rw [div_div_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) hL hLs
private theorem powDivLe : ∀ (x b : ℝ) (k e : ℕ), 0 ≤ x → 0 < b → b ≤ 1 → k + 1 ≤ e →
      (x / b) ^ k * b ^ e ≤ x ^ k * b := by
    intro x b k e hx hb hb1 hke
    obtain ⟨d, rfl⟩ : ∃ d, e = k + d + 1 := ⟨e - k - 1, by omega⟩
    have hbk : b ^ k ≠ 0 := pow_ne_zero k hb.ne'
    have hbd : b ^ d ≤ 1 := pow_le_one₀ hb.le hb1
    have heq : (x / b) ^ k * b ^ (k + d + 1) = x ^ k * b ^ d * b := by
      rw [div_pow, pow_succ, pow_add]
      field_simp
    rw [heq]
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    calc x ^ k * b ^ d * b ≤ x ^ k * 1 * b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hxk) hb.le
      _ = x ^ k * b := by ring
private theorem oneAddDivLe : ∀ x b : ℝ, 0 < b → b ≤ 1 → 1 + x / b ≤ (1 + x) / b := by
    intro x b hb hb1
    rw [le_div_iff₀ hb, add_mul, one_mul, div_mul_cancel₀ x hb.ne']
    linarith
private theorem constLe : ∀ (cK c₀ bb B x X₀ y Y : ℝ) (k n : ℕ), 0 ≤ cK → cK ≤ c₀ → 0 ≤ bb → bb ≤ B → 0 ≤ x →
      x ≤ X₀ → 1 ≤ X₀ → k ≤ n → 0 ≤ y → y ≤ Y → cK * bb * x ^ k * y ≤ c₀ * B * X₀ ^ n * Y := by
    intro cK c₀ bb B x X₀ y Y k n hcK hc₀ hbb hB hx hX hX1 hkn hy hY
    have h1 : x ^ k ≤ X₀ ^ n := (pow_le_pow_left₀ hx hX k).trans (pow_le_pow_right₀ hX1 hkn)
    have hc₀' : 0 ≤ c₀ := hcK.trans hc₀
    have hB' : 0 ≤ B := hbb.trans hB
    have hX' : 0 ≤ X₀ ^ n := pow_nonneg (zero_le_one.trans hX1) n
    apply mul_le_mul _ hY hy (mul_nonneg (mul_nonneg hc₀' hB') hX')
    apply mul_le_mul _ h1 (pow_nonneg hx k) (mul_nonneg hc₀' hB')
    exact mul_le_mul hc₀ hB hbb hc₀'
  
private theorem incrP : ∀ (cK Λ : ℝ≥0) (k e : ℕ) (MX Z : ℝ≥0∞) (x cb b β r K : ℝ),
      (cK : ℝ) * x ^ k * cb ≤ K → 0 ≤ x → 0 ≤ cb → 0 < b → b ≤ 1 → b ≤ β → 0 ≤ r → k + 1 ≤ e →
      MX ≤ ENNReal.ofReal (cb * b ^ e * r) → (Λ : ℝ) ≤ x / b →
      Z ≤ (cK : ℝ≥0∞) * (Λ : ℝ≥0∞) ^ k * MX → Z ≤ ENNReal.ofReal (K * r * β) := by
    intro cK Λ k e MX Z x cb b β r K hconst hx hcb hb hb1 hbβ hr hke hMX hΛ hZ
    refine (boundP cK Λ k MX Z _ (x / b) hMX hΛ hZ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hK : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg cK.2 (pow_nonneg hx k)) hcb) hconst
    have h1 := powDivLe x b k e hx hb hb1 hke
    calc (cK : ℝ) * (x / b) ^ k * (cb * b ^ e * r) = cK * ((x / b) ^ k * b ^ e) * cb * r := by
          ring
      _ ≤ cK * (x ^ k * b) * cb * r := by
          apply mul_le_mul_of_nonneg_right _ hr
          apply mul_le_mul_of_nonneg_right _ hcb
          exact mul_le_mul_of_nonneg_left h1 cK.2
      _ = (cK * x ^ k * cb) * b * r := by ring
      _ ≤ K * β * r := mul_le_mul_of_nonneg_right (mul_le_mul hconst hbβ hb.le hK) hr
      _ = K * r * β := by ring
  
private theorem incrH : ∀ (cK Λ : ℝ≥0) (k e : ℕ) (MX Z : ℝ≥0∞) (x bb cb b β r K : ℝ),
      (cK : ℝ) * bb * (1 + x) ^ k * cb ≤ K → 0 ≤ x → 0 ≤ bb → 0 ≤ cb → 0 < b → b ≤ 1 →
      b ≤ β → 0 ≤ r → k + 1 ≤ e → MX ≤ ENNReal.ofReal (cb * b ^ e * r) → (Λ : ℝ) ≤ x / b →
      Z ≤ (cK : ℝ≥0∞) * ENNReal.ofReal bb * (1 + (Λ : ℝ≥0∞)) ^ k * MX →
        Z ≤ ENNReal.ofReal (K * r * β) := by
    intro cK Λ k e MX Z x bb cb b β r K hconst hx hbb hcb hb hb1 hbβ hr hke hMX hΛ hZ
    refine (boundH cK Λ k MX Z _ (x / b) bb hbb hMX hΛ hZ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hx1 : 0 ≤ 1 + x := by linarith
    have hK : 0 ≤ K :=
      le_trans (mul_nonneg (mul_nonneg (mul_nonneg cK.2 hbb) (pow_nonneg hx1 k)) hcb) hconst
    have h1 : (1 + x / b) ^ k * b ^ e ≤ (1 + x) ^ k * b := by
      calc (1 + x / b) ^ k * b ^ e ≤ ((1 + x) / b) ^ k * b ^ e := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb.le _)
            exact pow_le_pow_left₀ (by have := div_nonneg hx hb.le; linarith)
              (oneAddDivLe x b hb hb1) k
        _ ≤ (1 + x) ^ k * b := powDivLe (1 + x) b k e hx1 hb hb1 hke
    calc (cK : ℝ) * bb * (1 + x / b) ^ k * (cb * b ^ e * r)
          = cK * bb * ((1 + x / b) ^ k * b ^ e) * cb * r := by ring
      _ ≤ cK * bb * ((1 + x) ^ k * b) * cb * r := by
          apply mul_le_mul_of_nonneg_right _ hr
          apply mul_le_mul_of_nonneg_right _ hcb
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg cK.2 hbb)
      _ = (cK * bb * (1 + x) ^ k * cb) * b * r := by ring
      _ ≤ K * β * r := mul_le_mul_of_nonneg_right (mul_le_mul hconst hbβ hb.le hK) hr
      _ = K * r * β := by ring
private theorem initP : ∀ (cK Λ : ℝ≥0) (k : ℕ) (MX Z : ℝ≥0∞) (x r K : ℝ), (cK : ℝ) * x ^ k ≤ K → 0 ≤ r →
      MX ≤ ENNReal.ofReal r → (Λ : ℝ) ≤ x → Z ≤ (cK : ℝ≥0∞) * (Λ : ℝ≥0∞) ^ k * MX →
        Z ≤ ENNReal.ofReal (K * r) := by
    intro cK Λ k MX Z x r K hconst hr hMX hΛ hZ
    exact (boundP cK Λ k MX Z r x hMX hΛ hZ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst hr))
private theorem initH : ∀ (cK Λ : ℝ≥0) (k : ℕ) (MX Z : ℝ≥0∞) (x bb r K : ℝ),
      (cK : ℝ) * bb * (1 + x) ^ k ≤ K → 0 ≤ bb → 0 ≤ r → MX ≤ ENNReal.ofReal r → (Λ : ℝ) ≤ x →
      Z ≤ (cK : ℝ≥0∞) * ENNReal.ofReal bb * (1 + (Λ : ℝ≥0∞)) ^ k * MX →
        Z ≤ ENNReal.ofReal (K * r) := by
    intro cK Λ k MX Z x bb r K hconst hbb hr hMX hΛ hZ
    exact (boundH cK Λ k MX Z r x bb hbb hMX hΛ hZ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst hr))
  
private theorem dispBound : ∀ (N : ℕ) (ψ : Eucl N → Eucl N) (L : Set (Eucl N)),
      (∀ (z : Fin N → ℤ) (x : Eucl N), x ∉ L → (∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + 1) →
        ∀ i, (z i : ℝ) ≤ ψ x i ∧ ψ x i ≤ z i + 1) →
      ∀ x, x ∉ L → dist (ψ x) x ≤ Real.sqrt (N : ℝ) := by
    intro N ψ L hψ x hx
    have hcube := hψ (fun i => ⌊x i⌋) x hx
      (fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩)
    rw [EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i, dist ((ψ x) i) (x i) ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have h1 := hcube i
          have h2 := Int.floor_le (x i)
          have h3 := Int.lt_floor_add_one (x i)
          rw [Real.dist_eq, sq_abs]
          exact (sq_le_one_iff_abs_le_one _).2
            (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      _ = (N : ℝ) := by simp
  
private theorem constBounds : ∀ (m : ℕ) (c₀ c₁ cA cB bD K : ℝ), 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ cA → 0 ≤ cB → 0 ≤ bD →
      K = (c₀ + c₁) * (1 + bD) * (1 + 32 * cA) ^ (m + 1) * (1 + 4 * cB) →
        c₁ * (32 * cA) ^ (m + 1) ≤ K ∧ c₁ * bD * (1 + 32 * cA) ^ (m + 1) ≤ K ∧
          c₀ * (32 * cA) ^ m ≤ K ∧ c₀ * bD * (1 + 32 * cA) ^ m ≤ K ∧
          c₁ * (8 * cA) ^ (m + 1) * cB ≤ K ∧ c₁ * bD * (1 + 8 * cA) ^ (m + 1) * cB ≤ K ∧
          c₀ * (8 * cA) ^ m * cB ≤ K ∧ c₀ * bD * (1 + 8 * cA) ^ m * cB ≤ K ∧
          c₀ * (4 * cA) ^ m * (4 * cB) ≤ K ∧ c₀ * bD * (1 + 4 * cA) ^ m * (4 * cB) ≤ K := by
    intro m c₀ c₁ cA cB bD K h₀ h₁ hA hB hD hK
    subst hK
    have hc₀ : c₀ ≤ c₀ + c₁ := le_add_of_nonneg_right h₁
    have hc₁ : c₁ ≤ c₀ + c₁ := le_add_of_nonneg_left h₀
    have hB1 : (1 : ℝ) ≤ 1 + bD := by linarith
    have hBb : bD ≤ 1 + bD := by linarith
    have hX1 : (1 : ℝ) ≤ 1 + 32 * cA := by linarith
    have hY1 : (1 : ℝ) ≤ 1 + 4 * cB := by linarith
    have hm : m ≤ m + 1 := Nat.le_succ m
    have key := fun (cK bb x y : ℝ) (k : ℕ) (hcK : 0 ≤ cK) (hcK' : cK ≤ c₀ + c₁) (hbb : 0 ≤ bb)
        (hbb' : bb ≤ 1 + bD) (hx : 0 ≤ x) (hx' : x ≤ 1 + 32 * cA) (hk : k ≤ m + 1) (hy : 0 ≤ y)
        (hy' : y ≤ 1 + 4 * cB) =>
      constLe cK (c₀ + c₁) bb (1 + bD) x (1 + 32 * cA) y (1 + 4 * cB) k (m + 1)
        hcK hcK' hbb hbb' hx hx' hX1 hk hy hy'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mul_one] using key c₁ 1 (32 * cA) 1 (m + 1) h₁ hc₁ zero_le_one hB1
        (by positivity) (by linarith) le_rfl zero_le_one hY1
    · simpa only [mul_one] using key c₁ bD (1 + 32 * cA) 1 (m + 1) h₁ hc₁ hD hBb
        (by positivity) le_rfl le_rfl zero_le_one hY1
    · simpa only [mul_one] using key c₀ 1 (32 * cA) 1 m h₀ hc₀ zero_le_one hB1
        (by positivity) (by linarith) hm zero_le_one hY1
    · simpa only [mul_one] using key c₀ bD (1 + 32 * cA) 1 m h₀ hc₀ hD hBb
        (by positivity) le_rfl hm zero_le_one hY1
    · simpa only [mul_one] using key c₁ 1 (8 * cA) cB (m + 1) h₁ hc₁ zero_le_one hB1
        (by positivity) (by linarith) le_rfl hB (by linarith)
    · exact key c₁ bD (1 + 8 * cA) cB (m + 1) h₁ hc₁ hD hBb (by positivity) (by linarith) le_rfl
        hB (by linarith)
    · simpa only [mul_one] using key c₀ 1 (8 * cA) cB m h₀ hc₀ zero_le_one hB1
        (by positivity) (by linarith) hm hB (by linarith)
    · exact key c₀ bD (1 + 8 * cA) cB m h₀ hc₀ hD hBb (by positivity) (by linarith) hm hB
        (by linarith)
    · simpa only [mul_one] using key c₀ 1 (4 * cA) (4 * cB) m h₀ hc₀ zero_le_one hB1
        (by positivity) (by linarith) hm (by positivity) (by linarith)
    · exact key c₀ bD (1 + 4 * cA) (4 * cB) m h₀ hc₀ hD hBb (by positivity) (by linarith) hm
        (by positivity) (by linarith)
  
  
  
private theorem goodRadii : (∀ (a b : ℝ) (g : ℝ → ℝ≥0∞) (K : ℝ≥0∞) (N : Set ℝ), a < b → Measurable g →
        ∫⁻ t in Ioo a b, g t ≤ K → volume N = 0 →
          ∃ t ∈ Ioo a b, t ∉ N ∧ g t ≤ 2 * K / ENNReal.ofReal (b - a)) →
      ∀ (M : ℝ → ℝ≥0∞) (P : ℝ → Prop) (cB t : ℝ) (k : ℕ),
      (∀ a b : ℝ, 0 < a → a < b → b < 1 / 4 → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
        (∀ s ∈ Ioo a b, M s ≤ g s) ∧
          ∫⁻ s in Ioo a b, g s ≤ ENNReal.ofReal (cB * b ^ (k + 1) * t)) →
      (∀ a b : ℝ, a < b → volume {s : ℝ | s ∈ Ioo a b ∧ ¬ P s} = 0) →
      ∀ ν : ℕ, ∃ σ : ℝ, σ ∈ Ioo ((1 / 2 : ℝ) ^ (ν + 4)) ((1 / 2 : ℝ) ^ (ν + 3)) ∧ P σ ∧
        M σ ≤ ENNReal.ofReal (4 * cB * ((1 / 2 : ℝ) ^ (ν + 3)) ^ k * t) := by
    intro hRad M P cB t k hmaj hnull ν
    have hb0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (ν + 3) := by positivity
    have h4 : (1 / 2 : ℝ) ^ (ν + 4) = (1 / 2 : ℝ) ^ (ν + 3) * (1 / 2) := by
      rw [← pow_succ]
    have hab : (1 / 2 : ℝ) ^ (ν + 4) < (1 / 2 : ℝ) ^ (ν + 3) := by rw [h4]; linarith
    have hb4 : (1 / 2 : ℝ) ^ (ν + 3) < 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (ν + 3) ≤ (1 / 2) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < 1 / 4 := by norm_num
    obtain ⟨g, hgm, hgmaj, hgint⟩ := hmaj _ _ (by positivity) hab hb4
    obtain ⟨σ, hσI, hσN, hgσ⟩ := hRad _ _ g _ _ hab hgm hgint (hnull _ _ hab)
    refine ⟨σ, hσI, ?_, ?_⟩
    · by_contra h
      exact hσN ⟨hσI, h⟩
    · calc M σ ≤ g σ := hgmaj σ hσI
        _ ≤ 2 * ENNReal.ofReal (cB * ((1 / 2 : ℝ) ^ (ν + 3)) ^ (k + 1) * t) /
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (ν + 3) - (1 / 2 : ℝ) ^ (ν + 4)) := hgσ
        _ = ENNReal.ofReal (4 * cB * ((1 / 2 : ℝ) ^ (ν + 3)) ^ k * t) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_div_of_pos (by linarith)]
          congr 1
          rw [h4]
          field_simp
          ring
private theorem massTotal : ∀ (MA' MA0 : ℝ≥0∞) (MB : ℕ → ℝ≥0∞) (K t : ℝ), 0 ≤ K → 0 ≤ t →
      MA' ≤ MA0 + ∑' ν, MB ν → MA0 ≤ ENNReal.ofReal (K * t) →
      (∀ ν, MB ν ≤ ENNReal.ofReal (K * t * (1 / 2) ^ ν)) →
        MA' ≤ ENNReal.ofReal (3 * K) * ENNReal.ofReal t := by
    intro MA' MA0 MB K t hK ht h h0 hB
    have hKt : 0 ≤ K * t := mul_nonneg hK ht
    calc MA' ≤ MA0 + ∑' ν, MB ν := h
      _ ≤ ENNReal.ofReal (K * t) + ENNReal.ofReal (2 * (K * t)) :=
        add_le_add h0 (tsumGeomLe MB _ hKt hB)
      _ = ENNReal.ofReal (3 * K) * ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_add hKt (mul_nonneg zero_le_two hKt),
          ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hK)]
        congr 1
        ring
  
private theorem lamBounds : ∀ (cA : ℝ≥0) (σ : ℕ → ℝ),
      (∀ ν, σ ν ∈ Ioo ((1 / 2 : ℝ) ^ (ν + 4)) ((1 / 2 : ℝ) ^ (ν + 3))) →
      (∀ ν, ((cA / (σ (ν + 1) / 2).toNNReal : ℝ≥0) : ℝ) ≤ 8 * cA / (1 / 2 : ℝ) ^ (ν + 3)) ∧
      (∀ ν, ((cA / (σ ν / 2).toNNReal : ℝ≥0) : ℝ) ≤ 4 * cA / (1 / 2 : ℝ) ^ (ν + 3)) ∧
      ((cA / (σ 0 / 2).toNNReal : ℝ≥0) : ℝ) ≤ 32 * cA := by
    intro cA σ hσ
    refine ⟨fun ν => ?_, fun ν => ?_, ?_⟩
    · have hL : (1 / 2 : ℝ) ^ (ν + 3) / 4 ≤ σ (ν + 1) := by
        have h := (hσ (ν + 1)).1
        have h' : (1 / 2 : ℝ) ^ (ν + 1 + 4) = (1 / 2 : ℝ) ^ (ν + 3) / 4 := by ring
        linarith
      calc ((cA / (σ (ν + 1) / 2).toNNReal : ℝ≥0) : ℝ) ≤ 2 * cA / ((1 / 2 : ℝ) ^ (ν + 3) / 4) :=
            lamLe cA _ _ (by positivity) hL
        _ = 8 * cA / (1 / 2 : ℝ) ^ (ν + 3) := by rw [div_div_eq_mul_div]; ring
    · have hL : (1 / 2 : ℝ) ^ (ν + 3) / 2 ≤ σ ν := by
        have h := (hσ ν).1
        have h' : (1 / 2 : ℝ) ^ (ν + 4) = (1 / 2 : ℝ) ^ (ν + 3) / 2 := by ring
        linarith
      calc ((cA / (σ ν / 2).toNNReal : ℝ≥0) : ℝ) ≤ 2 * cA / ((1 / 2 : ℝ) ^ (ν + 3) / 2) :=
            lamLe cA _ _ (by positivity) hL
        _ = 4 * cA / (1 / 2 : ℝ) ^ (ν + 3) := by rw [div_div_eq_mul_div]; ring
    · have hL : (1 / 16 : ℝ) ≤ σ 0 := by
        have h := (hσ 0).1
        norm_num at h
        linarith
      calc ((cA / (σ 0 / 2).toNNReal : ℝ≥0) : ℝ) ≤ 2 * cA / (1 / 16) :=
            lamLe cA _ _ (by norm_num) hL
        _ = 32 * cA := by ring
  
  

theorem deformation_onto_unit_skeleton : ∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ C : ℝ≥0, ∀ T : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1), T.mass + T.boundary.mass < ∞ → ∃ (Q : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1)) (R : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 2)) (S : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1)), (∀ ω, T ω - Q ω = R.boundary ω + S ω) ∧ Q.support ⊆ ⋃ F : LatticeFaceIndex (m + 1) (m + 1 + ℓ), latticeFace 1 F ∧ (∀ (F : LatticeFaceIndex (m + 1) (m + 1 + ℓ)) (y : Eucl (m + 1 + ℓ)) (r : ℝ), ball y r ∩ (⋃ G : LatticeFaceIndex (m + 1) (m + 1 + ℓ), latticeFace 1 G) ⊆ latticeFace 1 F → ∀ ω : TestFormOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1), tsupport (ω : EuclideanForm (Eucl (m + 1 + ℓ)) (m + 1)) ⊆ ball y r → (∀ x, (ω : EuclideanForm (Eucl (m + 1 + ℓ)) (m + 1)) x (fun j => EuclideanSpace.single (F.2 j) (1 : ℝ)) = 0) → Q ω = 0) ∧ Q.mass ≤ C * T.mass ∧ Q.boundary.mass ≤ C * T.boundary.mass ∧ R.mass ≤ C * T.mass ∧ S.mass ≤ C * T.boundary.mass ∧ Q.support ∪ R.support ⊆ cthickening (Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ)) T.support ∧ Q.boundary.support ∪ S.support ⊆ cthickening (Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ)) T.boundary.support ∧ (IsIntegerMultiplicity T → IsIntegerMultiplicity Q ∧ IsIntegerMultiplicity R) ∧ (IsIntegerMultiplicity T → IsIntegerMultiplicity T.boundary → IsIntegerMultiplicity S) := by
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  have hSkel := isClosed_lattice_skeleton
  have hRad := exists_good_slice_radius_of_lintegral_le
  have hTel := CurrentOn.exists_weak_limit_of_summable_increments
  have hPH := DifferentialGeometry.Analysis.GeometricMeasure.Currents.deformation_pushforward_homotopy
  have hGC := exists_good_dualSkeleton_center
  have hMR := exists_mass_measure_and_restriction
  have hIMC := DifferentialGeometry.Analysis.GeometricMeasure.Currents.isIntegerMultiplicity_of_tendsto_mass
  have hIPL := CurrentOn.IsIntegerMultiplicity.tendsto_contDiff_pushforward_eq_lipschitzPushforward
  intro m ℓ hℓ
  have hLp := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.lipschitz_pushforward_isIntegerMultiplicity
  have hSL : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∃ S : ℝ → CurrentOn U m, (∀ t, IsSlice T f t (S t)) ∧ (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧ (IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), IsIntegerMultiplicity (S t)) ∧ ∀ W, IsOpen W → W ⊆ U → ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) → ∀ a b : ℝ, a < b → ∀ R : CurrentOn U (m + 1), IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧ ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W := by
    intro P m U hU T hT f L hf
    choose S hS using DifferentialGeometry.Analysis.GeometricMeasure.Slicing.exists_slice P m U hU T hT f L hf
    exact ⟨S, hS, fun t => DifferentialGeometry.Analysis.GeometricMeasure.Slicing.support_slice_subset P m U hU T f L hf t (S t) (hS t),
      fun hIM => by
        filter_upwards [DifferentialGeometry.Analysis.GeometricMeasure.Slicing.integer_multiplicity_ae P m U hU T hT f L hf hIM] with t ht
        exact ht (S t) (hS t),
      DifferentialGeometry.Analysis.GeometricMeasure.Slicing.mass_bound P m U hU T hT f L hf S hS⟩
  
  
  
  
  obtain ⟨cA, hcA⟩ := exists_skeleton_deformation_retraction m ℓ hℓ
  obtain ⟨cB, hcB⟩ := hGC m ℓ hℓ
  obtain ⟨c, hc⟩ := hPH (hIPL) (m + 1 + ℓ)
  set bD : ℝ := Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ)
  have hbD : 0 ≤ bD := Real.sqrt_nonneg _
  have hcA0 : (0 : ℝ) ≤ cA := NNReal.coe_nonneg cA
  have hcB0 : (0 : ℝ) ≤ cB := NNReal.coe_nonneg cB
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = ((c m : ℝ) + c (m + 1)) * (1 + bD) *
      (1 + 32 * (cA : ℝ)) ^ (m + 1) * (1 + 4 * (cB : ℝ)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK_def]; positivity
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩ :=
    constBounds m (c m) (c (m + 1)) cA cB bD K (NNReal.coe_nonneg _)
      (NNReal.coe_nonneg _) hcA0 hcB0 hbD hK_def
  refine ⟨Real.toNNReal (3 * K), fun T hT => ?_⟩
  have hC : ((Real.toNNReal (3 * K) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (3 * K) := rfl
  rw [hC]
  
  
  
  have hTm : T.mass < ∞ := (ENNReal.add_lt_top.1 hT).1
  have hTbm : T.boundary.mass < ∞ := (ENNReal.add_lt_top.1 hT).2
  obtain ⟨t, hTt, ht0⟩ : ∃ t : ℝ, T.mass = ENNReal.ofReal t ∧ 0 ≤ t :=
    ⟨T.mass.toReal, (ENNReal.ofReal_toReal hTm.ne).symm, ENNReal.toReal_nonneg⟩
  obtain ⟨t', hTt', ht'0⟩ : ∃ t' : ℝ, T.boundary.mass = ENNReal.ofReal t' ∧ 0 ≤ t' :=
    ⟨T.boundary.mass.toReal, (ENNReal.ofReal_toReal hTbm.ne).symm, ENNReal.toReal_nonneg⟩
  obtain ⟨μT, vT, hμTf, hTrep, hμTs, -, hTres⟩ := hMR (m + 1 + ℓ) (m + 1) T hTm
  obtain ⟨μB, vB, hμBf, hBrep, hμBs, -, hBres⟩ := hMR (m + 1 + ℓ) m T.boundary hTbm
  choose! rT hrT using hTres
  choose! rB hrB using hBres
  have hrTm : ∀ A, MeasurableSet A → (rT A).mass = μT A := fun A hA => by
    change (rT A).massOn univ = μT A
    rw [(hrT A hA).2.2.1 univ isOpen_univ, univ_inter]
  have hrBm : ∀ A, MeasurableSet A → (rB A).mass = μB A := fun A hA => by
    change (rB A).massOn univ = μB A
    rw [(hrB A hA).2.2.1 univ isOpen_univ, univ_inter]
  have hμTu : μT univ = T.mass := by
    have hTeq : T = rT univ := (hrT univ MeasurableSet.univ).2.2.2.1 T
      ⟨MeasurableSet.univ, μT, vT, hTrep, fun ω => by rw [Measure.restrict_univ]; exact (hTrep ω).2⟩
    rw [← hrTm univ MeasurableSet.univ, ← hTeq]
  have hμBu : μB univ = T.boundary.mass := by
    have hBeq : T.boundary = rB univ := (hrB univ MeasurableSet.univ).2.2.2.1 T.boundary
      ⟨MeasurableSet.univ, μB, vB, hBrep, fun ω => by rw [Measure.restrict_univ]; exact (hBrep ω).2⟩
    rw [← hrBm univ MeasurableSet.univ, ← hBeq]
  have hrTle : ∀ A, MeasurableSet A → (rT A).mass ≤ ENNReal.ofReal t := fun A hA => by
    rw [hrTm A hA, ← hTt, ← hμTu]; exact measure_mono (subset_univ A)
  have hrBle : ∀ A, MeasurableSet A → (rB A).mass ≤ ENNReal.ofReal t' := fun A hA => by
    rw [hrBm A hA, ← hTt', ← hμBu]; exact measure_mono (subset_univ A)
  obtain ⟨a, ha, haL⟩ := hcB μT μB hμTf hμBf
  set La : Set (Eucl (m + 1 + ℓ)) := {y | ∃ J : Finset (Fin (m + 1 + ℓ)), J.card = m + 2 ∧
    ∀ i ∈ J, ∃ k : ℤ, y i - a i = k}
  obtain ⟨ψ, hψL, hψcube, hψlip⟩ := hcA a ha La rfl
  obtain ⟨Pf, Hf, hPH1, hPH2⟩ := hc ψ
  
  have hμTlt : ∀ s : ℝ, 0 < s → s < 1 / 4 →
      μT {x | infDist x La < s} ≤ ENNReal.ofReal (cB * s ^ (m + 2) * t) := by
    intro s hs hs4
    refine ((haL La rfl s hs hs4).1).trans (le_of_eq ?_)
    rw [hμTu, hTt, ENNReal.ofReal_mul (mul_nonneg hcB0 (pow_nonneg hs.le _)),
      ENNReal.ofReal_mul hcB0, ENNReal.ofReal_coe_nnreal]
  have hμBlt : ∀ s : ℝ, 0 < s → s < 1 / 4 →
      μB {x | infDist x La < s} ≤ ENNReal.ofReal (cB * s ^ (m + 2) * t') := by
    intro s hs hs4
    refine ((haL La rfl s hs hs4).2).trans (le_of_eq ?_)
    rw [hμBu, hTt', ENNReal.ofReal_mul (mul_nonneg hcB0 (pow_nonneg hs.le _)),
      ENNReal.ofReal_mul hcB0, ENNReal.ofReal_coe_nnreal]
  
  
  
  have hEc : ∀ s : ℝ, IsClosed {x : Eucl (m + 1 + ℓ) | s ≤ infDist x La} := fun s =>
    isClosed_le continuous_const (continuous_infDist_pt La)
  have hEm : ∀ s : ℝ, MeasurableSet {x : Eucl (m + 1 + ℓ) | s ≤ infDist x La} := fun s =>
    (hEc s).measurableSet
  have hEmono : ∀ s s' : ℝ, s' ≤ s →
      {x : Eucl (m + 1 + ℓ) | s ≤ infDist x La} ⊆ {x | s' ≤ infDist x La} :=
    fun s s' h x hx => le_trans h hx
  have hELa : ∀ s : ℝ, 0 < s → ∀ x ∈ {x : Eucl (m + 1 + ℓ) | s ≤ infDist x La}, x ∉ La := by
    intro s hs x hx hxL
    have h0 := infDist_zero_of_mem hxL
    have h1 : s ≤ infDist x La := hx
    linarith
  have hdisp : ∀ x : Eucl (m + 1 + ℓ), x ∉ La → dist (ψ x) x ≤ bD :=
    dispBound _ ψ La hψcube
  have hlipE : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      LipschitzOnWith (cA / (s / 2).toNNReal) ψ (thickening (s / 2) {x | s ≤ infDist x La}) := by
    intro s hs hs2
    refine (hψlip (s / 2) (by positivity) (by linarith)).mono ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    have hy' : s ≤ infDist y La := hy
    have h1 : infDist y La ≤ infDist x La + dist y x := infDist_le_infDist_add_dist
    rw [dist_comm] at hxy
    change s / 2 ≤ infDist x La
    linarith
  have hI := fun (k : ℕ) (s : ℝ) (X : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) k)
      (hs : 0 < s) (hs2 : s ≤ 1 / 2) (hXm : X.mass < ∞)
      (hXb : ∀ (j : ℕ) (Y : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (j + 1)),
        k = j + 1 → HEq Y X → Y.boundary.mass < ∞)
      (hXs : X.support ⊆ {x | s ≤ infDist x La}) =>
    hPH1 k {x | s ≤ infDist x La} (cA / (s / 2).toNNReal) (s / 2) bD X (hEc s) (half_pos hs)
      (hlipE s hs hs2) (fun x hx => hdisp x (hELa s hs x hx)) hXm hXb hXs
  have hII := fun (s : ℝ) (X : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1))
      (hs : 0 < s) (hs2 : s ≤ 1 / 2) (hXm : X.mass < ∞) (hXb : X.boundary.mass < ∞)
      (hXs : X.support ⊆ {x | s ≤ infDist x La}) =>
    hPH2 m {x | s ≤ infDist x La} (cA / (s / 2).toNNReal) (s / 2) bD X (hEc s) (half_pos hs)
      (hlipE s hs hs2) (fun x hx => hdisp x (hELa s hs x hx)) hXm hXb hXs
  
  
  
  have hd_lip : LipschitzWith 1 (fun x : Eucl (m + 1 + ℓ) => infDist x La) :=
    lipschitz_infDist_pt La
  have hfd : ∀ᵐ x ∂(volume : Measure (Eucl (m + 1 + ℓ))), x ∈ (univ : Set (Eucl (m + 1 + ℓ))) →
      ‖fderiv ℝ (fun x : Eucl (m + 1 + ℓ) => infDist x La) x‖₊ ≤ 1 := by
    refine Eventually.of_forall fun x _ => ?_
    have h := norm_fderiv_le_of_lipschitz ℝ hd_lip (x₀ := x)
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact_mod_cast h
  obtain ⟨Sl, hSlice, hSlsupp, -, hSlmaj⟩ := hSL (m + 1 + ℓ) m univ isOpen_univ T
    (fun W _ => ⟨(T.massOn_mono (subset_univ W)).trans_lt hTm,
      (T.boundary.massOn_mono (subset_univ W)).trans_lt hTbm⟩)
    (fun x => infDist x La) 1 hd_lip.lipschitzOnWith
  have hltm : ∀ s : ℝ, MeasurableSet {x : Eucl (m + 1 + ℓ) |
      x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧ infDist x La < s} := fun s =>
    MeasurableSet.univ.inter (measurableSet_lt (continuous_infDist_pt La).measurable
      measurable_const)
  have hSlid : ∀ (s : ℝ) ω, Sl s ω =
      (rT {x | x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧ infDist x La < s}).boundary ω -
        rB {x | x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧ infDist x La < s} ω := by
    intro s ω
    obtain ⟨A, B, hA, hB, hSAB⟩ := hSlice s
    rw [hSAB ω, (hrT _ (hltm s)).2.2.2.1 A hA, (hrB _ (hltm s)).2.2.2.1 B hB]
  
  have hR0 : ∀ (k : ℕ) (A : Set (Eucl (m + 1 + ℓ)))
      (B : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) k),
      MeasurableSet A → IsRestriction 0 A B → B = 0 := by
    intro k A B hA hB
    obtain ⟨μ0, v0, -, -, -, -, hres0⟩ := hMR (m + 1 + ℓ) k 0 (by
      change (0 : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) k).massOn univ < ∞
      rw [massZero]; exact ENNReal.zero_lt_top)
    obtain ⟨Y0, -, -, -, huniq, -⟩ := hres0 A hA
    have h0 : IsRestriction (0 : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) k) A 0 :=
      ⟨hA, 0, 0, fun ω => ⟨by simp, by simp⟩, fun ω => by simp⟩
    rw [huniq B hB, ← huniq 0 h0]
  
  
  have hrad := goodRadii hRad (fun s => (Sl s).mass)
    (fun s => ∀ (j : ℕ) (Y : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (j + 1)),
      m = j + 1 → HEq Y (rB {x | x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧ infDist x La < s}) →
        Y.boundary.mass < ∞) cB t (m + 1)
    (fun a b ha hab hb => by
      have hAm : MeasurableSet {x : Eucl (m + 1 + ℓ) | x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧
          a < infDist x La ∧ infDist x La < b} :=
        MeasurableSet.univ.inter
          ((measurableSet_lt measurable_const (continuous_infDist_pt La).measurable).inter
            (measurableSet_lt (continuous_infDist_pt La).measurable measurable_const))
      obtain ⟨g, hgm, hgmaj, hgint⟩ :=
        hSlmaj univ isOpen_univ subset_rfl 1 hfd a b hab _ (hrT _ hAm).1
      refine ⟨g, hgm, hgmaj, hgint.trans ?_⟩
      rw [ENNReal.coe_one, one_mul, (hrT _ hAm).2.2.1 univ isOpen_univ, univ_inter]
      exact (measure_mono fun x hx => hx.2.2).trans (hμTlt _ (ha.trans hab) hb))
    (fun a b hab => nbNull hSL (m + 1 + ℓ) m T hTbm (fun x => infDist x La)
      hd_lip rB (fun A hA => ⟨(hrB A hA).1, (hrBm A hA).le.trans (by
        rw [← hμBu]; exact measure_mono (subset_univ A)), (hrB A hA).2.2.2.1⟩) hR0 a b hab)
  choose σ hσI hσNB hσSl using hrad
  
  
  
  have hbpos : ∀ ν : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ (ν + 3) := fun ν => by positivity
  have hb1 : ∀ ν : ℕ, (1 / 2 : ℝ) ^ (ν + 3) ≤ 1 := fun ν =>
    pow_le_one₀ (by norm_num) (by norm_num)
  have hbν : ∀ ν : ℕ, (1 / 2 : ℝ) ^ (ν + 3) ≤ (1 / 2 : ℝ) ^ ν := fun ν =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hb4 : ∀ ν : ℕ, (1 / 2 : ℝ) ^ (ν + 3) < 1 / 4 := fun ν =>
    calc (1 / 2 : ℝ) ^ (ν + 3) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 / 4 := by norm_num
  have hσpos : ∀ ν, 0 < σ ν := fun ν => lt_trans (by positivity) (hσI ν).1
  have hσ8 : ∀ ν, σ ν ≤ 1 / 2 := fun ν => by
    have h1 := (hσI ν).2
    have h2 : (1 / 2 : ℝ) ^ (ν + 3) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hσdec : ∀ ν, σ (ν + 1) ≤ σ ν := fun ν => by
    have h1 := (hσI (ν + 1)).2
    have h2 := (hσI ν).1
    have h3 : (1 / 2 : ℝ) ^ (ν + 1 + 3) = (1 / 2 : ℝ) ^ (ν + 4) := by ring_nf
    linarith
  obtain ⟨hΛ1, hΛ0, hΛi⟩ := lamBounds cA σ hσI
  
  
  
  
  obtain ⟨X, hX⟩ : ∃ X : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1),
      ∀ ν, X ν = rT {x | σ ν ≤ infDist x La} := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1),
      ∀ ν, Y ν = rT ({x | σ (ν + 1) ≤ infDist x La} \ {x | σ ν ≤ infDist x La}) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) m,
      ∀ ν, Z' ν = rB {x | σ ν ≤ infDist x La} := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) m,
      ∀ ν, Z ν = rB ({x | σ (ν + 1) ≤ infDist x La} \ {x | σ ν ≤ infDist x La}) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Tl, hTl⟩ : ∃ Tl : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1),
      ∀ ν, Tl ν = rT {x | x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧ infDist x La < σ ν} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Bl, hBl⟩ : ∃ Bl : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) m,
      ∀ ν, Bl ν = rB {x | x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧ infDist x La < σ ν} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Sν, hSν⟩ : ∃ Sν : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) m,
      ∀ ν, Sν ν = Sl (σ ν) := ⟨_, fun _ => rfl⟩
  have hDm : ∀ ν, MeasurableSet ({x : Eucl (m + 1 + ℓ) | σ (ν + 1) ≤ infDist x La} \
      {x | σ ν ≤ infDist x La}) := fun ν => (hEm _).diff (hEm _)
  have hcompl : ∀ s : ℝ, {x : Eucl (m + 1 + ℓ) | s ≤ infDist x La}ᶜ =
      {x | x ∈ (univ : Set (Eucl (m + 1 + ℓ))) ∧ infDist x La < s} := by
    intro s
    ext x
    simp [not_le]
  
  have hTX : ∀ ν ω, T ω = X ν ω + Tl ν ω := by
    intro ν ω
    rw [hX, hTl, (hrT _ (hEm _)).2.1, (hrT _ (hltm _)).2.1, ← hcompl,
      integral_add_compl (hEm _) (hTrep ω).1, (hTrep ω).2]
  have hBZ' : ∀ ν ω, T.boundary ω = Z' ν ω + Bl ν ω := by
    intro ν ω
    rw [hZ', hBl, (hrB _ (hEm _)).2.1, (hrB _ (hltm _)).2.1, ← hcompl,
      integral_add_compl (hEm _) (hBrep ω).1, (hBrep ω).2]
  have hXY : ∀ ν ω, X (ν + 1) ω = X ν ω + Y ν ω := by
    intro ν ω
    rw [hX, hX, hY, (hrT _ (hEm _)).2.1, (hrT _ (hEm _)).2.1, (hrT _ (hDm ν)).2.1,
      ← setIntegral_union disjoint_sdiff_right (hDm ν) (hTrep ω).1.integrableOn
        (hTrep ω).1.integrableOn, union_sdiff_cancel (hEmono _ _ (hσdec ν))]
  have hZ'Z : ∀ ν ω, Z' (ν + 1) ω = Z' ν ω + Z ν ω := by
    intro ν ω
    rw [hZ', hZ', hZ, (hrB _ (hEm _)).2.1, (hrB _ (hEm _)).2.1, (hrB _ (hDm ν)).2.1,
      ← setIntegral_union disjoint_sdiff_right (hDm ν) (hBrep ω).1.integrableOn
        (hBrep ω).1.integrableOn, union_sdiff_cancel (hEmono _ _ (hσdec ν))]
  
  have hXbdry : ∀ ν ω, (X ν).boundary ω = 1 * Z' ν ω + (-1) * Sν ν ω := by
    intro ν ω
    have h1 := hTX ν (extDerivTestOn univ m ω)
    have h2 := hSlid (σ ν) ω
    have h3 := hBZ' ν ω
    rw [← hTl ν, ← hBl ν, ← hSν ν] at h2
    simp only [CurrentOn.boundary_apply] at h2 h3 ⊢
    linarith
  have hYbdry : ∀ ν ω, (Y ν).boundary ω = 1 * (X (ν + 1)).boundary ω + (-1) * (X ν).boundary ω := by
    intro ν ω
    have h1 := hXY ν (extDerivTestOn univ m ω)
    simp only [CurrentOn.boundary_apply]
    linarith
  have hZ'eq : ∀ ν ω, Z' ν ω = 1 * T.boundary ω + (-1) * Bl ν ω := by
    intro ν ω
    have := hBZ' ν ω
    linarith
  have hZeq : ∀ ν ω, Z ν ω = 1 * Z' (ν + 1) ω + (-1) * Z' ν ω := by
    intro ν ω
    have := hZ'Z ν ω
    linarith
  have hSνeq : ∀ ν ω, Sν ν ω = 1 * (Tl ν).boundary ω + (-1) * Bl ν ω := by
    intro ν ω
    have h2 := hSlid (σ ν) ω
    rw [← hTl ν, ← hBl ν, ← hSν ν] at h2
    linarith
  
  have hXm : ∀ ν, (X ν).mass ≤ ENNReal.ofReal t := fun ν => by
    rw [hX]; exact hrTle _ (hEm _)
  have hZ'm : ∀ ν, (Z' ν).mass ≤ ENNReal.ofReal t' := fun ν => by
    rw [hZ']; exact hrBle _ (hEm _)
  have hYm : ∀ ν, (Y ν).mass ≤ ENNReal.ofReal (cB * ((1 / 2 : ℝ) ^ (ν + 3)) ^ (m + 2) * t) := by
    intro ν
    rw [hY, hrTm _ (hDm ν)]
    refine (measure_mono ?_).trans (hμTlt _ (hbpos ν) (hb4 ν))
    intro x hx
    have h1 : ¬ σ ν ≤ infDist x La := hx.2
    change infDist x La < (1 / 2 : ℝ) ^ (ν + 3)
    linarith [(hσI ν).2, not_le.1 h1]
  have hZm : ∀ ν, (Z ν).mass ≤ ENNReal.ofReal (cB * ((1 / 2 : ℝ) ^ (ν + 3)) ^ (m + 2) * t') := by
    intro ν
    rw [hZ, hrBm _ (hDm ν)]
    refine (measure_mono ?_).trans (hμBlt _ (hbpos ν) (hb4 ν))
    intro x hx
    have h1 : ¬ σ ν ≤ infDist x La := hx.2
    change infDist x La < (1 / 2 : ℝ) ^ (ν + 3)
    linarith [(hσI ν).2, not_le.1 h1]
  have hTlm : ∀ ν, (Tl ν).mass ≤ ENNReal.ofReal (cB * ((1 / 2 : ℝ) ^ (ν + 3)) ^ (m + 2) * t) := by
    intro ν
    rw [hTl, hrTm _ (hltm _)]
    refine (measure_mono ?_).trans (hμTlt _ (hbpos ν) (hb4 ν))
    intro x hx
    change infDist x La < (1 / 2 : ℝ) ^ (ν + 3)
    exact hx.2.trans (hσI ν).2
  have hSνm : ∀ ν, (Sν ν).mass ≤
      ENNReal.ofReal (4 * cB * ((1 / 2 : ℝ) ^ (ν + 3)) ^ (m + 1) * t) := fun ν => by
    rw [hSν]; exact hσSl ν
  have hXmf : ∀ ν, (X ν).mass < ∞ := fun ν => (hXm ν).trans_lt ENNReal.ofReal_lt_top
  have hYmf : ∀ ν, (Y ν).mass < ∞ := fun ν => (hYm ν).trans_lt ENNReal.ofReal_lt_top
  have hZ'mf : ∀ ν, (Z' ν).mass < ∞ := fun ν => (hZ'm ν).trans_lt ENNReal.ofReal_lt_top
  have hZmf : ∀ ν, (Z ν).mass < ∞ := fun ν => (hZm ν).trans_lt ENNReal.ofReal_lt_top
  have hSνmf : ∀ ν, (Sν ν).mass < ∞ := fun ν => (hSνm ν).trans_lt ENNReal.ofReal_lt_top
  have hXbm : ∀ ν, (X ν).boundary.mass < ∞ := by
    intro ν
    refine (massLinLe _ _ _ 1 (-1) (hXbdry ν) univ).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hZ'mf ν),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hSνmf ν)⟩)
  have hYbm : ∀ ν, (Y ν).boundary.mass < ∞ := by
    intro ν
    refine (massLinLe _ _ _ 1 (-1) (hYbdry ν) univ).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hXbm (ν + 1)),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hXbm ν)⟩)
  
  have hNB_Bl : ∀ ν, ∀ (j : ℕ) (Y' : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (j + 1)),
      m = j + 1 → HEq Y' (Bl ν) → Y'.boundary.mass < ∞ := fun ν => by
    rw [hBl]; exact hσNB ν
  have hNB_Z' : ∀ ν, ∀ (j : ℕ) (Y' : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (j + 1)),
      m = j + 1 → HEq Y' (Z' ν) → Y'.boundary.mass < ∞ := fun ν =>
    bdryLin _ _ _ 1 (-1) (hZ'eq ν) (bdryBdry T) (hNB_Bl ν)
  have hNB_Z : ∀ ν, ∀ (j : ℕ) (Y' : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (j + 1)),
      m = j + 1 → HEq Y' (Z ν) → Y'.boundary.mass < ∞ := fun ν =>
    bdryLin _ _ _ 1 (-1) (hZeq ν) (hNB_Z' (ν + 1)) (hNB_Z' ν)
  have hNB_S : ∀ ν, ∀ (j : ℕ) (Y' : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (j + 1)),
      m = j + 1 → HEq Y' (Sν ν) → Y'.boundary.mass < ∞ := fun ν =>
    bdryLin _ _ _ 1 (-1) (hSνeq ν) (bdryBdry (Tl ν)) (hNB_Bl ν)
  
  have hXs : ∀ ν, (X ν).support ⊆ T.support ∩ {x | σ ν ≤ infDist x La} := by
    intro ν
    rw [hX]
    exact (supportRestr μT T _ _ hμTs (hrT _ (hEm _)).2.2.1).trans
      (inter_subset_inter_right _ (hEc _).closure_subset)
  have hZ's : ∀ ν, (Z' ν).support ⊆ T.boundary.support ∩ {x | σ ν ≤ infDist x La} := by
    intro ν
    rw [hZ']
    exact (supportRestr μB T.boundary _ _ hμBs (hrB _ (hEm _)).2.2.1).trans
      (inter_subset_inter_right _ (hEc _).closure_subset)
  have hYs : ∀ ν, (Y ν).support ⊆ {x | σ (ν + 1) ≤ infDist x La} := by
    intro ν
    rw [hY]
    exact (supportRestr μT T _ _ hμTs (hrT _ (hDm ν)).2.2.1).trans
      (inter_subset_right.trans ((closure_mono sdiff_subset).trans (hEc _).closure_subset))
  have hZs : ∀ ν, (Z ν).support ⊆ {x | σ (ν + 1) ≤ infDist x La} := by
    intro ν
    rw [hZ]
    exact (supportRestr μB T.boundary _ _ hμBs (hrB _ (hDm ν)).2.2.1).trans
      (inter_subset_right.trans ((closure_mono sdiff_subset).trans (hEc _).closure_subset))
  have hSνs : ∀ ν, (Sν ν).support ⊆ {x | σ ν ≤ infDist x La} := by
    intro ν x hx
    rw [hSν] at hx
    exact le_of_eq (hSlsupp (σ ν) hx).2.symm
  have hXsE : ∀ ν, (X ν).support ⊆ {x | σ ν ≤ infDist x La} := fun ν =>
    (hXs ν).trans inter_subset_right
  have hZ'sE : ∀ ν, (Z' ν).support ⊆ {x | σ ν ≤ infDist x La} := fun ν =>
    (hZ's ν).trans inter_subset_right
  
  
  
  have hPX := fun ν => hI (m + 1) (σ ν) (X ν) (hσpos ν) (hσ8 ν) (hXmf ν)
    (bdrySucc _ (hXbm ν)) (hXsE ν)
  have hPXn := fun ν => hI (m + 1) (σ (ν + 1)) (X ν) (hσpos _) (hσ8 _) (hXmf ν)
    (bdrySucc _ (hXbm ν)) ((hXsE ν).trans (hEmono _ _ (hσdec ν)))
  have hPY := fun ν => hI (m + 1) (σ (ν + 1)) (Y ν) (hσpos _) (hσ8 _) (hYmf ν)
    (bdrySucc _ (hYbm ν)) (hYs ν)
  have hPZ' := fun ν => hI m (σ ν) (Z' ν) (hσpos ν) (hσ8 ν) (hZ'mf ν) (hNB_Z' ν) (hZ'sE ν)
  have hPZ'n := fun ν => hI m (σ (ν + 1)) (Z' ν) (hσpos _) (hσ8 _) (hZ'mf ν) (hNB_Z' ν)
    ((hZ'sE ν).trans (hEmono _ _ (hσdec ν)))
  have hPZ := fun ν => hI m (σ (ν + 1)) (Z ν) (hσpos _) (hσ8 _) (hZmf ν) (hNB_Z ν) (hZs ν)
  have hPS := fun ν => hI m (σ ν) (Sν ν) (hσpos ν) (hσ8 ν) (hSνmf ν) (hNB_S ν) (hSνs ν)
  have hHX := fun ν => hII (σ ν) (X ν) (hσpos ν) (hσ8 ν) (hXmf ν) (hXbm ν) (hXsE ν)
  
  have hlinX : ∀ ν, (∀ ω, Pf (m + 1) (X (ν + 1)) ω =
      1 * Pf (m + 1) (X ν) ω + 1 * Pf (m + 1) (Y ν) ω) ∧
      ∀ ω, Hf (m + 1) (X (ν + 1)) ω = 1 * Hf (m + 1) (X ν) ω + 1 * Hf (m + 1) (Y ν) ω :=
    fun ν => (hPXn ν).2.2.2.2.2.2 (Y ν) (X (ν + 1)) 1 1 (hYmf ν)
      (bdrySucc _ (hYbm ν)) (hYs ν) (fun ω => by rw [hXY ν ω]; ring)
  have hlinZ : ∀ ν, (∀ ω, Pf m (Z' (ν + 1)) ω = 1 * Pf m (Z' ν) ω + 1 * Pf m (Z ν) ω) ∧
      ∀ ω, Hf m (Z' (ν + 1)) ω = 1 * Hf m (Z' ν) ω + 1 * Hf m (Z ν) ω :=
    fun ν => (hPZ'n ν).2.2.2.2.2.2 (Z ν) (Z' (ν + 1)) 1 1 (hZmf ν) (hNB_Z ν) (hZs ν)
      (fun ω => by rw [hZ'Z ν ω]; ring)
  have hlinS : ∀ ν, (∀ ω, Pf m (X ν).boundary ω = 1 * Pf m (Z' ν) ω + (-1) * Pf m (Sν ν) ω) ∧
      ∀ ω, Hf m (X ν).boundary ω = 1 * Hf m (Z' ν) ω + (-1) * Hf m (Sν ν) ω :=
    fun ν => (hPZ' ν).2.2.2.2.2.2 (Sν ν) (X ν).boundary 1 (-1) (hSνmf ν) (hNB_S ν) (hSνs ν)
      (hXbdry ν)
  
  have hAQ0 : (Pf (m + 1) (X 0)).mass ≤ ENNReal.ofReal (K * t) :=
    initP (c (m + 1)) _ (m + 1) _ _ (32 * cA) t K hc1 ht0 (hXm 0) hΛi (hPX 0).1
  have hAR0 : (Hf (m + 1) (X 0)).mass ≤ ENNReal.ofReal (K * t) :=
    initH (c (m + 1)) _ (m + 1) _ _ (32 * cA) bD t K hc2 hbD ht0 (hXm 0) hΛi
      (hPX 0).2.1
  have hAS0 : (Hf m (Z' 0)).mass ≤ ENNReal.ofReal (K * t') :=
    initH (c m) _ m _ _ (32 * cA) bD t' K hc4 hbD ht'0 (hZ'm 0) hΛi (hPZ' 0).2.1
  have hAQ'0 : (Pf m (Z' 0)).mass ≤ ENNReal.ofReal (K * t') :=
    initP (c m) _ m _ _ (32 * cA) t' K hc3 ht'0 (hZ'm 0) hΛi (hPZ' 0).1
  have hBQ : ∀ ν, (Pf (m + 1) (Y ν)).mass ≤ ENNReal.ofReal (K * t * (1 / 2) ^ ν) := fun ν =>
    incrP (c (m + 1)) _ (m + 1) (m + 2) _ _ (8 * cA) cB ((1 / 2 : ℝ) ^ (ν + 3))
      ((1 / 2 : ℝ) ^ ν) t K hc5 (by positivity) hcB0 (hbpos ν) (hb1 ν) (hbν ν) ht0 (by omega)
      (hYm ν) (hΛ1 ν) (hPY ν).1
  have hBR : ∀ ν, (Hf (m + 1) (Y ν)).mass ≤ ENNReal.ofReal (K * t * (1 / 2) ^ ν) := fun ν =>
    incrH (c (m + 1)) _ (m + 1) (m + 2) _ _ (8 * cA) bD cB
      ((1 / 2 : ℝ) ^ (ν + 3)) ((1 / 2 : ℝ) ^ ν) t K hc6 (by positivity) hbD hcB0 (hbpos ν)
      (hb1 ν) (hbν ν) ht0 (by omega) (hYm ν) (hΛ1 ν) (hPY ν).2.1
  have hBS : ∀ ν, (Hf m (Z ν)).mass ≤ ENNReal.ofReal (K * t' * (1 / 2) ^ ν) := fun ν =>
    incrH (c m) _ m (m + 2) _ _ (8 * cA) bD cB ((1 / 2 : ℝ) ^ (ν + 3))
      ((1 / 2 : ℝ) ^ ν) t' K hc8 (by positivity) hbD hcB0 (hbpos ν) (hb1 ν) (hbν ν) ht'0
      (by omega) (hZm ν) (hΛ1 ν) (hPZ ν).2.1
  have hBQ' : ∀ ν, (Pf m (Z ν)).mass ≤ ENNReal.ofReal (K * t' * (1 / 2) ^ ν) := fun ν =>
    incrP (c m) _ m (m + 2) _ _ (8 * cA) cB ((1 / 2 : ℝ) ^ (ν + 3))
      ((1 / 2 : ℝ) ^ ν) t' K hc7 (by positivity) hcB0 (hbpos ν) (hb1 ν) (hbν ν) ht'0 (by omega)
      (hZm ν) (hΛ1 ν) (hPZ ν).1
  have hPSm : ∀ ν, (Pf m (Sν ν)).mass ≤ ENNReal.ofReal (K * t * (1 / 2) ^ ν) := fun ν =>
    incrP (c m) _ m (m + 1) _ _ (4 * cA) (4 * cB) ((1 / 2 : ℝ) ^ (ν + 3))
      ((1 / 2 : ℝ) ^ ν) t K hc9 (by positivity) (by positivity) (hbpos ν) (hb1 ν) (hbν ν) ht0
      (by omega) (hSνm ν) (hΛ0 ν) (hPS ν).1
  have hHSm : ∀ ν, (Hf m (Sν ν)).mass ≤ ENNReal.ofReal (K * t * (1 / 2) ^ ν) := fun ν =>
    incrH (c m) _ m (m + 1) _ _ (4 * cA) bD (4 * cB) ((1 / 2 : ℝ) ^ (ν + 3))
      ((1 / 2 : ℝ) ^ ν) t K hc10 (by positivity) hbD (by positivity) (hbpos ν) (hb1 ν) (hbν ν)
      ht0 (by omega) (hSνm ν) (hΛ0 ν) (hPS ν).2.1
  have hKt : 0 ≤ K * t := mul_nonneg hK0 ht0
  have hKt' : 0 ≤ K * t' := mul_nonneg hK0 ht'0
  have hsumQ : (∑' ν, (Pf (m + 1) (Y ν)).mass) < ∞ :=
    (tsumGeomLe (fun ν => (Pf (m + 1) (Y ν)).mass) _ hKt hBQ).trans_lt
      ENNReal.ofReal_lt_top
  have hsumR : (∑' ν, (Hf (m + 1) (Y ν)).mass) < ∞ :=
    (tsumGeomLe (fun ν => (Hf (m + 1) (Y ν)).mass) _ hKt hBR).trans_lt
      ENNReal.ofReal_lt_top
  have hsumS : (∑' ν, (Hf m (Z ν)).mass) < ∞ :=
    (tsumGeomLe (fun ν => (Hf m (Z ν)).mass) _ hKt' hBS).trans_lt
      ENNReal.ofReal_lt_top
  have hsumQ' : (∑' ν, (Pf m (Z ν)).mass) < ∞ :=
    (tsumGeomLe (fun ν => (Pf m (Z ν)).mass) _ hKt' hBQ').trans_lt
      ENNReal.ofReal_lt_top
  
  
  
  
  obtain ⟨Q, hQw, hQm, hQtail, hQsupp⟩ := hTel (m + 1 + ℓ) (m + 1) (fun ν => Pf (m + 1) (X ν))
    (fun ν => Pf (m + 1) (Y ν)) (fun ν ω => by simpa using (hlinX ν).1 ω) hsumQ
  obtain ⟨R, hRw, hRm, hRtail, hRsupp⟩ := hTel (m + 1 + ℓ) (m + 1 + 1)
    (fun ν => Hf (m + 1) (X ν)) (fun ν => Hf (m + 1) (Y ν))
    (fun ν ω => by simpa using (hlinX ν).2 ω) hsumR
  obtain ⟨S₁, hSw, hSm, hStail, hSsupp⟩ := hTel (m + 1 + ℓ) (m + 1) (fun ν => Hf m (Z' ν))
    (fun ν => Hf m (Z ν)) (fun ν ω => by simpa using (hlinZ ν).2 ω) hsumS
  obtain ⟨Q', hQ'w, hQ'm, -, hQ'supp⟩ := hTel (m + 1 + ℓ) m (fun ν => Pf m (Z' ν))
    (fun ν => Pf m (Z ν)) (fun ν ω => by simpa using (hlinZ ν).1 ω) hsumQ'
  have hgeo : ∀ r : ℝ, Tendsto (fun ν : ℕ => r * (1 / 2 : ℝ) ^ ν) atTop (𝓝 0) := fun r => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul r
  have hTlm' : ∀ ν, (Tl ν).mass ≤ ENNReal.ofReal (cB * t * (1 / 2) ^ ν) := by
    intro ν
    refine (hTlm ν).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ((1 / 2 : ℝ) ^ (ν + 3)) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ ν :=
      (pow_le_of_le_one (hbpos ν).le (hb1 ν) (by omega)).trans (hbν ν)
    calc (cB : ℝ) * ((1 / 2 : ℝ) ^ (ν + 3)) ^ (m + 2) * t =
          (cB * t) * ((1 / 2 : ℝ) ^ (ν + 3)) ^ (m + 2) := by ring
      _ ≤ (cB * t) * (1 / 2 : ℝ) ^ ν := mul_le_mul_of_nonneg_left h1 (mul_nonneg hcB0 ht0)
  have hXT : ∀ ω, Tendsto (fun ν => X ν ω) atTop (𝓝 (T ω)) := by
    intro ω
    have h := tendstoZeroOfMass Tl (fun ν => cB * t * (1 / 2 : ℝ) ^ ν)
      (fun ν => mul_nonneg (mul_nonneg hcB0 ht0) (by positivity)) (hgeo _) hTlm' ω
    have h2 : (fun ν => X ν ω) = fun ν => T ω - Tl ν ω :=
      funext fun ν => by rw [hTX ν ω]; ring
    rw [h2]
    simpa using (tendsto_const_nhds (x := T ω)).sub h
  have hHS0 : ∀ ω, Tendsto (fun ν => Hf m (Sν ν) ω) atTop (𝓝 0) := fun ω =>
    tendstoZeroOfMass (fun ν => Hf m (Sν ν)) (fun ν => K * t * (1 / 2 : ℝ) ^ ν)
      (fun ν => mul_nonneg hKt (by positivity)) (hgeo _) hHSm ω
  have hPS0 : ∀ ω, Tendsto (fun ν => Pf m (Sν ν) ω) atTop (𝓝 0) := fun ω =>
    tendstoZeroOfMass (fun ν => Pf m (Sν ν)) (fun ν => K * t * (1 / 2 : ℝ) ^ ν)
      (fun ν => mul_nonneg hKt (by positivity)) (hgeo _) hPSm ω
  
  have hhom : ∀ ν ω, X ν ω - Pf (m + 1) (X ν) ω =
      (Hf (m + 1) (X ν)).boundary ω + (1 * Hf m (Z' ν) ω + (-1) * Hf m (Sν ν) ω) := by
    intro ν ω
    rw [(hHX ν).2 ω, (hlinS ν).2 ω]
  
  have hQbd : Q.boundary = Q' := by
    ext ω
    have h1 : Tendsto (fun ν => (Pf (m + 1) (X ν)).boundary ω) atTop (𝓝 (Q.boundary ω)) :=
      hQw.boundary ω
    have h2 : ∀ ν, (Pf (m + 1) (X ν)).boundary ω = 1 * Pf m (Z' ν) ω + (-1) * Pf m (Sν ν) ω := by
      intro ν
      rw [(hHX ν).1]
      exact (hlinS ν).1 ω
    have h3 : Tendsto (fun ν => 1 * Pf m (Z' ν) ω + (-1) * Pf m (Sν ν) ω) atTop
        (𝓝 (1 * Q' ω + (-1) * 0)) :=
      (tendsto_const_nhds.mul (hQ'w ω)).add (tendsto_const_nhds.mul (hPS0 ω))
    have h4 := tendsto_nhds_unique (h1.congr h2) h3
    rw [h4]
    ring
  
  
  
  refine ⟨Q, R, S₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    have h1 : Tendsto (fun ν => X ν ω - Pf (m + 1) (X ν) ω) atTop (𝓝 (T ω - Q ω)) :=
      (hXT ω).sub (hQw ω)
    have h2 : Tendsto (fun ν => (Hf (m + 1) (X ν)).boundary ω +
        (1 * Hf m (Z' ν) ω + (-1) * Hf m (Sν ν) ω)) atTop
        (𝓝 (R.boundary ω + (1 * S₁ ω + (-1) * 0))) :=
      (hRw.boundary ω).add ((tendsto_const_nhds.mul (hSw ω)).add
        (tendsto_const_nhds.mul (hHS0 ω)))
    have h3 := tendsto_nhds_unique (h1.congr (fun ν => hhom ν ω)) h2
    rw [h3]
    ring
  · refine hQsupp _ (hSkel (m + 1) (m + 1 + ℓ) 1 one_pos) fun ν => ?_
    refine (hPX ν).2.2.1.trans (closure_minimal ?_ (hSkel (m + 1) (m + 1 + ℓ) 1 one_pos))
    rintro _ ⟨x, hx, rfl⟩
    exact hψL x (hELa (σ ν) (hσpos ν) x (hXsE ν hx))
  · intro F y r hBF ω hωB hω0
    have hcpt : IsCompact (tsupport (ω : EuclideanForm (Eucl (m + 1 + ℓ)) (m + 1))) :=
      ω.property.1.2
    obtain ⟨δ₀, hδ₀, hδ₀B⟩ := hcpt.exists_thickening_subset_open isOpen_ball hωB
    have h0 : ∀ ν, Pf (m + 1) (X ν) ω = 0 := by
      intro ν
      refine (hPX ν).2.2.2.2.2.1 F.2 (WithLp.toLp 2 (fun i => (F.1 i : ℝ))) ω
        (min (σ ν / 2) δ₀) (lt_min (half_pos (hσpos ν)) hδ₀) ?_ hω0
      intro x hx hψx i hi
      obtain ⟨x', hx', hxx'⟩ := mem_thickening_iff.1 hx
      have hx'E : σ ν ≤ infDist x' La := hXsE ν hx'
      have h1 : infDist x' La ≤ infDist x La + dist x' x := infDist_le_infDist_add_dist
      have h2 : dist x' x < σ ν / 2 := by
        rw [dist_comm]
        exact hxx'.trans_le (min_le_left _ _)
      have hxLa : x ∉ La := by
        intro hxL
        rw [infDist_zero_of_mem hxL] at h1
        linarith [hσpos ν]
      have hψB : ψ x ∈ ball y r := hδ₀B (thickening_mono (min_le_right _ _) _ hψx)
      have hface : ψ x ∈ latticeFace 1 F := hBF ⟨hψB, hψL x hxLa⟩
      have h3 : (ψ x) i = 1 * (F.1 i : ℝ) := (hface i).2 hi
      simpa using h3
    have h4 : Tendsto (fun ν => Pf (m + 1) (X ν) ω) atTop (𝓝 0) := by
      simp only [h0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hQw ω) h4
  · rw [hTt]
    exact massTotal _ _ _ K t hK0 ht0 hQm hAQ0 hBQ
  · rw [hQbd, hTt']
    exact massTotal _ _ _ K t' hK0 ht'0 hQ'm hAQ'0 hBQ'
  · rw [hTt]
    exact massTotal _ _ _ K t hK0 ht0 hRm hAR0 hBR
  · rw [hTt']
    exact massTotal _ _ _ K t' hK0 ht'0 hSm hAS0 hBS
  · refine union_subset (hQsupp _ isClosed_cthickening fun ν => ?_)
      (hRsupp _ isClosed_cthickening fun ν => ?_)
    · refine (hPX ν).2.2.1.trans (closure_minimal ?_ isClosed_cthickening)
      rintro _ ⟨x, hx, rfl⟩
      exact mem_cthickening_of_dist_le _ x _ _ (hXs ν hx).1
        (hdisp x (hELa _ (hσpos ν) x (hXsE ν hx)))
    · exact (hPX ν).2.2.2.1.trans
        (cthickening_subset_of_subset _ ((hXs ν).trans inter_subset_left))
  · rw [hQbd]
    refine union_subset (hQ'supp _ isClosed_cthickening fun ν => ?_)
      (hSsupp _ isClosed_cthickening fun ν => ?_)
    · refine (hPZ' ν).2.2.1.trans (closure_minimal ?_ isClosed_cthickening)
      rintro _ ⟨x, hx, rfl⟩
      exact mem_cthickening_of_dist_le _ x _ _ (hZ's ν hx).1
        (hdisp x (hELa _ (hσpos ν) x (hZ'sE ν hx)))
    · exact (hPZ' ν).2.2.2.1.trans
        (cthickening_subset_of_subset _ ((hZ's ν).trans inter_subset_left))
  · intro hTim
    have hXim : ∀ ν, IsIntegerMultiplicity (X ν) := fun ν => by
      rw [hX]
      exact (hrT _ (hEm _)).2.2.2.2 hTim
    exact ⟨hIMC _ _ Q _ (fun ν => ((hPX ν).2.2.2.2.1 (hXim ν)).1)
        (tailSmall _ _ _ hsumQ hQtail),
      hIMC _ _ R _ (fun ν => ((hPX ν).2.2.2.2.1 (hXim ν)).2)
        (tailSmall _ _ _ hsumR hRtail)⟩
  · intro _ hBim
    have hZ'im : ∀ ν, IsIntegerMultiplicity (Z' ν) := fun ν => by
      rw [hZ']
      exact (hrB _ (hEm _)).2.2.2.2 hBim
    exact hIMC _ _ S₁ _ (fun ν => ((hPZ' ν).2.2.2.2.1 (hZ'im ν)).2)
      (tailSmall _ _ _ hsumS hStail)

end DifferentialGeometry.Analysis.GeometricMeasure.Currents

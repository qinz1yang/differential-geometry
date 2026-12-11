module

public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Topology.Order

def finiteOrderRank {X : Type*} (r : LinearOrder X) (V : Finset X) (x : X) : ℕ :=
  let _ := r
  (V.filter fun y => y < x).card

theorem finiteOrderRank_mono {X : Type*} (r : LinearOrder X) (V : Finset X)
    {x y : X} (hxy : @LT.lt X r.toLT x y) :
    finiteOrderRank r V x ≤ finiteOrderRank r V y := by
  let _ := r
  unfold finiteOrderRank
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, lt_trans hz.2 hxy⟩

theorem finiteOrderRank_lt_of_mem {X : Type*} (r : LinearOrder X) (V : Finset X)
    {x y : X} (hx : x ∈ V) (hxy : @LT.lt X r.toLT x y) :
    finiteOrderRank r V x < finiteOrderRank r V y := by
  let _ := r
  unfold finiteOrderRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩
  · intro heq
    have hxRight : x ∈ V.filter (fun z => z < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← heq, Finset.mem_filter] at hxRight
    exact (lt_irrefl x hxRight.2).elim

theorem finiteOrderRank_eq_of_lt_iff {X : Type*}
    (r₁ r₂ : LinearOrder X) (V : Finset X) (x : X)
    (h : ∀ y ∈ V, @LT.lt X r₁.toLT y x ↔ @LT.lt X r₂.toLT y x) :
    finiteOrderRank r₁ V x = finiteOrderRank r₂ V x := by
  unfold finiteOrderRank
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter]
  exact and_congr_right fun hy => h y hy

open Classical in
noncomputable def orderAmalgamCode {X : Type*}
    (r₁ r₂ : LinearOrder X) (V₁ V₂ A : Finset X) (x : X) :
    ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  if x ∈ A then
      toLex (finiteOrderRank r₁ A x, toLex (2, 0))
    else if x ∈ V₁ then
      toLex (finiteOrderRank r₁ A x, toLex (0, finiteOrderRank r₁ V₁ x))
    else if x ∈ V₂ then
      toLex (finiteOrderRank r₂ A x, toLex (1, finiteOrderRank r₂ V₂ x))
    else
      toLex (0, toLex (3, 0))

open Classical in
structure OrderAmalgamTie (X : Type*) where
  val : X

open Classical in
noncomputable instance {X : Type*} : LinearOrder (OrderAmalgamTie X) :=
  linearOrderOfSTO WellOrderingRel

open Classical in
noncomputable def orderAmalgamKey {X : Type*}
    (r₁ r₂ : LinearOrder X) (V₁ V₂ A : Finset X) (x : X) :
    (ℕ ×ₗ (ℕ ×ₗ ℕ)) ×ₗ OrderAmalgamTie X :=
  toLex (orderAmalgamCode r₁ r₂ V₁ V₂ A x, ⟨x⟩)

open Classical in
theorem orderAmalgamKey_injective {X : Type*}
    (r₁ r₂ : LinearOrder X) (V₁ V₂ A : Finset X) :
    Function.Injective (orderAmalgamKey r₁ r₂ V₁ V₂ A) := by
  intro x y hxy
  have hlast := congrArg
    (fun z : (ℕ ×ₗ (ℕ ×ₗ ℕ)) ×ₗ OrderAmalgamTie X => z.2.val) hxy
  exact hlast

open Classical in
@[instance_reducible]
noncomputable def orderAmalgam {X : Type*}
    (r₁ r₂ : LinearOrder X) (V₁ V₂ A : Finset X) : LinearOrder X :=
  LinearOrder.lift' (orderAmalgamKey r₁ r₂ V₁ V₂ A)
    (orderAmalgamKey_injective r₁ r₂ V₁ V₂ A)

open Classical in
theorem orderAmalgamCode_lt_of_mem_left {X : Type*}
    (r₁ r₂ : LinearOrder X) {V₁ V₂ A : Finset X} {x y : X}
    (hxV : x ∈ V₁) (hyV : y ∈ V₁) (hxy : @LT.lt X r₁.toLT x y) :
    orderAmalgamCode r₁ r₂ V₁ V₂ A x < orderAmalgamCode r₁ r₂ V₁ V₂ A y := by
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · rw [orderAmalgamCode, ite_eq_left hxA, orderAmalgamCode, ite_eq_left hyA,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl (finiteOrderRank_lt_of_mem r₁ A hxA hxy)
  · rw [orderAmalgamCode, ite_eq_left hxA, orderAmalgamCode, ite_eq_right hyA, ite_eq_left hyV,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl (finiteOrderRank_lt_of_mem r₁ A hxA hxy)
  · have hmono := finiteOrderRank_mono r₁ A hxy
    rw [orderAmalgamCode, ite_eq_right hxA, ite_eq_left hxV, orderAmalgamCode, ite_eq_left hyA,
      Prod.Lex.toLex_lt_toLex]
    rcases hmono.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl (by omega)
  · have hmono := finiteOrderRank_mono r₁ A hxy
    rw [orderAmalgamCode, ite_eq_right hxA, ite_eq_left hxV, orderAmalgamCode, ite_eq_right hyA,
      ite_eq_left hyV, Prod.Lex.toLex_lt_toLex]
    rcases hmono.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      refine Or.inr ⟨rfl, ?_⟩
      exact finiteOrderRank_lt_of_mem r₁ V₁ hxV hxy

open Classical in
theorem orderAmalgamCode_lt_of_mem_right {X : Type*}
    (r₁ r₂ : LinearOrder X) {V₁ V₂ A : Finset X} {x y : X}
    (hinter : V₁ ∩ V₂ ⊆ A)
    (hagree : ∀ a ∈ A, ∀ b ∈ A,
      (@LT.lt X r₁.toLT a b ↔ @LT.lt X r₂.toLT a b))
    (hxV : x ∈ V₂) (hyV : y ∈ V₂) (hxy : @LT.lt X r₂.toLT x y) :
    orderAmalgamCode r₁ r₂ V₁ V₂ A x < orderAmalgamCode r₁ r₂ V₁ V₂ A y := by
  have hArank (z : X) (hz : z ∈ A) :
      finiteOrderRank r₁ A z = finiteOrderRank r₂ A z :=
    finiteOrderRank_eq_of_lt_iff r₁ r₂ A z (fun a ha => hagree a ha z hz)
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · have hxy₁ : @LT.lt X r₁.toLT x y := (hagree x hxA y hyA).mpr hxy
    rw [orderAmalgamCode, ite_eq_left hxA, orderAmalgamCode, ite_eq_left hyA,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl (finiteOrderRank_lt_of_mem r₁ A hxA hxy₁)
  · have hyNotV₁ : y ∉ V₁ := by
      intro hyV₁
      exact hyA (hinter (Finset.mem_inter.mpr ⟨hyV₁, hyV⟩))
    have hlt := finiteOrderRank_lt_of_mem r₂ A hxA hxy
    rw [orderAmalgamCode, ite_eq_left hxA, orderAmalgamCode, ite_eq_right hyA,
      ite_eq_right hyNotV₁, ite_eq_left hyV, Prod.Lex.toLex_lt_toLex, hArank x hxA]
    exact Or.inl hlt
  · have hxNotV₁ : x ∉ V₁ := by
      intro hxV₁
      exact hxA (hinter (Finset.mem_inter.mpr ⟨hxV₁, hxV⟩))
    have hmono := finiteOrderRank_mono r₂ A hxy
    rw [orderAmalgamCode, ite_eq_right hxA, ite_eq_right hxNotV₁, ite_eq_left hxV,
      orderAmalgamCode, ite_eq_left hyA, Prod.Lex.toLex_lt_toLex, hArank y hyA]
    rcases hmono.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl (by omega)
  · have hxNotV₁ : x ∉ V₁ := by
      intro hxV₁
      exact hxA (hinter (Finset.mem_inter.mpr ⟨hxV₁, hxV⟩))
    have hyNotV₁ : y ∉ V₁ := by
      intro hyV₁
      exact hyA (hinter (Finset.mem_inter.mpr ⟨hyV₁, hyV⟩))
    have hmono := finiteOrderRank_mono r₂ A hxy
    rw [orderAmalgamCode, ite_eq_right hxA, ite_eq_right hxNotV₁, ite_eq_left hxV,
      orderAmalgamCode, ite_eq_right hyA, ite_eq_right hyNotV₁, ite_eq_left hyV,
      Prod.Lex.toLex_lt_toLex]
    rcases hmono.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      refine Or.inr ⟨rfl, ?_⟩
      exact finiteOrderRank_lt_of_mem r₂ V₂ hxV hxy

open Classical in
theorem orderAmalgamKey_lt_of_code_lt {X : Type*}
    (r₁ r₂ : LinearOrder X) (V₁ V₂ A : Finset X) {x y : X}
    (h : orderAmalgamCode r₁ r₂ V₁ V₂ A x <
      orderAmalgamCode r₁ r₂ V₁ V₂ A y) :
    orderAmalgamKey r₁ r₂ V₁ V₂ A x < orderAmalgamKey r₁ r₂ V₁ V₂ A y := by
  change toLex (orderAmalgamCode r₁ r₂ V₁ V₂ A x, (⟨x⟩ : OrderAmalgamTie X)) <
    toLex (orderAmalgamCode r₁ r₂ V₁ V₂ A y, (⟨y⟩ : OrderAmalgamTie X))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

open Classical in
theorem orderAmalgam_lt_iff_left {X : Type*}
    (r₁ r₂ : LinearOrder X) {V₁ V₂ A : Finset X} {x y : X}
    (hxV : x ∈ V₁) (hyV : y ∈ V₁) :
    let _ := orderAmalgam r₁ r₂ V₁ V₂ A
    x < y ↔ @LT.lt X r₁.toLT x y := by
  change orderAmalgamKey r₁ r₂ V₁ V₂ A x < orderAmalgamKey r₁ r₂ V₁ V₂ A y ↔ _
  constructor
  · intro hkey
    let _ := r₁
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact hxy
    · subst y
      exact False.elim (lt_irrefl _ hkey)
    · have hreverse := orderAmalgamKey_lt_of_code_lt r₁ r₂ V₁ V₂ A
        (orderAmalgamCode_lt_of_mem_left r₁ r₂ hyV hxV hyx)
      exact False.elim (asymm hkey hreverse)
  · intro hxy
    exact orderAmalgamKey_lt_of_code_lt r₁ r₂ V₁ V₂ A
      (orderAmalgamCode_lt_of_mem_left r₁ r₂ hxV hyV hxy)

open Classical in
theorem orderAmalgam_lt_iff_right {X : Type*}
    (r₁ r₂ : LinearOrder X) {V₁ V₂ A : Finset X}
    (hinter : V₁ ∩ V₂ ⊆ A)
    (hagree : ∀ a ∈ A, ∀ b ∈ A,
      (@LT.lt X r₁.toLT a b ↔ @LT.lt X r₂.toLT a b))
    {x y : X} (hxV : x ∈ V₂) (hyV : y ∈ V₂) :
    let _ := orderAmalgam r₁ r₂ V₁ V₂ A
    x < y ↔ @LT.lt X r₂.toLT x y := by
  change orderAmalgamKey r₁ r₂ V₁ V₂ A x < orderAmalgamKey r₁ r₂ V₁ V₂ A y ↔ _
  constructor
  · intro hkey
    let _ := r₂
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact hxy
    · subst y
      exact False.elim (lt_irrefl _ hkey)
    · have hreverse := orderAmalgamKey_lt_of_code_lt r₁ r₂ V₁ V₂ A
        (orderAmalgamCode_lt_of_mem_right r₁ r₂ hinter hagree hyV hxV hyx)
      exact False.elim (asymm hkey hreverse)
  · intro hxy
    exact orderAmalgamKey_lt_of_code_lt r₁ r₂ V₁ V₂ A
      (orderAmalgamCode_lt_of_mem_right r₁ r₂ hinter hagree hxV hyV hxy)

end DifferentialGeometry.Topology.Order

namespace DifferentialGeometry.Topology


theorem exists_linearOrder_restrict_eq {X : Type*}
    (r₁ r₂ : LinearOrder X) (V₁ V₂ A : Finset X)
    (hinter : V₁ ∩ V₂ ⊆ A)
    (hagree : ∀ a ∈ A, ∀ b ∈ A,
      (@LT.lt X r₁.toLT a b ↔ @LT.lt X r₂.toLT a b)) :
    ∃ r : LinearOrder X,
      (∀ x ∈ V₁, ∀ y ∈ V₁,
        (@LT.lt X r.toLT x y ↔ @LT.lt X r₁.toLT x y)) ∧
      (∀ x ∈ V₂, ∀ y ∈ V₂,
        (@LT.lt X r.toLT x y ↔ @LT.lt X r₂.toLT x y)) := by
  refine ⟨DifferentialGeometry.Topology.Order.orderAmalgam r₁ r₂ V₁ V₂ A, ?_, ?_⟩
  · intro x hx y hy
    exact DifferentialGeometry.Topology.Order.orderAmalgam_lt_iff_left r₁ r₂ hx hy
  · intro x hx y hy
    exact DifferentialGeometry.Topology.Order.orderAmalgam_lt_iff_right r₁ r₂ hinter hagree hx hy

end DifferentialGeometry.Topology

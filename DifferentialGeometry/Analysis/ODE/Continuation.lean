module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem property_at_endpoint_of_local_step
    {a s : ℝ} {P N : ℝ → Prop} (has : a ≤ s)
    (hmono : ∀ ⦃t u⦄, a ≤ t → t ≤ u → P u → P t)
    (ha : P a)
    (hN : ∀ t, a ≤ t → t < s → P t → N t)
    (hlimit : ∀ T, a ≤ T → T ≤ s → (∀ t, a ≤ t → t < T → P t) → P T)
    (hstep : ∀ t, a ≤ t → t < s → P t → N t → ∃ u, t < u ∧ u ≤ s ∧ P u) : P s := by
  let A : Set ℝ := {t | a ≤ t ∧ t ≤ s ∧ P t}
  have hA : A.Nonempty := ⟨a, le_rfl, has, ha⟩
  have hAbdd : BddAbove A := ⟨s, fun _ ht => ht.2.1⟩
  let T := sSup A
  have haT : a ≤ T := le_csSup hAbdd ⟨le_rfl, has, ha⟩
  have hTs : T ≤ s := csSup_le hA fun _ ht => ht.2.1
  have hPT : P T := by
    apply hlimit T haT hTs
    intro t hat htT
    obtain ⟨u, huA, htu⟩ := exists_lt_of_lt_csSup hA htT
    exact hmono hat htu.le huA.2.2
  have hTeq : T = s := by
    by_contra hne
    have hTlt : T < s := lt_of_le_of_ne hTs hne
    obtain ⟨u, hTu, hus, hPu⟩ := hstep T haT hTlt hPT (hN T haT hTlt hPT)
    have huA : u ∈ A := ⟨haT.trans hTu.le, hus, hPu⟩
    exact (not_lt_of_ge (le_csSup hAbdd huA)) hTu
  rwa [hTeq] at hPT


namespace ODE

theorem exists_continuous_solution_family_extension
    {P X Y : Type*} [TopologicalSpace P]
    {a b : ℝ} {V : Set P} {p₀ : V}
    {Sol : (W : Set P) → (W → X) → Set ℝ → Prop}
    (hV : IsOpen V) (eval : X → ℝ → Y)
    (hmono : ∀ {V : Set P} {f : V → X} {t u : ℝ},
      a < t → t ≤ u → Sol V f (Icc a u) → Sol V f (Icc a t))
    (hlocal : ∀ (V : Set P), IsOpen V → ∀ (f : V → X) (t : ℝ), a < t → t < b →
      Sol V f (Icc a t) → ∀ p₀ : V,
        ∃ u, t < u ∧ u ≤ b ∧ ∃ W : Set P, IsOpen W ∧ p₀.1 ∈ W ∧ ∃ hWV : W ⊆ V,
          ∃ g : W → X, Sol W g (Icc a u) ∧
            ∀ (p : P) (hp : p ∈ W) (τ : ℝ), τ ∈ Icc a t →
              eval (g ⟨p, hp⟩) τ = eval (f ⟨p, hWV hp⟩) τ) :
    IsOpen {t : ℝ | a < t ∧ t < b ∧
      ∃ W : Set P, IsOpen W ∧ p₀.1 ∈ W ∧ W ⊆ V ∧
        ∃ g : W → X, Sol W g (Icc a t)} ∧
    (∀ {T : ℝ} {f : V → X}, a < T → T < b → Sol V f (Icc a T) →
      ∃ u, T < u ∧ u ≤ b ∧ ∃ W : Set P, IsOpen W ∧ p₀.1 ∈ W ∧ ∃ hWV : W ⊆ V,
        ∃ g : W → X, Sol W g (Icc a u) ∧
          ∀ (p : P) (hp : p ∈ W) (τ : ℝ), τ ∈ Icc a T →
            eval (g ⟨p, hp⟩) τ = eval (f ⟨p, hWV hp⟩) τ) := by
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨hat, htb, W, hW, hpW, hWV, g, hg⟩ := ht
    obtain ⟨u, htu, hub, W', hW', hpW', hWV', g', hg', _⟩ :=
      hlocal W hW g t hat htb hg ⟨p₀.1, hpW⟩
    refine Filter.mem_of_superset (Ioo_mem_nhds hat htu) ?_
    intro t' ht'
    by_cases hle : t' ≤ t
    · exact ⟨ht'.1, ht'.2.trans_le hub, W, hW, hpW, hWV, g,
        hmono (V := W) (f := g) (t := t') (u := t) ht'.1 hle hg⟩
    · have htt' : t < t' := lt_of_not_ge hle
      exact ⟨ht'.1, ht'.2.trans_le hub, W', hW', hpW', hWV'.trans hWV, g',
        hmono (V := W') (f := g') (t := t') (u := u) ht'.1 ht'.2.le hg'⟩
  · intro T f haT hTb hf
    exact hlocal V hV f T haT hTb hf p₀

end ODE

end DifferentialGeometry.Analysis

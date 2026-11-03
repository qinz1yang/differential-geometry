module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem flow_image_sublevel_eq_of_rate {X : Type*} {φ : ℝ → X → X}
    (hzero : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ t (φ s x))
    {f : X → ℝ} {a b : ℝ} (hab : a ≤ b) {D : Set X}
    (hD : ∀ t x, x ∈ D → φ t x ∈ D)
    (hstrip : ∀ x ∈ D, f x ≤ b → ∀ t, 0 ≤ t → a ≤ f x - t →
      f (φ t x) = f x - t)
    (hrate : ∀ x ∈ D, ∀ t, 0 ≤ t →
      f x - t ≤ f (φ t x) ∧ f (φ t x) ≤ f x) :
    φ (a - b) '' (D ∩ {x | f x ≤ a}) = D ∩ {x | f x ≤ b} := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have ht : 0 ≤ b - a := sub_nonneg.mpr hab
    have hxy : φ (b - a) (φ (a - b) x) = x := by
      have h := hadd (a - b) (b - a) x
      have hz : (a - b) + (b - a) = 0 := by ring
      rw [hz, hzero] at h
      exact h.symm
    have hle := (hrate (φ (a - b) x) (hD (a - b) x hx.1) (b - a) ht).1
    refine ⟨hD (a - b) x hx.1, ?_⟩
    change f (φ (a - b) x) ≤ b
    rw [hxy] at hle
    have hxa : f x ≤ a := hx.2
    linarith
  · rintro y hy
    let t : ℝ := b - a
    have ht : 0 ≤ t := by dsimp [t]; linarith
    let x : X := φ t y
    have hxD : x ∈ D := hD t y hy.1
    have hxle : f x ≤ a := by
      by_cases hst : a ≤ f y - t
      · have heq := hstrip y hy.1 hy.2 t ht hst
        have hfy : f y ≤ b := hy.2
        dsimp [x]
        rw [heq]
        linarith
      · by_cases hbelow : f y ≤ a
        · have hle := (hrate y hy.1 t ht).2
          exact le_trans hle hbelow
        · have hafy : a < f y := lt_of_not_ge hbelow
          let s : ℝ := f y - a
          have hs : 0 ≤ s := by dsimp [s]; linarith
          have hst' : s < t := by
            have hnot : f y - t < a := lt_of_not_ge hst
            dsimp [s, t]
            linarith
          have heq := hstrip y hy.1 hy.2 s hs (by dsimp [s]; linarith)
          let z : X := φ s y
          have hzval : f z = a := by
            dsimp [z]
            rw [heq]
            dsimp [s]
            ring
          have hflow : x = φ (t - s) z := by
            have h := hadd s (t - s) y
            change φ (s + (t - s)) y = φ (t - s) (φ s y) at h
            rw [add_sub_cancel] at h
            exact h
          have hle := (hrate z (hD s y hy.1) (t - s) (by linarith)).2
          rw [hflow]
          exact le_trans hle (le_of_eq hzval)
    refine ⟨x, ⟨hxD, hxle⟩, ?_⟩
    have h := hadd t (a - b) y
    have hz : t + (a - b) = 0 := by dsimp [t]; ring
    calc
      φ (a - b) x = φ (t + (a - b)) y := h.symm
      _ = φ 0 y := by rw [hz]
      _ = y := hzero y

theorem flow_image_level_eq_of_rate {X : Type*} {φ : ℝ → X → X}
    (hzero : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ t (φ s x))
    {f : X → ℝ} {a b : ℝ} (hab : a ≤ b) {D : Set X}
    (hD : ∀ t x, x ∈ D → φ t x ∈ D)
    (hstrip : ∀ x ∈ D, f x ≤ b → ∀ t, 0 ≤ t → a ≤ f x - t →
      f (φ t x) = f x - t)
    (hback : ∀ x ∈ D, f x ≤ b → ∀ t, 0 ≤ t → a ≤ f x → f x + t ≤ b →
      f (φ (-t) x) = f x + t) :
    φ (a - b) '' (D ∩ f ⁻¹' {a}) = D ∩ f ⁻¹' {b} := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have ht : 0 ≤ b - a := sub_nonneg.mpr hab
    have hfx : f x = a := hx.2
    have heq := hback x hx.1 (by rw [hfx]; linarith) (b - a) ht
      (by rw [hfx]) (by rw [hfx]; ring_nf; linarith)
    refine ⟨hD (a - b) x hx.1, ?_⟩
    change f (φ (a - b) x) = b
    have hneg : a - b = -(b - a) := by ring
    rw [hneg, heq, hfx]
    ring
  · rintro y hy
    let t : ℝ := b - a
    have ht : 0 ≤ t := by dsimp [t]; linarith
    let x : X := φ t y
    have hxD : x ∈ D := hD t y hy.1
    have hfy : f y = b := hy.2
    have hxval : f x = a := by
      have heq := hstrip y hy.1 (by rw [hfy]) t ht
        (by rw [hfy]; dsimp [t]; linarith)
      dsimp [x]
      rw [heq, hfy]
      dsimp [t]
      ring
    refine ⟨x, ⟨hxD, ?_⟩, ?_⟩
    · change f x = a
      exact hxval
    · have h := hadd t (a - b) y
      have hz : t + (a - b) = 0 := by dsimp [t]; ring
      calc
        φ (a - b) x = φ (t + (a - b)) y := h.symm
        _ = φ 0 y := by rw [hz]
        _ = y := hzero y

end DifferentialGeometry.Analysis

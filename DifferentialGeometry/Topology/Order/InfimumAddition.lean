module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

public section

namespace WithTop

open Set

section

variable {R : Type*} [ConditionallyCompleteLattice R] [Nonempty R]

private theorem bddBelow_coe_preimage {A : Set (WithTop R)} (hA : BddBelow A) :
    BddBelow ((fun r : R => (r : WithTop R)) ⁻¹' A) := by
  obtain ⟨a, ha⟩ := hA
  cases a using WithTop.recTopCoe with
  | top =>
    refine ⟨Classical.arbitrary R, ?_⟩
    intro r hr
    exact (WithTop.not_top_le_coe r (ha hr)).elim
  | coe a =>
    exact ⟨a, fun r hr => WithTop.coe_le_coe.mp (ha hr)⟩

private theorem sInf_eq_sInf_coe_preimage {A : Set (WithTop R)} (hA : BddBelow A) :
    sInf A = sInf ((fun r : R => (r : WithTop R)) ''
      ((fun r : R => (r : WithTop R)) ⁻¹' A)) := by
  have hB := Monotone.map_bddBelow WithTop.coe_mono (bddBelow_coe_preimage hA)
  have hlower : lowerBounds A = lowerBounds ((fun r : R => (r : WithTop R)) ''
      ((fun r : R => (r : WithTop R)) ⁻¹' A)) := by
    ext x
    constructor
    · intro hx y hy
      obtain ⟨r, hr, rfl⟩ := hy
      exact hx hr
    · intro hx y hy
      cases y using WithTop.recTopCoe with
      | top => exact le_top
      | coe r => exact hx ⟨r, hy, rfl⟩
  apply (WithTop.isGLB_sInf' hA).unique
  change IsGreatest (lowerBounds A) _
  rw [hlower]
  exact WithTop.isGLB_sInf' hB

end

theorem sInf_add {R : Type*} [ConditionallyCompleteLattice R] [AddCommGroup R]
    [IsOrderedAddMonoid R] {A B : Set (WithTop R)} (hA : BddBelow A) (hB : BddBelow B) :
    sInf A + sInf B = sInf (Set.image2 (fun a b : WithTop R => a + b) A B) := by
  let A₀ : Set R := (fun r : R => (r : WithTop R)) ⁻¹' A
  let B₀ : Set R := (fun r : R => (r : WithTop R)) ⁻¹' B
  have hAB : BddBelow (Set.image2 (fun a b : WithTop R => a + b) A B) := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨a + b, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact add_le_add (ha hx) (hb hy)
  have hpre : (fun r : R => (r : WithTop R)) ⁻¹'
      Set.image2 (fun a b : WithTop R => a + b) A B = Set.image2 (fun a b : R => a + b) A₀ B₀ := by
    ext r
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      cases x using WithTop.recTopCoe with
      | top => simp only [WithTop.top_add, WithTop.top_ne_coe] at hxy
      | coe x =>
        cases y using WithTop.recTopCoe with
        | top => simp only [WithTop.add_top, WithTop.top_ne_coe] at hxy
        | coe y => exact ⟨x, hx, y, hy, WithTop.coe_injective hxy⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x : WithTop R), hx, (y : WithTop R), hy, rfl⟩
  rw [sInf_eq_sInf_coe_preimage hA, sInf_eq_sInf_coe_preimage hB,
    sInf_eq_sInf_coe_preimage hAB, hpre]
  change sInf ((fun r : R => (r : WithTop R)) '' A₀) +
      sInf ((fun r : R => (r : WithTop R)) '' B₀) =
    sInf ((fun r : R => (r : WithTop R)) ''
      Set.image2 (fun a b : R => a + b) A₀ B₀)
  have hA₀ : BddBelow A₀ := bddBelow_coe_preimage hA
  have hB₀ : BddBelow B₀ := bddBelow_coe_preimage hB
  by_cases hAne : A₀.Nonempty
  · by_cases hBne : B₀.Nonempty
    · have hABne : (Set.image2 (fun a b : R => a + b) A₀ B₀).Nonempty :=
        hAne.image2 (f := fun a b : R => a + b) hBne
      have hABbdd : BddBelow (Set.image2 (fun a b : R => a + b) A₀ B₀) := by
        obtain ⟨a, ha⟩ := hA₀
        obtain ⟨b, hb⟩ := hB₀
        exact ⟨a + b, by
          rintro z ⟨x, hx, y, hy, rfl⟩
          exact add_le_add (ha hx) (hb hy)⟩
      have hInf : sInf (Set.image2 (fun a b : R => a + b) A₀ B₀) = sInf A₀ + sInf B₀ :=
        csInf_image2_eq_csInf_csInf
          (u := fun p q : R => p + q)
          (l₁ := fun q p : R => p - q) (l₂ := fun p q : R => q - p)
          (fun _ _ _ => sub_le_iff_le_add) (fun _ _ _ => sub_le_iff_le_add')
          hAne hA₀ hBne hB₀
      rw [← WithTop.coe_sInf' hAne hA₀, ← WithTop.coe_sInf' hBne hB₀,
        ← WithTop.coe_sInf' hABne hABbdd, hInf, WithTop.coe_add]
    · have hBe : B₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
      rw [hBe, Set.image_empty, WithTop.sInf_empty, Set.image2_empty_right,
        Set.image_empty, WithTop.sInf_empty, WithTop.add_top]
  · have hAe : A₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    rw [hAe, Set.image_empty, WithTop.sInf_empty, Set.image2_empty_left,
      Set.image_empty, WithTop.sInf_empty, WithTop.top_add]

theorem sInf_iUnion_image2_add {ι : Type*} {A B : ι → Set (WithTop ℝ)}
    (hA : ∀ z, BddBelow (A z)) (hB : ∀ z, BddBelow (B z))
    (hU : BddBelow (⋃ z, Set.image2 (fun a b : WithTop ℝ => a + b) (A z) (B z))) :
    sInf (⋃ z, Set.image2 (fun a b : WithTop ℝ => a + b) (A z) (B z)) =
      sInf (Set.range fun z => sInf (A z) + sInf (B z)) := by
  let C (z : ι) : Set (WithTop ℝ) :=
    Set.image2 (fun a b : WithTop ℝ => a + b) (A z) (B z)
  have hC (z : ι) : BddBelow (C z) := by
    obtain ⟨a, ha⟩ := hA z
    obtain ⟨b, hb⟩ := hB z
    exact ⟨a + b, by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact add_le_add (ha hx) (hb hy)⟩
  have hCglb (z : ι) : IsGLB (C z) (sInf (C z)) := WithTop.isGLB_sInf' (hC z)
  have hRangeBdd : BddBelow (Set.range fun z => sInf (C z)) := by
    obtain ⟨c, hc⟩ := hU
    refine ⟨c, ?_⟩
    rintro y ⟨z, rfl⟩
    exact (hCglb z).2 (fun y hy => hc (Set.mem_iUnion_of_mem z hy))
  have hOuter : sInf (⋃ z, C z) = sInf (Set.range fun z => sInf (C z)) :=
    (WithTop.isGLB_sInf' hU).unique
      ((isGLB_iUnion_iff_of_isGLB hCglb _).mp (WithTop.isGLB_sInf' hRangeBdd))
  calc
    sInf (⋃ z, Set.image2 (fun a b : WithTop ℝ => a + b) (A z) (B z)) =
        sInf (Set.range fun z => sInf (C z)) := hOuter
    _ = sInf (Set.range fun z => sInf (A z) + sInf (B z)) := by
      have hfun : (fun z : ι => sInf (C z)) =
          (fun z : ι => sInf (A z) + sInf (B z)) := by
        funext z
        exact (WithTop.sInf_add (hA z) (hB z)).symm
      rw [hfun]

theorem sInf_coe_image_add {R : Type*} [ConditionallyCompleteLattice R]
    [AddCommGroup R] [IsOrderedAddMonoid R] {A B : Set R} (hAbdd : BddBelow A) (hBbdd : BddBelow B) :
    sInf ((fun r : R => (r : WithTop R)) '' A) + sInf ((fun r : R => (r : WithTop R)) '' B) =
      sInf ((fun r : R => (r : WithTop R)) '' Set.image2 (fun a b : R => a + b) A B) := by
  have himage : Set.image2 (fun a b : WithTop R => a + b)
      ((fun r : R => (r : WithTop R)) '' A) ((fun r : R => (r : WithTop R)) '' B) =
      (fun r : R => (r : WithTop R)) '' Set.image2 (fun a b : R => a + b) A B := by
    ext x
    constructor
    · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : WithTop R), ⟨a, ha, rfl⟩, (b : WithTop R), ⟨b, hb, rfl⟩, rfl⟩
  rw [WithTop.sInf_add (WithTop.coe_mono.map_bddBelow hAbdd)
    (WithTop.coe_mono.map_bddBelow hBbdd), himage]

end WithTop

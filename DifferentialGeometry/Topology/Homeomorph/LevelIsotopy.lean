module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem level_sign_of_isotopy {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
    [PreconnectedSpace P] {Ψ : P × M → ℝ} (p₀ : P) (hΨ : Continuous Ψ)
    {Φ : P → M → M} (hΦ : ∀ x, Continuous fun p : P => Φ p x)
    (hΦ0 : ∀ x, Φ p₀ x = x) (hinj : ∀ t, Function.Injective (Φ t))
    (hlev : ∀ t, Φ t '' {x | Ψ (p₀, x) = 0} = {x | Ψ (t, x) = 0})
    (t : P) (x : M) :
    (Ψ (t, Φ t x) = 0 ↔ Ψ (p₀, x) = 0) ∧
      (Ψ (t, Φ t x) < 0 ↔ Ψ (p₀, x) < 0) := by
  have hzero : ∀ s, Ψ (s, Φ s x) = 0 ↔ Ψ (p₀, x) = 0 := by
    intro s
    constructor
    · intro h
      have hm : Φ s x ∈ Φ s '' {x | Ψ (p₀, x) = 0} := by
        rw [hlev s]
        exact h
      obtain ⟨y, hy, hyx⟩ := hm
      rw [← hinj s hyx]
      exact hy
    · intro h
      have hm : Φ s x ∈ Φ s '' {x | Ψ (p₀, x) = 0} := mem_image_of_mem _ h
      rw [hlev s] at hm
      exact hm
  refine ⟨hzero t, ?_⟩
  by_cases h0 : Ψ (p₀, x) = 0
  · rw [(hzero t).mpr h0, h0]
  have hc : Continuous fun s : P => Ψ (s, Φ s x) :=
    hΨ.comp (continuous_id.prodMk (hΦ x))
  have heq : {s : P | Ψ (s, Φ s x) < 0} = {s : P | Ψ (s, Φ s x) ≤ 0} := by
    ext s
    change (Ψ (s, Φ s x) < 0) ↔ (Ψ (s, Φ s x) ≤ 0)
    exact ⟨fun h => le_of_lt h,
      fun h => lt_of_le_of_ne h fun h' => h0 ((hzero s).mp h')⟩
  have hA : IsClopen {s : P | Ψ (s, Φ s x) < 0} := by
    refine ⟨?_, isOpen_lt hc continuous_const⟩
    rw [heq]
    exact isClosed_le hc continuous_const
  have h00 : (Ψ (p₀, Φ p₀ x) < 0 ↔ Ψ (p₀, x) < 0) := by rw [hΦ0]
  rcases isClopen_iff.mp hA with h | h
  · have ht : t ∉ {s : P | Ψ (s, Φ s x) < 0} := by
      rw [h]
      exact notMem_empty t
    have h0' : p₀ ∉ {s : P | Ψ (s, Φ s x) < 0} := by
      rw [h]
      exact notMem_empty p₀
    exact iff_of_false ht (fun hx => h0' (h00.mpr hx))
  · have ht : t ∈ {s : P | Ψ (s, Φ s x) < 0} := by
      rw [h]
      exact mem_univ t
    have h0' : p₀ ∈ {s : P | Ψ (s, Φ s x) < 0} := by
      rw [h]
      exact mem_univ p₀
    exact iff_of_true ht (h00.mp h0')

theorem level_sign_and_image_sublevel_of_isotopy {M P : Type*} [TopologicalSpace M]
    [TopologicalSpace P] [hPc : PreconnectedSpace P] {Ψ : P × M → ℝ} (p₀ : P)
    (hΨ : Continuous Ψ) {Φ : P → M → M} (hΦ : ∀ x, Continuous fun p : P => Φ p x)
    (hΦ0 : ∀ x, Φ p₀ x = x) (hinj : ∀ t, Function.Injective (Φ t))
    (hsurj : ∀ t, Function.Surjective (Φ t))
    (hlev : ∀ t, Φ t '' {x | Ψ (p₀, x) = 0} = {x | Ψ (t, x) = 0})
    (t : P) :
    (∀ x, (Ψ (t, Φ t x) = 0 ↔ Ψ (p₀, x) = 0) ∧
      (Ψ (t, Φ t x) < 0 ↔ Ψ (p₀, x) < 0)) ∧
      Φ t '' {x | Ψ (p₀, x) ≤ 0} = {x | Ψ (t, x) ≤ 0} := by
  refine ⟨fun x => level_sign_of_isotopy p₀ hΨ hΦ hΦ0 hinj hlev t x, ?_⟩
  have hle : ∀ x, Ψ (t, Φ t x) ≤ 0 ↔ Ψ (p₀, x) ≤ 0 := by
    intro x
    obtain ⟨h1, h2⟩ := level_sign_of_isotopy p₀ hΨ hΦ hΦ0 hinj hlev t x
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h2]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hle x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := hsurj t y
    exact ⟨x, (hle x).mp hy, rfl⟩

end DifferentialGeometry.Topology

namespace Homeomorph

theorem image_sublevel_eq_of_image_level_eq
    {X : Type*} [TopologicalSpace X] (P : ℝ → X ≃ₜ X)
    {a b c : ℝ} {f : X → ℝ} (hf : Continuous f)
    (hP : ∀ x, ContinuousOn (fun t => P t x) (Icc a b))
    (hPa : P a = Homeomorph.refl X)
    (hlevel : ∀ t ∈ Icc a b, P t '' {x | f x = c} = {x | f x = c})
    (t : ℝ) (ht : t ∈ Icc a b) :
    P t '' {x | f x ≤ c} = {x | f x ≤ c} := by
  have hab : a ≤ b := ht.1.trans ht.2
  let p₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let Φ : Icc a b → X → X := fun s x => P s.1 x
  let Ψ : Icc a b × X → ℝ := fun q => f q.2 - c
  have hΨ : Continuous Ψ := (hf.comp continuous_snd).sub continuous_const
  have hΦ : ∀ x, Continuous fun p : Icc a b => Φ p x := fun x => (hP x).domRestrict
  have hΦ0 : ∀ x, Φ p₀ x = x := by
    intro x
    change P a x = x
    rw [hPa]
    rfl
  have hlev : ∀ s : Icc a b, Φ s '' {x | Ψ (p₀, x) = 0} = {x | Ψ (s, x) = 0} := by
    intro s
    change P s.1 '' {x | f x - c = 0} = {x | f x - c = 0}
    simpa only [sub_eq_zero] using hlevel s.1 s.2
  have hPc : PreconnectedSpace (Icc a b) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := a) (b := b))
  have h := (DifferentialGeometry.Topology.level_sign_and_image_sublevel_of_isotopy (M := X) (hPc := hPc) p₀ hΨ hΦ hΦ0
    (fun s => (P s.1).injective) (fun s => (P s.1).surjective) hlev ⟨t, ht⟩).2
  dsimp only [Φ, Ψ] at h
  simpa only [sub_nonpos] using h

theorem isOpen_image_prod_level_of_height_translation
    {X : Type*} [TopologicalSpace X] (Φ : ℝ → X ≃ₜ X)
    (hΦi : Continuous (fun p : ℝ × X => (Φ p.1).symm p.2))
    {f : X → ℝ} (hf : Continuous f) {N : Set X} (hN : IsOpen N)
    {J : Set ℝ} (hJ : IsOpen J) (a : ℝ)
    (hheight : ∀ t ∈ J, ∀ x ∈ N, f (Φ t x) = f x + t) :
    IsOpen ((fun p : ℝ × X => Φ p.1 p.2) '' (J ×ˢ (N ∩ {x | f x = a}))) := by
  have heq : (fun p : ℝ × X => Φ p.1 p.2) '' (J ×ˢ (N ∩ {x | f x = a})) =
      {y | f y - a ∈ J ∧ (Φ (f y - a)).symm y ∈ N} := by
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, ⟨ht, hx, hxa⟩, rfl⟩
      have hvalue : f (Φ t x) - a = t := by rw [hheight t ht x hx, hxa]; ring
      simp only [mem_ofPred_eq, hvalue, symm_apply_apply]
      exact ⟨ht, hx⟩
    · intro hy
      have hh := hheight (f y - a) hy.1 ((Φ (f y - a)).symm y) hy.2
      rw [(Φ (f y - a)).apply_symm_apply] at hh
      refine ⟨(f y - a, (Φ (f y - a)).symm y), ⟨hy.1, hy.2, ?_⟩,
        (Φ (f y - a)).apply_symm_apply y⟩
      change f ((Φ (f y - a)).symm y) = a
      linarith
  rw [heq]
  exact (hJ.preimage (hf.sub continuous_const)).inter
    (hN.preimage (hΦi.comp ((hf.sub continuous_const).prodMk continuous_id)))

end Homeomorph

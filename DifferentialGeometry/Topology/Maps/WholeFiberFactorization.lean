module

public import DifferentialGeometry.Topology.Maps.CompactFullPreimage

@[expose] public section

set_option autoImplicit false
open Set Function

namespace DifferentialGeometry.Topology

theorem isProperMap_and_surjective_restrictPreimage_of_compact {M H : Type*}
    [TopologicalSpace M] [CompactSpace M] [TopologicalSpace H] [T2Space H]
    (f : M → H) (hf : Continuous f) (A : Set H) (hA : A ⊆ range f) :
    IsProperMap (A.restrictPreimage f) ∧ Surjective (A.restrictPreimage f) := by
  refine ⟨isProperMap_restrictPreimage_of_compact f hf A, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hA hy
  exact ⟨⟨x, hy⟩, rfl⟩

theorem preimage_singleton_eq_of_injOn_factor {M Y Z : Type*} (f : M → Y) (g : M → Z)
    (Θ : Y → Z) (V : Set Y) (hinj : InjOn Θ V) (hfac : ∀ p, f p ∈ V → g p = Θ (f p))
    {y : Y} (hy : y ∈ V) (hloc : ∀ p, g p = Θ y → f p ∈ V) :
    g ⁻¹' {Θ y} = f ⁻¹' {y} :=
  Set.ext fun p => Iff.intro
    (fun hp => hinj (hloc p hp) hy ((hfac p (hloc p hp)).symm.trans hp))
    (fun hp => hp ▸ hfac p (hp ▸ hy))

theorem preimage_singleton_eq_inter_coordinate {M Z A : Type*} (g : M → Z) (κ : Z → A)
    (Y : Set M) (V : Set Z) (hinj : InjOn κ V) {w : Z} (hw : w ∈ V)
    (hYV : ∀ p ∈ Y, g p ∈ V) (hloc : ∀ p, g p = w → p ∈ Y) :
    g ⁻¹' {w} = Y ∩ (κ ∘ g) ⁻¹' {κ w} :=
  Set.ext fun p => Iff.intro
    (fun hp => ⟨hloc p hp, congrArg κ hp⟩)
    (fun hp => hinj (hYV p hp.1) hw hp.2)

theorem groupoid_transition_bijective_and_intertwines {M M' N : Type*} [Nonempty M'] (f : M → N) (φ : M' → N)
    (U' : Set M') (e : M ≃ M') (Ψ : ℝ → ℝ → M → M) (D C : Set M)
    (hf : ∀ x ∈ D, f x ∈ φ '' U')
    (hΨid : ∀ s y, Ψ s s y = y) (hΨgrp : ∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y)
    (hΨC : ∀ s t y, y ∉ C → Ψ s t y = y)
    (hΨ1 : ∀ x ∈ D, Ψ 0 1 x = e.symm (Function.invFunOn φ U' (f x))) :
    (∀ p, Ψ 0 0 p = p) ∧
    (∀ μ, Function.Bijective (fun p => Ψ μ 0 p)) ∧
    (∀ μ p, p ∉ C → Ψ μ 0 p = p) ∧
    ∀ p, Ψ 1 0 p ∈ D → f (Ψ 1 0 p) = φ (e p) := by
  refine ⟨fun p => hΨid 0 p, fun μ => ?_, fun μ p hp => hΨC μ 0 p hp, fun p hp => ?_⟩
  · refine ⟨fun x y hxy => ?_, fun y => ⟨Ψ 0 μ y, ?_⟩⟩
    · have h := congrArg (Ψ 0 μ) hxy
      simp only [hΨgrp, hΨid] at h
      exact h
    · simp only [hΨgrp, hΨid]
  · have h1 : Ψ 0 1 (Ψ 1 0 p) = p := by rw [hΨgrp, hΨid]
    rw [hΨ1 _ hp, Equiv.symm_apply_eq] at h1
    rw [← h1]
    exact (Function.invFunOn_eq (hf _ hp)).symm

end DifferentialGeometry.Topology

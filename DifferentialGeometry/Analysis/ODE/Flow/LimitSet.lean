module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis.ODE

theorem exists_compact_alphaLimit_subset {M : Type*} [TopologicalSpace M] [T2Space M]
    {Φ : Flow ℝ M} {C : Set M} (hC : IsCompact C) {x : M}
    (hcon : ∀ t : ℝ, 0 ≤ t → Φ (-t) x ∈ C) :
    ∃ Ω : Set M, Ω.Nonempty ∧ IsCompact Ω ∧ Ω ⊆ C ∧ ∀ t : ℝ, MapsTo (Φ t) Ω Ω := by
  set ψ : Flow ℝ M := Φ.reverse with hψ
  have hψ' : ∀ t y, ψ t y = Φ (-t) y := fun t y => rfl
  set Ω := omegaLimit atTop (⇑ψ) {x} with hΩ
  have himage : closure (image2 (⇑ψ) (Ici 0) {x}) ⊆ C := by
    refine closure_minimal ?_ hC.isClosed
    rintro _ ⟨t, ht, y, hy, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    rw [hψ']
    exact hcon t ht
  have hΩC : Ω ⊆ C :=
    (omegaLimit_subset_closure_image2 atTop (⇑ψ) {x} (Ici_mem_atTop (0 : ℝ))).trans himage
  have hΩne : Ω.Nonempty :=
    nonempty_omegaLimit_of_isCompact_absorbing atTop (⇑ψ) {x} hC
      ⟨Ici 0, Ici_mem_atTop 0, himage⟩ (singleton_nonempty x)
  have hΩc : IsCompact Ω := hC.of_isClosed_subset (isClosed_omegaLimit _ _ _) hΩC
  have hinv : ∀ t, MapsTo (ψ t) Ω Ω :=
    Flow.isInvariant_omegaLimit atTop ψ {x} fun t =>
      tendsto_atTop_atTop.2 fun b => ⟨b - t, fun s hs => by linarith⟩
  refine ⟨Ω, hΩne, hΩc, hΩC, fun t z hz => ?_⟩
  have := hinv (-t) hz
  change Φ (-(-t)) z ∈ Ω at this
  rwa [neg_neg] at this

end DifferentialGeometry.Analysis.ODE

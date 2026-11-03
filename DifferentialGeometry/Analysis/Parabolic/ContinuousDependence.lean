module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic

theorem continuous_solution_family_of_continuous_initial_and_unique
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    (Solves : X → ℝ → Y → Prop) (Init : Y → X → Prop) (d : ℝ)
    (initial : P → X) (hinit : Continuous initial)
    (hlocal : ∀ p : P, ∃ U ∈ 𝓝 (initial p), ∃ sol : U → Y, Continuous sol ∧
      ∀ y : U, Solves y.1 d (sol y) ∧ Init (sol y) y.1)
    (unique : ∀ x f g, Solves x d f → Solves x d g → Init f x → Init g x → f = g)
    (family : P → Y) (hfamily : ∀ p, Solves (initial p) d (family p) ∧ Init (family p) (initial p)) :
    Continuous family := by
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨U, hU, sol, hsol, hprop⟩ := hlocal p₀
  have hV : initial ⁻¹' U ∈ 𝓝 p₀ := hinit.continuousAt.preimage_mem_nhds hU
  have hcontOn : ContinuousOn family (initial ⁻¹' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous (fun p : (initial ⁻¹' U) => (⟨initial p.1, p.2⟩ : U)) :=
      (hinit.comp continuous_subtype_val).subtype_mk (fun p => p.2)
    refine (hsol.comp hsub).congr (fun p => ?_)
    exact (unique (initial p.1) (family p.1) (sol ⟨initial p.1, p.2⟩)
      (hfamily p.1).1 (hprop ⟨initial p.1, p.2⟩).1 (hfamily p.1).2
      (hprop ⟨initial p.1, p.2⟩).2).symm
  exact hcontOn.continuousAt hV

end DifferentialGeometry.Analysis.Parabolic

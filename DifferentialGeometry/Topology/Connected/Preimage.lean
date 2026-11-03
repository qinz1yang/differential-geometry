module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTubePages

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology

theorem isPreconnected_inter_preimage_of_isCompact
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [Nonempty X] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) {C : Set Z} (hC : IsPreconnected C) {chart : Z → Y}
    (hchart : ContinuousOn chart C) (hsurj : chart '' C ⊆ f '' K)
    (hinj : ∀ x ∈ K, ∀ y ∈ K, f x = f y → f x ∈ chart '' C → x = y) :
    IsPreconnected (K ∩ f ⁻¹' (chart '' C)) := by
  have hcont : ContinuousOn (Function.invFunOn f K ∘ chart) C :=
    (PiecewiseLinear.continuousOn_invFunOn_of_isCompact_of_forall_eq hK hf hsurj hinj).comp hchart
      fun q hq => ⟨q, hq, rfl⟩
  have heq : K ∩ f ⁻¹' (chart '' C) = (Function.invFunOn f K ∘ chart) '' C := by
    ext x
    constructor
    · rintro ⟨hx, q, hq, hqx⟩
      refine ⟨q, hq, ?_⟩
      have hex : ∃ a ∈ K, f a = chart q := ⟨x, hx, hqx.symm⟩
      exact hinj _ (Function.invFunOn_mem hex) x hx ((Function.invFunOn_eq hex).trans hqx)
        (by rw [Function.invFunOn_eq hex]; exact ⟨q, hq, rfl⟩)
    · rintro ⟨q, hq, rfl⟩
      have hex : ∃ a ∈ K, f a = chart q := hsurj ⟨q, hq, rfl⟩
      exact ⟨Function.invFunOn_mem hex, q, hq, (Function.invFunOn_eq hex).symm⟩
  rw [heq]
  exact hC.image _ hcont

end DifferentialGeometry.Topology

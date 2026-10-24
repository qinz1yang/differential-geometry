import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff

open Set Topology

namespace DifferentialGeometry.Topology

private theorem continuousOn_invFunOn_of_isCompact_of_forall_eq {α β : Type*}
    [TopologicalSpace α] [Nonempty α] [TopologicalSpace β] [T2Space β] {f : α → β} {K : Set α}
    {W : Set β} (hK : IsCompact K) (hf : ContinuousOn f K) (hW : W ⊆ f '' K)
    (huniq : ∀ x ∈ K, ∀ y ∈ K, f x = f y → f x ∈ W → x = y) :
    ContinuousOn (Function.invFunOn f K) W := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ K),
    ((hK.inter_left hC).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyW⟩
    have hex : ∃ a ∈ K, f a = y := hW hyW
    exact ⟨⟨_, ⟨hy, Function.invFunOn_mem hex⟩, Function.invFunOn_eq hex⟩, hyW⟩
  · rintro ⟨⟨x, ⟨hxC, hxK⟩, rfl⟩, hyW⟩
    have hex : ∃ a ∈ K, f a = f x := ⟨x, hxK, rfl⟩
    have heq : Function.invFunOn f K (f x) = x :=
      huniq _ (Function.invFunOn_mem hex) x hxK (Function.invFunOn_eq hex)
        (by rw [Function.invFunOn_eq hex]; exact hyW)
    refine ⟨?_, hyW⟩
    rw [mem_preimage, heq]
    exact hxC

theorem isPreconnected_inter_preimage_of_isCompact
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [Nonempty X] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) {C : Set Z} (hC : IsPreconnected C) {chart : Z → Y}
    (hchart : ContinuousOn chart C) (hsurj : chart '' C ⊆ f '' K)
    (hinj : ∀ x ∈ K, ∀ y ∈ K, f x = f y → f x ∈ chart '' C → x = y) :
    IsPreconnected (K ∩ f ⁻¹' (chart '' C)) := by
  have hcont : ContinuousOn (Function.invFunOn f K ∘ chart) C :=
    (continuousOn_invFunOn_of_isCompact_of_forall_eq hK hf hsurj hinj).comp hchart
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

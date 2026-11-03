module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology

namespace DifferentialGeometry.Topology

theorem preconnectedSpace_of_isOpenMap_fibres {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [PreconnectedSpace β] {g : α → β}
    (hg : IsOpenMap g) (hs : Surjective g) (hfib : ∀ b, IsPreconnected (g ⁻¹' {b})) :
    PreconnectedSpace α := by
  refine ⟨fun u v hu hv huv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ => ?_⟩
  by_contra hne
  have hdis : ∀ z, z ∈ u → z ∉ v := fun z hzu hzv => hne ⟨z, mem_univ _, hzu, hzv⟩
  have hf : ∀ b, g ⁻¹' {b} ⊆ u ∨ g ⁻¹' {b} ⊆ v := by
    intro b
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    obtain ⟨p, hp, hpu⟩ := not_subset.mp h1
    obtain ⟨q, hq, hqv⟩ := not_subset.mp h2
    have hcov : g ⁻¹' {b} ⊆ u ∪ v := fun z _ => huv (mem_univ z)
    have hpv : p ∈ v := (hcov hp).resolve_left hpu
    have hqu : q ∈ u := (hcov hq).resolve_right hqv
    obtain ⟨z, -, hzu, hzv⟩ := hfib b u v hu hv hcov ⟨q, hq, hqu⟩ ⟨p, hp, hpv⟩
    exact hdis z hzu hzv
  have hA : IsOpen (g '' u) := hg u hu
  have hB : IsOpen (g '' v) := hg v hv
  have hcov : (univ : Set β) ⊆ g '' u ∪ g '' v := by
    intro b _
    obtain ⟨z, rfl⟩ := hs b
    rcases huv (mem_univ z) with h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr ⟨z, h, rfl⟩
  have hAne : (univ ∩ g '' u).Nonempty := ⟨g x, mem_univ _, x, hxu, rfl⟩
  have hBne : (univ ∩ g '' v).Nonempty := ⟨g y, mem_univ _, y, hyv, rfl⟩
  obtain ⟨b, -, ⟨z, hzu, hzb⟩, ⟨z', hz'v, hz'b⟩⟩ :=
    (isPreconnected_univ (α := β)) _ _ hA hB hcov hAne hBne
  have hzF : z ∈ g ⁻¹' {b} := hzb
  have hz'F : z' ∈ g ⁻¹' {b} := hz'b
  rcases hf b with h | h
  · exact hdis z' (h hz'F) hz'v
  · exact hdis z hzu (h hzF)

theorem isPreconnected_of_isOpenMap_of_preconnected_fiber {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    {O : Set X} (hO : IsOpen O) (hcomp : IsCompact O) {p : X → Y}
    (hp : ContinuousOn p O) (hopen : ∀ U, IsOpen U → U ⊆ O → IsOpen (p '' U))
    {y : Y} (hy : ∃ x ∈ O, p x = y)
    (hF : IsPreconnected {x | x ∈ O ∧ p x = y}) : IsPreconnected O := by
  obtain ⟨x₀, hx₀, -⟩ := hy
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → O ⊆ u ∪ v →
      O ∩ (u ∩ v) = ∅ → {x | x ∈ O ∧ p x = y} ⊆ u → O ⊆ u := by
    intro u v hu hv hcov hdis hFu
    by_contra hOu
    obtain ⟨x, hxO, hxu⟩ := not_subset.mp hOu
    have hxv : x ∈ v := (hcov hxO).resolve_left hxu
    have hAne : (O ∩ v).Nonempty := ⟨x, hxO, hxv⟩
    have hAopen : IsOpen (O ∩ v) := hO.inter hv
    have hAcomp : IsCompact (O ∩ v) := by
      have hdiff : O ∩ v = O \ u := by
        ext z
        constructor
        · rintro ⟨hzO, hzv⟩
          exact ⟨hzO, fun hzu => by
            have hmem : z ∈ O ∩ (u ∩ v) := ⟨hzO, hzu, hzv⟩
            rw [hdis] at hmem
            exact hmem⟩
        · rintro ⟨hzO, hzu⟩
          exact ⟨hzO, (hcov hzO).resolve_left hzu⟩
      rw [hdiff]
      exact hcomp.diff hu
    have himgopen : IsOpen (p '' (O ∩ v)) := hopen (O ∩ v) hAopen inter_subset_left
    have himgclosed : IsClosed (p '' (O ∩ v)) :=
      (hAcomp.image_of_continuousOn (hp.mono inter_subset_left)).isClosed
    have huniv : p '' (O ∩ v) = univ :=
      IsClopen.eq_univ ⟨himgclosed, himgopen⟩ (hAne.image p)
    have hy_not : y ∉ p '' (O ∩ v) := by
      rintro ⟨z, ⟨hzO, hzv⟩, hzy⟩
      have hzu : z ∈ u := hFu ⟨hzO, hzy⟩
      have hmem : z ∈ O ∩ (u ∩ v) := ⟨hzO, hzu, hzv⟩
      rw [hdis] at hmem
      exact hmem
    rw [huniv] at hy_not
    exact hy_not (mem_univ y)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdis
  by_cases hFu : {x | x ∈ O ∧ p x = y} ⊆ u
  · exact Or.inl (key u v hu hv hcov hdis hFu)
  · have hFv : {x | x ∈ O ∧ p x = y} ⊆ v := by
      have hcovF : {x | x ∈ O ∧ p x = y} ⊆ u ∪ v := fun z hz => hcov hz.1
      have hdisF : {x | x ∈ O ∧ p x = y} ∩ (u ∩ v) = ∅ := by
        ext z
        constructor
        · rintro ⟨hzF, hzu, hzv⟩
          have hmem : z ∈ O ∩ (u ∩ v) := ⟨hzF.1, hzu, hzv⟩
          rw [hdis] at hmem
          exact hmem
        · intro hz
          exact hz.elim
      rcases isPreconnected_iff_subset_of_disjoint.mp hF u v hu hv hcovF hdisF with h | h
      · exact absurd h hFu
      · exact h
    exact Or.inr (key v u hv hu (by rwa [Set.union_comm])
      (by rwa [Set.inter_comm v u]) hFv)

end DifferentialGeometry.Topology

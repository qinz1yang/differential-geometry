module

public import DifferentialGeometry.Topology.Ehresmann.ArcEndDefiningFunction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology

section DefiningFunction

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}

theorem exists_end_defining_function_descent
    (P : ProperSmoothSurfaceSubmersion I M ι Bs) {γ : ℝ → H}
    (hγc : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    {T : Set H} (hT : γ '' Icc 0 1 ⊆ T) (hTB : T ⊆ Bs)
    (hiso : ∃ N : Set H, IsOpen N ∧ γ 0 ∈ N ∧ T ∩ N ⊆ γ '' Icc 0 1)
    {E' : Set H} (hE' : IsClosed E') (hyE : γ 0 ∉ E') :
    ∃ (U : Set M) (h : M → ℝ) (a : H → ℝ), IsOpen U ∧ P.toFun ⁻¹' {γ 0} ⊆ U ∧
      U ⊆ P.toFun ⁻¹' Bs ∧
      Disjoint U (P.toFun ⁻¹' E') ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = P.toFun ⁻¹' {γ 0} ∧
      U ∩ P.toFun ⁻¹' T = {x | x ∈ U ∧ h x ≤ 0} ∧
      ContDiff ℝ ∞ a ∧ ∀ x, h x = a (P.toFun x) :=
  exists_end_defining_function_factorization P hγc hinj hT hTB hiso hE' hyE
end DefiningFunction

section ArcEnds

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}

theorem exists_arc_end_tube_descent
    (P : ProperSmoothSurfaceSubmersion I M ι Bs) (D : SmoothCompactOneDomain Bs)
    {y : H} (hy : ∃ k : Fin D.m, y = D.arc k 0 ∨ y = D.arc k 1) {G : Set H} (hG : IsOpen G)
    (hyG : y ∈ G) :
    ∃ (U : Set M) (h : M → ℝ) (a : H → ℝ), IsOpen U ∧ P.toFun ⁻¹' {y} ⊆ U ∧
      U ⊆ P.toFun ⁻¹' (G ∩ Bs) ∧
      Disjoint U (P.toFun ⁻¹' ((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y})) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U ∧ (∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = P.toFun ⁻¹' {y} ∧
      U ∩ P.toFun ⁻¹' D.carrier = {x | x ∈ U ∧ h x ≤ 0} ∧
      ContDiff ℝ ∞ a ∧ ∀ x, h x = a (P.toFun x) := by
  obtain ⟨k, hk⟩ := hy
  have hcarr : ∀ k : Fin D.m, D.arc k '' Icc 0 1 ⊆ D.carrier := fun k z hz => by
    rw [D.carrier_eq]
    exact Or.inl (mem_iUnion.mpr ⟨k, hz⟩)
  have hE : IsClosed (((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y}) ∪ Gᶜ) :=
    (isClosed_otherEnds D y).union hG.isClosed_compl
  have hyE : y ∉ ((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y}) ∪ Gᶜ :=
    fun h => h.elim (fun h => h.2 rfl) (fun h => h hyG)
  have hmain : ∃ (U : Set M) (h : M → ℝ) (a : H → ℝ), IsOpen U ∧ P.toFun ⁻¹' {y} ⊆ U ∧
      U ⊆ P.toFun ⁻¹' Bs ∧
      Disjoint U (P.toFun ⁻¹' (((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y}) ∪ Gᶜ)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U ∧ (∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = P.toFun ⁻¹' {y} ∧
      U ∩ P.toFun ⁻¹' D.carrier = {x | x ∈ U ∧ h x ≤ 0} ∧
      ContDiff ℝ ∞ a ∧ ∀ x, h x = a (P.toFun x) := by
    rcases hk with hk | hk
    · subst hk
      have hy0 : D.arc k 0 ∈ D.arc k '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact exists_end_defining_function_descent P (D.arc_smooth k).continuousOn (D.arc_injOn k)
        (hcarr k) D.subset_base (arc_isolated D k hy0) hE hyE
    · subst hk
      have hy1 : D.arc k 1 ∈ D.arc k '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have hrev : (fun s : ℝ => D.arc k (1 - s)) '' Icc 0 1 = D.arc k '' Icc 0 1 := by
        ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
      have hiso : ∃ N : Set H, IsOpen N ∧ (fun s : ℝ => D.arc k (1 - s)) 0 ∈ N ∧
          D.carrier ∩ N ⊆ (fun s : ℝ => D.arc k (1 - s)) '' Icc 0 1 := by
        obtain ⟨N, hN, hyN, hNs⟩ := arc_isolated D k hy1
        exact ⟨N, hN, by simpa using hyN, by rw [hrev]; exact hNs⟩
      have hcont : ContinuousOn (fun s : ℝ => D.arc k (1 - s)) (Icc 0 1) :=
        (D.arc_smooth k).continuousOn.comp (by fun_prop) (fun s hs =>
          ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hinj : InjOn (fun s : ℝ => D.arc k (1 - s)) (Icc 0 1) := by
        intro s hs t ht hst
        have := D.arc_injOn k ⟨by linarith [hs.2], by linarith [hs.1]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst
        linarith
      have := exists_end_defining_function_descent P hcont hinj
        (T := D.carrier) (by rw [hrev]; exact hcarr k) D.subset_base hiso
        (E' := ((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {D.arc k 1}) ∪ Gᶜ) hE
        (by simpa using hyE)
      simpa using this
  obtain ⟨U, h, a, hUo, hfU, hUB, hUE, hh, hsurj, hlev, hside, ha, hha⟩ := hmain
  refine ⟨U, h, a, hUo, hfU, ?_, ?_, hh, hsurj, hlev, hside, ha, hha⟩
  · intro x hx
    have hxB := hUB hx
    have hxG : P.toFun x ∈ G := by
      by_contra hxG
      exact disjoint_left.mp hUE hx (Or.inr hxG)
    exact ⟨hxG, hxB⟩
  · refine disjoint_left.mpr fun x hx hxe => ?_
    exact disjoint_left.mp hUE hx (Or.inl hxe)
end ArcEnds

end DifferentialGeometry.Topology.Ehresmann

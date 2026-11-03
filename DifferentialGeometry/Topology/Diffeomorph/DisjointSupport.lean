module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

open scoped ContDiff Manifold

namespace Equiv

open _root_.Set in
private theorem image_eq_of_local_transport
    {X ι : Type*} (g : X ≃ X) (e : ι → X ≃ X) {D₀ D₁ : Set X} (W : ι → Set X)
    (hfix : EqOn g id (⋃ i, W i)ᶜ) (heq : ∀ i, EqOn g (e i) (W i))
    (hlocal : ∀ i, ∀ p ∈ W i, e i p ∈ D₁ ↔ p ∈ D₀)
    (hout : ∀ p ∉ ⋃ i, W i, p ∈ D₀ ↔ p ∈ D₁) : g '' D₀ = D₁ := by
  have hmem (p : X) : g p ∈ D₁ ↔ p ∈ D₀ := by
    by_cases hp : p ∈ ⋃ i, W i
    · obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
      rw [heq i hpi]
      exact hlocal i p hpi
    · rw [hfix hp, id_eq]
      exact (hout p hp).symm
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hmem q).mpr hq
  · intro hp
    refine ⟨g.symm p, (hmem (g.symm p)).mp ?_, g.apply_symm_apply p⟩
    simpa only [g.apply_symm_apply] using hp

end Equiv

namespace Diffeomorph

private theorem contMDiff_prod_iff_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × E → E} :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := E)]
  rw [chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff

theorem exists_isotopy_eqOn_of_pairwise_disjoint_support
    {ι E H M : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    (K : ι → Set M) (Φᵢ : ι → ℝ → Diffeomorph I I M M ∞)
    (hH : ∀ i, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => Φᵢ i z.1 z.2))
    (hi : ∀ i, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => (Φᵢ i z.1).symm z.2))
    (hzero : ∀ i, Φᵢ i 0 = Diffeomorph.refl I M ∞)
    (hdisj : Pairwise fun i j => Disjoint (K i) (K j))
    (hfix : ∀ i t, Set.EqOn (Φᵢ i t) id (K i)ᶜ) :
    ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => Φ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => (Φ z.1).symm z.2) ∧
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      (∀ t, Set.EqOn (Φ t) id (⋃ i, K i)ᶜ ∧
        Set.EqOn (Φ t).symm id (⋃ i, K i)ᶜ) ∧
      ∀ i t, Set.EqOn (Φ t) (Φᵢ i t) (K i) ∧
        Set.EqOn (Φ t).symm (Φᵢ i t).symm (K i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => Φ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => (Φ z.1).symm z.2) ∧
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      (∀ t, Set.EqOn (Φ t) id (⋃ i ∈ s, K i)ᶜ) ∧
      ∀ i ∈ s, ∀ t, Set.EqOn (Φ t) (Φᵢ i t) (K i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => Diffeomorph.refl I M ∞,
        contMDiff_snd, contMDiff_snd, rfl, fun _ _ _ => rfl, ?_⟩
      intro i hi
      exact False.elim (Finset.notMem_empty i hi)
    | @insert i s his ih =>
      obtain ⟨G, hG, hGi, hGzero, hGfix, hGeq⟩ := ih
      have hKiS {x : M} (hx : x ∈ K i) : x ∉ ⋃ j ∈ s, K j := by
        intro hxs
        obtain ⟨j, hjs, hxj⟩ := Set.mem_iUnion₂.mp hxs
        have hij : i ≠ j := by
          intro hij
          subst j
          exact his hjs
        exact Set.disjoint_left.mp (hdisj hij) hx hxj
      have hdis (t : ℝ) : Equiv.Perm.Disjoint (Φᵢ i t).toEquiv (G t).toEquiv := by
        intro x
        by_cases hx : x ∈ K i
        · exact Or.inr (hGfix t (hKiS hx))
        · exact Or.inl (hfix i t hx)
      have hcomm (t : ℝ) (x : M) : G t (Φᵢ i t x) = Φᵢ i t (G t x) :=
        congrArg (fun f : Equiv.Perm M => f x) ((hdis t).commute.eq.symm)
      let Φ : ℝ → Diffeomorph I I M M ∞ := fun t => (Φᵢ i t).trans (G t)
      have hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => Φ z.1 z.2) :=
        hG.comp (contMDiff_fst.prodMk (hH i))
      have hΦi : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => (Φ z.1).symm z.2) :=
        (hi i).comp (contMDiff_fst.prodMk hGi)
      refine ⟨Φ, hΦ, hΦi, ?_, ?_, ?_⟩
      · change (Φᵢ i 0).trans (G 0) = Diffeomorph.refl I M ∞
        rw [hzero i, hGzero, Diffeomorph.refl_trans]
      · intro t x hx
        have hxi : x ∉ K i := fun h => hx
          (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self i s, h⟩)
        have hxs : x ∉ ⋃ j ∈ s, K j := by
          intro h
          obtain ⟨j, hjs, hxj⟩ := Set.mem_iUnion₂.mp h
          exact hx (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hjs, hxj⟩)
        change G t (Φᵢ i t x) = x
        rw [hfix i t hxi, id_eq]
        exact hGfix t hxs
      · intro j hjs t x hx
        rcases Finset.mem_insert.mp hjs with hji | hjs
        · subst j
          change G t (Φᵢ i t x) = Φᵢ i t x
          rw [hcomm t x, hGfix t (hKiS hx), id_eq]
        · have hji : j ≠ i := by
            intro hji
            subst j
            exact his hjs
          have hxi : x ∉ K i := fun h =>
            Set.disjoint_left.mp (hdisj hji) hx h
          change G t (Φᵢ i t x) = Φᵢ j t x
          rw [hfix i t hxi, id_eq]
          exact hGeq j hjs t hx
  obtain ⟨Φ, hΦ, hΦi, hΦzero, hΦfix, hΦeq⟩ := aux Finset.univ
  have hfixall (t : ℝ) : Set.EqOn (Φ t) id (⋃ i, K i)ᶜ := by
    intro x hx
    apply hΦfix t
    intro h
    obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp h
    exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  have heqall (i : ι) (t : ℝ) : Set.EqOn (Φ t) (Φᵢ i t) (K i) :=
    hΦeq i (Finset.mem_univ i) t
  refine ⟨Φ, hΦ, hΦi, hΦzero, ?_, ?_⟩
  · intro t
    refine ⟨hfixall t, ?_⟩
    intro x hx
    have h := congrArg (Φ t).symm (hfixall t hx)
    simpa only [Diffeomorph.symm_apply_apply, id_eq] using h.symm
  · intro i t
    refine ⟨heqall i t, ?_⟩
    intro x hx
    have hxi : (Φᵢ i t).symm x ∈ K i := by
      by_contra hn
      have h : x = (Φᵢ i t).symm x := by
        simpa only [Diffeomorph.apply_symm_apply, id_eq] using hfix i t hn
      exact hn (h ▸ hx)
    apply (Φ t).injective
    change Φ t ((Φ t).symm x) = Φ t ((Φᵢ i t).symm x)
    rw [(Φ t).apply_symm_apply]
    exact ((heqall i t hxi).trans ((Φᵢ i t).apply_symm_apply x)).symm

theorem exists_isotopy_of_finite_disjoint_support
    {ι : Type*} {E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ι → Set E) (H : ι → ℝ → (E ≃ₘ[ℝ] E))
    (hH : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × E => H i z.1 z.2))
    (hi : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × E => (H i z.1).symm z.2))
    (hzero : ∀ i, H i 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞)
    (hdisj : Pairwise fun i j => Disjoint (K i) (K j))
    (hfix : ∀ i t, Set.EqOn (H i t) id (K i)ᶜ) :
    ∃ Φ : ℝ → (E ≃ₘ[ℝ] E),
      ContDiff ℝ ∞ (fun z : ℝ × E => Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => (Φ z.1).symm z.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      (∀ t, Set.EqOn (Φ t) id (⋃ i, K i)ᶜ ∧
        Set.EqOn (Φ t).symm id (⋃ i, K i)ᶜ) ∧
      ∀ i t, Set.EqOn (Φ t) (H i t) (K i) ∧
        Set.EqOn (Φ t).symm (H i t).symm (K i) := by
  obtain ⟨Φ, hΦ, hΦi, hΦ0, hfix, heq⟩ :=
    exists_isotopy_eqOn_of_pairwise_disjoint_support (I := 𝓘(ℝ, E)) K H
      (fun i => contMDiff_prod_iff_contDiff.mpr (hH i))
      (fun i => contMDiff_prod_iff_contDiff.mpr (hi i))
      hzero hdisj hfix
  exact ⟨Φ, contMDiff_prod_iff_contDiff.mp hΦ, contMDiff_prod_iff_contDiff.mp hΦi,
    hΦ0, hfix, heq⟩

theorem exists_isotopy_of_finite_disjoint_compact_support
    {ι : Type*} {E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C K : ι → Set E) (H : ι → ℝ → (E ≃ₘ[ℝ] E))
    (hC : ∀ i, IsCompact (C i)) (hCK : ∀ i, C i ⊆ K i)
    (hH : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × E => H i z.1 z.2))
    (hi : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × E => (H i z.1).symm z.2))
    (hzero : ∀ i, H i 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞)
    (hdisj : Pairwise fun i j => Disjoint (K i) (K j))
    (hfix : ∀ i t, Set.EqOn (H i t) id (C i)ᶜ) :
    ∃ Φ : ℝ → (E ≃ₘ[ℝ] E),
      ContDiff ℝ ∞ (fun z : ℝ × E => Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => (Φ z.1).symm z.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ IsCompact (⋃ i, C i) ∧
      (∀ t, Set.EqOn (Φ t) id (⋃ i, C i)ᶜ ∧
        Set.EqOn (Φ t).symm id (⋃ i, C i)ᶜ) ∧
      ∀ i t, Set.EqOn (Φ t) (H i t) (K i) ∧
        Set.EqOn (Φ t).symm (H i t).symm (K i) := by
  classical
  have hfixK (i : ι) (t : ℝ) : Set.EqOn (H i t) id (K i)ᶜ :=
    fun _ hx => hfix i t (fun hc => hx (hCK i hc))
  obtain ⟨Φ, hΦ, hΦi, hΦzero, hΦfix, hΦeq⟩ :=
    exists_isotopy_of_finite_disjoint_support K H hH hi hzero hdisj hfixK
  have hfixC (t : ℝ) : Set.EqOn (Φ t) id (⋃ i, C i)ᶜ := by
    intro x hx
    by_cases hK : x ∈ ⋃ i, K i
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hK
      calc
        Φ t x = H i t x := (hΦeq i t).1 hxi
        _ = x := hfix i t (fun hc => hx (Set.mem_iUnion.mpr ⟨i, hc⟩))
    · exact (hΦfix t).1 hK
  refine ⟨Φ, hΦ, hΦi, hΦzero, isCompact_iUnion hC, ?_, hΦeq⟩
  intro t
  refine ⟨hfixC t, ?_⟩
  intro x hx
  have h := congrArg (Φ t).symm (hfixC t hx)
  simpa only [Diffeomorph.symm_apply_apply, id_eq] using h.symm

open _root_.Set in
theorem exists_isotopy_image_of_finite_local_transport
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D₀ D₁ : Set E} (C W : ι → Set E) (H : ι → ℝ → E ≃ₘ[ℝ] E)
    (hC : ∀ i, IsCompact (C i)) (hCW : ∀ i, C i ⊆ W i)
    (hH : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × E => H i z.1 z.2))
    (hi : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × E => (H i z.1).symm z.2))
    (hzero : ∀ i, H i 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞)
    (hdisj : Pairwise fun i j => Disjoint (W i) (W j))
    (hfix : ∀ i t, EqOn (H i t) id (C i)ᶜ)
    (hlocal : ∀ i, ∀ p ∈ W i, H i 1 p ∈ D₁ ↔ p ∈ D₀)
    (hout : ∀ p ∉ ⋃ i, W i, p ∈ D₀ ↔ p ∈ D₁) :
    ∃ Φ : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun z : ℝ × E => Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => (Φ z.1).symm z.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ IsCompact (⋃ i, C i) ∧
      (∀ t, EqOn (Φ t) id (⋃ i, C i)ᶜ ∧ EqOn (Φ t).symm id (⋃ i, C i)ᶜ) ∧
      (∀ i t, EqOn (Φ t) (H i t) (W i) ∧ EqOn (Φ t).symm (H i t).symm (W i)) ∧
      Φ 1 '' D₀ = D₁ ∧ Φ 1 '' interior D₀ = interior D₁ ∧
      Φ 1 '' frontier D₀ = frontier D₁ := by
  obtain ⟨Φ, hΦ, hΦi, hΦzero, hcompact, hΦfix, hΦeq⟩ :=
    exists_isotopy_of_finite_disjoint_compact_support C W H
      hC hCW hH hi hzero hdisj hfix
  have hCW' : (⋃ i, C i) ⊆ ⋃ i, W i := iUnion_mono hCW
  have himage : Φ 1 '' D₀ = D₁ :=
    Equiv.image_eq_of_local_transport (Φ 1).toEquiv
      (fun i => (H i 1).toEquiv) W
      ((hΦfix 1).1.mono (compl_subset_compl.mpr hCW'))
      (fun i => (hΦeq i 1).1) hlocal hout
  exact ⟨Φ, hΦ, hΦi, hΦzero, hcompact, hΦfix, hΦeq, himage,
    ((Φ 1).toHomeomorph.image_interior D₀).trans (congrArg interior himage),
    ((Φ 1).toHomeomorph.image_frontier D₀).trans (congrArg frontier himage)⟩

end Diffeomorph

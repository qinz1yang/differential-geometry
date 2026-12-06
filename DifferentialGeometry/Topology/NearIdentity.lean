module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Connected.LocallyConnected
import all Mathlib.Topology.Neighborhoods

public section

noncomputable section

namespace DifferentialGeometry

open Filter Set Uniformity UniformSpace
open scoped SetRel Topology

theorem inj_of_uniform_close
    {α : Type*} [UniformSpace α] [CompactSpace α]
    (U : α → Set α) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ V ∈ 𝓤 α, ∀ (f : α → α),
      (∀ x, (x, f x) ∈ V) →
      (∀ z, Set.InjOn f (U z)) → Function.Injective f := by
  obtain ⟨W, hW, hcover⟩ :=
    lebesgue_number_lemma_nhds (K := (Set.univ : Set α))
      isCompact_univ (fun x _ => hU x)
  obtain ⟨V, hV, hVsymm, hVV⟩ := comp_symm_mem_uniformity_sets hW
  refine ⟨V, hV, ?_⟩
  intro f hclose hinj x y hxy
  let : SetRel.IsSymm V := hVsymm
  obtain ⟨z, hz⟩ := hcover x (Set.mem_univ x)
  apply hinj z
  · exact hz (SetRel.mem_ball.mpr (refl_mem_uniformity hW))
  · apply hz
    apply hVV
    refine SetRel.prodMk_mem_comp (hclose y) ?_
    rw [← hxy]
    exact SetRel.symm V (hclose x)
  · exact hxy

theorem surj_of_uniform_close
    {α : Type*} [UniformSpace α] [CompactSpace α]
    [LocallyConnectedSpace α] :
    ∃ V ∈ 𝓤 α, ∀ (f : α → α),
      (∀ x, (x, f x) ∈ V) →
      IsClopen (Set.range f) → Function.Surjective f := by
  have hcomponent : ∀ x : α, connectedComponent x ∈ 𝓝 x := fun x =>
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  obtain ⟨V, hV, hcover⟩ :=
    lebesgue_number_lemma_nhds (K := (Set.univ : Set α))
      isCompact_univ (fun x _ => hcomponent x)
  refine ⟨SetRel.inv V, symm_le_uniformity hV, ?_⟩
  intro f hclose hrange
  rw [← Set.range_eq_univ]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z, hz⟩ := hcover x (Set.mem_univ x)
  have hx : x ∈ connectedComponent z := hz (SetRel.mem_ball.mpr (refl_mem_uniformity hV))
  have hfx : f x ∈ connectedComponent z :=
    hz (SetRel.mem_ball.mpr (SetRel.mem_inv.mp (hclose x)))
  have hsame : connectedComponent z = connectedComponent (f x) :=
    connectedComponent_eq hfx
  have hx' : x ∈ connectedComponent (f x) := hsame ▸ hx
  exact hrange.connectedComponent_subset (Set.mem_range_self x) hx'

theorem bij_of_uniform_close
    {α : Type*} [UniformSpace α] [CompactSpace α]
    [LocallyConnectedSpace α]
    (U : α → Set α) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ V ∈ 𝓤 α, ∀ (f : α → α),
      (∀ x, (x, f x) ∈ V) →
      (∀ z, Set.InjOn f (U z)) →
      IsClopen (Set.range f) → Function.Bijective f := by
  obtain ⟨Vinj, hVinj, hinj⟩ := inj_of_uniform_close U hU
  obtain ⟨Vsurj, hVsurj, hsurj⟩ := surj_of_uniform_close (α := α)
  refine ⟨Vinj ∩ Vsurj, inter_mem hVinj hVsurj, ?_⟩
  intro f hclose hlocal hrange
  have hclose_inj : ∀ x, (x, f x) ∈ Vinj := fun x =>
    Set.mem_of_mem_inter_left (hclose x)
  have hclose_surj : ∀ x, (x, f x) ∈ Vsurj := fun x =>
    Set.mem_of_mem_inter_right (hclose x)
  exact ⟨hinj f hclose_inj hlocal, hsurj f hclose_surj hrange⟩

theorem eventually_bijective
    {α ι : Type*} [UniformSpace α] [CompactSpace α]
    [LocallyConnectedSpace α]
    {l : Filter ι} (F : ι → α → α)
    (U : α → Set α) (hU : ∀ x, U x ∈ 𝓝 x)
    (hconv : TendstoUniformly F id l)
    (hlocal : ∀ᶠ i in l, ∀ z, Set.InjOn (F i) (U z))
    (hrange : ∀ᶠ i in l, IsClopen (Set.range (F i))) :
    ∀ᶠ i in l, Function.Bijective (F i) := by
  obtain ⟨V, hV, hbij⟩ := bij_of_uniform_close U hU
  filter_upwards [hconv V hV, hlocal, hrange] with i hclose hlocal_i hrange_i
  apply hbij (F i)
  · intro x
    exact hclose x
  · exact hlocal_i
  · exact hrange_i

theorem localDiff_clopen
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [T2Space M]
    {n : WithTop ℕ∞} {f : M → M}
    (hf : IsLocalDiffeomorph I I n f) : IsClopen (Set.range f) :=
  ⟨(isCompact_range hf.isLocalHomeomorph.continuous).isClosed,
    hf.isOpen_range⟩

open scoped Manifold ContDiff

theorem eventually_bijective_of_local_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [UniformSpace M] [ChartedSpace H M]
    [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
    {ι : Type*} {F : ι → M → M} {l : Filter ι}
    (U : M → Set M) (hU : ∀ x, U x ∈ nhds x)
    (hconv : TendstoUniformly F id l)
    (hinj : ∀ᶠ i in l, ∀ z, Set.InjOn (F i) (U z))
    (hdiff : ∀ᶠ i in l, IsLocalDiffeomorph I I ∞ (F i)) :
    ∀ᶠ i in l, Function.Bijective (F i) := by
  have hrange : ∀ᶠ i in l, IsClopen (Set.range (F i)) :=
    hdiff.mono fun _ hi ↦ localDiff_clopen I hi
  exact eventually_bijective F U hU hconv hinj hrange

theorem eventually_exists_diffeomorph_of_local_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [UniformSpace M] [ChartedSpace H M]
    [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
    {ι : Type*} {F : ι → M → M} {l : Filter ι}
    (U : M → Set M) (hU : ∀ x, U x ∈ nhds x)
    (hconv : TendstoUniformly F id l)
    (hinj : ∀ᶠ i in l, ∀ z, Set.InjOn (F i) (U z))
    (hdiff : ∀ᶠ i in l, IsLocalDiffeomorph I I ∞ (F i)) :
    ∀ᶠ i in l, ∃ Φ : M ≃ₘ⟮I, I⟯ M, (Φ : M → M) = F i := by
  filter_upwards [hdiff,
    eventually_bijective_of_local_diffeomorph I U hU hconv hinj hdiff] with i hlocal hbij
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective hlocal hbij, rfl⟩

end DifferentialGeometry

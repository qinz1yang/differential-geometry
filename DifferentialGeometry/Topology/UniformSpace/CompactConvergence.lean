module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem tendstoUniformlyOn_of_continuousOn_prod
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [UniformSpace Y]
    {K : Set X} (hK : IsCompact K) {f : P → X → Y}
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ K)) (p : P) :
    TendstoUniformlyOn f (f p) (𝓝 p) K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : P → C(K, Y) := fun q =>
    ⟨fun x => f q x, hf.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun x => ⟨mem_univ q, x.2⟩)⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hf.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun q => ⟨mem_univ q.1, q.2.2⟩)
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp (hF.tendsto p))

theorem continuousOn_of_tendstoUniformlyOn_compact
    {P X Y Z : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [UniformSpace Z] [WeaklyLocallyCompactSpace X] {S : Set P} {J : Set Y}
    {f : P → X × Y → Z}
    (hcont : ∀ p ∈ S, ContinuousOn (f p) (univ ×ˢ J))
    (hlim : ∀ p ∈ S, ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn f (f p) (𝓝[S] p) (K ×ˢ J)) :
    ContinuousOn (fun q : P × X × Y => f q.1 q.2) (S ×ˢ univ ×ˢ J) := by
  rintro ⟨p, x, t⟩ ⟨hp, _, ht⟩
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hsame : 𝓝[K ×ˢ J] (x, t) = 𝓝[univ ×ˢ J] (x, t) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq, nhdsWithin_univ,
      nhdsWithin_eq_nhds.mpr hxK]
  change Tendsto _ (𝓝[S ×ˢ univ ×ˢ J] (p, x, t)) _
  rw [nhdsWithin_prod_eq]
  have hunif : TendstoUniformlyOn (fun q : P × X × Y => f q.1) (f p)
      (𝓝[S] p ×ˢ 𝓝[univ ×ˢ J] (x, t)) (K ×ˢ J) := by
    intro u hu
    exact tendsto_fst.eventually (hlim p hp K hK u hu)
  apply hunif.tendsto_comp
    ((hcont p hp).mono (prod_mono (subset_univ _) Subset.rfl) (x, t)
      ⟨mem_of_mem_nhds hxK, ht⟩)
  rw [hsame]
  exact tendsto_snd

end DifferentialGeometry.Topology

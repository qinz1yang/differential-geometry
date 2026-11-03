module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Topology.Embedding.OpenStrip

@[expose] public section

open Set Filter Topology

namespace DifferentialGeometry.Topology.Compactness

theorem exists_isOpen_injOn_of_isCompact_of_locallyInjOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {N K : Set X} (hN : IsOpen N)
    (hf : ContinuousOn f N) (hK : IsCompact K) (hKN : K ⊆ N) (hinj : InjOn f K)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ N', IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧ InjOn f N' := by
  let O : Set (X × X) := {z | ∀ᶠ w in 𝓝 z, f w.1 = f w.2 → w.1 = w.2}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hKO : K ×ˢ K ⊆ O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨U, hU, hinjU⟩ := hloc x hx
      change ∀ᶠ w in 𝓝 (x, x), f w.1 = f w.2 → w.1 = w.2
      filter_upwards [prod_mem_nhds hU hU] with w hw heq using hinjU hw.1 hw.2 heq
    · have hne : f x ≠ f y := fun h => hxy (hinj hx hy h)
      have hcx : ContinuousAt f x := hf.continuousAt (hN.mem_nhds (hKN hx))
      have hcy : ContinuousAt f y := hf.continuousAt (hN.mem_nhds (hKN hy))
      have h1 : Tendsto (fun w : X × X => f w.1) (𝓝 (x, y)) (𝓝 (f x)) :=
        (hcx.comp continuousAt_fst).tendsto
      have h2 : Tendsto (fun w : X × X => f w.2) (𝓝 (x, y)) (𝓝 (f y)) :=
        (hcy.comp continuousAt_snd).tendsto
      have hopen : IsOpen {p : Y × Y | p.1 ≠ p.2} :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      change ∀ᶠ w in 𝓝 (x, y), f w.1 = f w.2 → w.1 = w.2
      filter_upwards [(h1.prodMk_nhds h2) (hopen.mem_nhds hne)] with w hw heq
      exact absurd heq hw
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK hO hKO
  refine ⟨u ∩ v ∩ N, (hu.inter hv).inter hN, fun x hx => ⟨⟨hKu hx, hKv hx⟩, hKN hx⟩,
    inter_subset_right, fun x hx y hy hxy => ?_⟩
  have hmem : (x, y) ∈ O := huv ⟨hx.1.1, hy.1.2⟩
  exact hmem.self_of_nhds hxy

theorem exists_isClosedEmbedding_on_Icc
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [T2Space Z]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X × Icc (0 : ℝ) ρ → Z}
    (hf : Continuous f)
    (hzero : Function.Injective (fun x ↦ f (x, ⟨0, le_rfl, hρ.le⟩)))
    (hlocal : ∀ x, ∃ U ∈ 𝓝 (x, (⟨0, le_rfl, hρ.le⟩ : Icc (0 : ℝ) ρ)), InjOn f U) :
    ∃ ε > 0, ∃ hερ : ε < ρ,
      IsClosedEmbedding (fun z : X × Icc (0 : ℝ) ε ↦
        f (z.1, ⟨z.2.1, z.2.2.1, z.2.2.2.trans hερ.le⟩)) := by
  obtain ⟨ε, hε, hερ, hemb⟩ :=
    DifferentialGeometry.Topology.exists_isClosedEmbedding_prod_Icc hρ hf hzero hlocal
  exact ⟨ε, hε, hερ, hemb⟩

end DifferentialGeometry.Topology.Compactness

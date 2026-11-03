module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.UniformSpace.Separation
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter Set
open scoped Topology Pointwise

namespace TendstoUniformlyOn

variable {X Y ι : Type*} [UniformSpace Y]
  {F : ι → X → Y} {f : X → Y} {l : Filter ι} {K : Set X} {y : Y}

theorem mem_closure_image
    (hF : TendstoUniformlyOn F f l K)
    (hy : ∃ᶠ i in l, y ∈ F i '' K) : y ∈ closure (f '' K) := by
  apply UniformSpace.mem_closure_iff_symm_ball.mpr
  intro V hV hsymm
  obtain ⟨i, ⟨x, hx, hxy⟩, hi⟩ := (hy.and_eventually (hF V hV)).exists
  refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
  change (y, f x) ∈ V
  rw [← hxy]
  exact hsymm.symm _ _ (hi x hx)

theorem mem_image_of_isClosed_image
    (hF : TendstoUniformlyOn F f l K) (hK : IsClosed (f '' K))
    (hy : ∃ᶠ i in l, y ∈ F i '' K) : y ∈ f '' K := by
  rw [← hK.closure_eq]
  exact hF.mem_closure_image hy

end TendstoUniformlyOn

theorem surjective_of_tendstoUniformlyOn_of_compact_preimages
    {X Y ι : Type*} [TopologicalSpace X] [UniformSpace Y] [T0Space Y]
    {F : ι → X → Y} {f : X → Y} {l : Filter ι}
    (hf : Continuous f)
    (hF : ∀ K : Set X, IsCompact K → TendstoUniformlyOn F f l K)
    (hpre : ∀ y : Y, ∃ K : Set X, IsCompact K ∧ ∃ᶠ i in l, y ∈ F i '' K) :
    Function.Surjective f := by
  intro y
  obtain ⟨K, hK, hy⟩ := hpre y
  obtain ⟨x, _, hxy⟩ :=
    (hF K hK).mem_image_of_isClosed_image (hK.image hf).isClosed hy
  exact ⟨x, hxy⟩

namespace DifferentialGeometry.Topology

theorem exists_pos_forall_smul_prod_image_subset_of_isCompact
    {E M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace Z] [CompactSpace Z]
    {K A : Set E} (hK : IsCompact K)
    (hstar : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • K ⊆ K)
    (hA : A ⊆ K) (h0A : 0 ∈ A)
    {f : E × Z → M} (hf : ContinuousOn f (K ×ˢ (Set.univ : Set Z)))
    {S L : Set M} (hS : f '' (K ×ˢ (Set.univ : Set Z)) ⊆ S)
    (hL : L ∈ 𝓝ˢ[S] (f '' (A ×ˢ (Set.univ : Set Z)))) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε,
      f '' ((t • K) ×ˢ (Set.univ : Set Z)) ⊆ L := by
  classical
  obtain ⟨O, hO, hTO, hOS⟩ := mem_nhdsSetWithin.mp hL
  have hpre : f ⁻¹' O ∈ 𝓝ˢ[K ×ˢ (Set.univ : Set Z)]
      ((K ×ˢ (Set.univ : Set Z)) ∩ f ⁻¹' (f '' (A ×ˢ (Set.univ : Set Z)))) :=
    hf.preimage_mem_nhdsSetWithin_of_mem_nhdsSet (hO.mem_nhdsSet.mpr hTO)
  obtain ⟨W, hWopen, hKW, hWsub⟩ := mem_nhdsSetWithin.mp hpre
  have h0W : ({0} : Set E) ×ˢ (Set.univ : Set Z) ⊆ W := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    have hmemA : (0, z) ∈ A ×ˢ (Set.univ : Set Z) := ⟨h0A, hz⟩
    exact hKW ⟨⟨hA h0A, hz⟩, mem_image_of_mem f hmemA⟩
  obtain ⟨U, V, hUo, hVo, h0U, hVuniv, hUVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hWopen h0W
  have hUuniv : U ∈ 𝓝 (0 : E) := hUo.mem_nhds (h0U (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hUuniv
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hK.isBounded
  let R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let ε : ℝ := min 1 (δ / (2 * R'))
  have hεpos : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left 1 (δ / (2 * R'))
  refine ⟨ε, hεpos, hε1, ?_⟩
  intro t ht
  rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
  obtain ⟨y, hyK, rfl⟩ := mem_smul_set.mp hx
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hε1⟩
  have htyK : t • y ∈ K := hstar t ht1 (mem_smul_set.mpr ⟨y, hyK, rfl⟩)
  have hyR : ‖y‖ ≤ R' := by
    have hy : ‖y‖ ≤ R := by
      simpa using hR hyK
    exact hy.trans (le_max_left R 1)
  have htle : t ≤ δ / (2 * R') := ht.2.trans (min_le_right 1 (δ / (2 * R')))
  have hnorm : ‖t • y‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have h1 : t * ‖y‖ ≤ t * R' := mul_le_mul_of_nonneg_left hyR ht.1
    have h2 : t * R' ≤ δ / 2 := by
      have h3 := mul_le_mul_of_nonneg_right htle (le_of_lt hR'pos)
      calc
        t * R' ≤ (δ / (2 * R')) * R' := h3
        _ = δ / 2 := by field_simp
    exact lt_of_le_of_lt (h1.trans h2) (half_lt_self hδ)
  have htyU : t • y ∈ U := hball (mem_ball_zero_iff.mpr hnorm)
  have htyzW : (t • y, z) ∈ W := hUVW ⟨htyU, hVuniv (mem_univ z)⟩
  exact hOS ⟨hWsub ⟨htyzW, ⟨htyK, mem_univ z⟩⟩,
    hS (mem_image_of_mem f ⟨htyK, mem_univ z⟩)⟩

theorem exists_pos_forall_smul_image_subset_of_isCompact
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {K A : Set E} (hK : IsCompact K)
    (hstar : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • K ⊆ K)
    (hA : A ⊆ K) (h0A : 0 ∈ A)
    {f : E → M} (hf : ContinuousOn f K)
    {S L : Set M} (hS : f '' K ⊆ S) (hL : L ∈ 𝓝ˢ[S] (f '' A)) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, f '' (t • K) ⊆ L := by
  have hf' : ContinuousOn (fun p : E × Unit => f p.1) (K ×ˢ (Set.univ : Set Unit)) :=
    hf.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hS' : (fun p : E × Unit => f p.1) '' (K ×ˢ (Set.univ : Set Unit)) ⊆ S := by
    rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    exact hS (mem_image_of_mem f hx)
  have himg : (fun p : E × Unit => f p.1) '' (A ×ˢ (Set.univ : Set Unit)) = f '' A := by
    ext y
    constructor
    · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      exact mem_image_of_mem f hx
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, Unit.unit), ⟨hx, mem_univ _⟩, rfl⟩
  have hL' : L ∈ 𝓝ˢ[S] ((fun p : E × Unit => f p.1) '' (A ×ˢ (Set.univ : Set Unit))) := by
    rw [himg]
    exact hL
  obtain ⟨ε, hε, hε1, hεL⟩ :=
    exists_pos_forall_smul_prod_image_subset_of_isCompact (Z := Unit) hK hstar hA h0A
      (f := fun p : E × Unit => f p.1) hf' hS' hL' 
  refine ⟨ε, hε, hε1, ?_⟩
  intro t ht
  rintro z ⟨x, hx, rfl⟩
  exact hεL t ht ⟨(x, Unit.unit), ⟨hx, mem_univ _⟩, rfl⟩

end DifferentialGeometry.Topology

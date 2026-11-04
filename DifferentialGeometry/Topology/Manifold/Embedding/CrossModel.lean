module

public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Topology.Embedding.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

section LocalDiffeomorph

variable {n : ℕ} [NeZero n]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold I ∞ M] [IsManifold (𝓡∂ n) ∞ N]

theorem isImmersionAtOfComplement_comp_localDiffeomorph_toHalfSpace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s₀ : E) (hs₀ : s₀ ≠ 0) (hs₀I : ∀ v, v + s₀ ∈ range I ↔ v ∈ range I)
    {f : M → N₀} {g : N₀ → N} {x : M}
    (hf : IsImmersionAtOfComplement F I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f x)
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ g (f x)) :
    IsImmersionAtOfComplement F I (𝓡∂ n) ∞ (g ∘ f) x := by
  classical
  obtain ⟨Φ, hΦx, hΦeq⟩ := hg
  obtain ⟨s, hs, hsopen, hxs⟩ := mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦx))
  let φ := hf.domChart.restr s
  have hφsource : φ.source = hf.domChart.source ∩ s :=
    hf.domChart.restr_source' s hsopen
  have hxφ : x ∈ φ.source := by
    rw [hφsource]
    exact ⟨hf.mem_domChart_source, hxs⟩
  let β := Φ.symm.trans (chartPartialDiffeomorph hf.codChart hf.codChart_mem_maximalAtlas)
  have htarget : (φ.extend I).target ⊆ (hf.domChart.extend I).target := by
    intro y hy
    rw [OpenPartialHomeomorph.extend_target] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  refine isImmersionAtOfComplement_halfSpace_of_affine s₀ hs₀ hs₀I φ
    (restr_mem_maximalAtlas (contDiffGroupoid ∞ I) hf.domChart_mem_maximalAtlas hsopen) hxφ β
    ?_ hf.equiv 0 ?_
  · intro y hy
    rw [hφsource] at hy
    have hyΦ : f y ∈ Φ.source := hs hy.2
    change g (f y) ∈ β.source
    rw [hΦeq hyΦ]
    refine ⟨Φ.map_source hyΦ, ?_⟩
    change Φ.symm (Φ (f y)) ∈ hf.codChart.source
    have hcancel : Φ.symm (Φ (f y)) = f y := Φ.left_inv hyΦ
    rw [hcancel]
    exact hf.source_subset_preimage_source hy.1
  · intro u hu
    have huφ := (φ.extend I).map_target hu
    rw [OpenPartialHomeomorph.extend_source, hφsource] at huφ
    have huΦ : f ((φ.extend I).symm u) ∈ Φ.source := hs huφ.2
    change hf.codChart (Φ.symm (g (f ((φ.extend I).symm u)))) = hf.equiv (u, 0) + 0
    have hcancel : Φ.symm (Φ (f ((φ.extend I).symm u))) = f ((φ.extend I).symm u) :=
      Φ.left_inv huΦ
    rw [hΦeq huΦ, hcancel, add_zero]
    exact hf.writtenInCharts (htarget hu)

theorem isImmersion_comp_localDiffeomorph_toHalfSpace
    (s₀ : E) (hs₀ : s₀ ≠ 0) (hs₀I : ∀ v, v + s₀ ∈ range I ↔ v ∈ range I)
    {f : M → N₀} {g : N₀ → N} (hf : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (hg : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ g) :
    IsImmersion I (𝓡∂ n) ∞ (g ∘ f) := by
  obtain ⟨F, hFg, hFs, hF⟩ := hf
  let _ := hFg
  let _ := hFs
  exact IsImmersionOfComplement.isImmersion (F := F) (fun x =>
    isImmersionAtOfComplement_comp_localDiffeomorph_toHalfSpace s₀ hs₀ hs₀I (hF x)
      (hg (f x)))

theorem IsSmoothEmbedding.comp_local_diffeomorph_to_half_space
    (s₀ : E) (hs₀ : s₀ ≠ 0) (hs₀I : ∀ v, v + s₀ ∈ range I ↔ v ∈ range I)
    {f : M → N₀} {g : N₀ → N} (hf : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (hg : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ g)
    (hge : IsEmbedding g) :
    IsSmoothEmbedding I (𝓡∂ n) ∞ (g ∘ f) :=
  ⟨isImmersion_comp_localDiffeomorph_toHalfSpace s₀ hs₀ hs₀I hf.isImmersion hg,
    hge.comp hf.isEmbedding⟩

end LocalDiffeomorph

section Boundaryless

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G G' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace G'] {J' : ModelWithCorners ℝ F G'} [J'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' ∞ N']

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem IsSmoothEmbedding.comp_local_diffeomorph_to_boundaryless
    {f : M → N} {g : N → N'} (hf : IsSmoothEmbedding I J ∞ f)
    (hg : IsLocalDiffeomorph J J' ∞ g) (hge : IsEmbedding g) :
    IsSmoothEmbedding I J' ∞ (g ∘ f) :=
  ⟨hf.isImmersion.isLocalDiffeomorphOn_comp_of_boundaryless (fun x => hg x.1),
    hge.comp hf.isEmbedding⟩

end Boundaryless

end DifferentialGeometry.Topology.Manifold

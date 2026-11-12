module

public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
public import DifferentialGeometry.Topology.Manifold.OneManifold.CircleClassification
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
public import DifferentialGeometry.Topology.Manifold.SubmersionFiber

@[expose] public section

set_option autoImplicit false

open Set Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold.OneManifold

theorem nonempty_diffeomorph_circle {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] [CompactSpace C]
    [ConnectedSpace C] [T2Space C] :
    Nonempty (C ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) := by
  obtain ⟨e⟩ := nonempty_circle_diffeomorph_of_finrank_eq_one (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1)) C (𝓡 1) (by simp)
  exact ⟨e.symm⟩

section Components

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] [IsManifold J ∞ M] [T2Space M] [CompactSpace M]

theorem exists_circle_embedding_connectedComponent' (hdim : Module.finrank ℝ E = 1) (x : M) :
    ∃ γ : Circle → M, IsSmoothEmbedding (𝓡 1) J ∞ γ ∧ range γ = connectedComponent x := by
  let : LocallyConnectedSpace H := J.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : CompactSpace U := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨D⟩ := nonempty_circle_diffeomorph_of_finrank_eq_one E H U J hdim
  have hD := isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
    D.isLocalDiffeomorph D.injective
  refine ⟨Subtype.val ∘ D, (IsSmoothEmbedding.of_opens U).comp hD (by simp), ?_⟩
  have hsurj : range (D : Circle → U) = univ := D.surjective.range_eq
  rw [range_comp, hsurj, image_univ, Subtype.range_coe_subtype]
  rfl

theorem finite_connectedComponents_and_exists_circle_embedding
    (hdim : Module.finrank ℝ E = 1) :
    Finite (ConnectedComponents M) ∧
      ∀ x : M, ∃ γ : Circle → M, IsSmoothEmbedding (𝓡 1) J ∞ γ ∧
        range γ = connectedComponent x := by
  let : LocallyConnectedSpace H := J.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  exact ⟨inferInstance, exists_circle_embedding_connectedComponent' hdim⟩

end Components

section RegularFiber

variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem nonempty_circle_diffeomorph_regularFiber [T2Space M]
    (f : M → N) (y : N) (hf : ContMDiff I J ∞ f)
    (hreg : ∀ x, f x = y → Function.Surjective (mfderiv I J f x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hcpt : IsCompact {x | f x = y}) (hconn : IsConnected {x | f x = y}) :
    letI := regularFiberChartedSpace f y hf hreg
    Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯
      {x : M // f x = y}) := by
  let := regularFiberChartedSpace f y hf hreg
  have := regularFiberIsManifold f y hf hreg
  have : CompactSpace {x : M // f x = y} := isCompact_iff_compactSpace.mp hcpt
  have : ConnectedSpace {x : M // f x = y} := isConnected_iff_connectedSpace.mp hconn
  exact nonempty_circle_diffeomorph_of_finrank_eq_one _ _ _
    𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) (by simp; omega)

end RegularFiber

section ConnectedRegularFiber

open Function _root_.Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HN : Type} [TopologicalSpace HN] {I : ModelWithCorners ℝ E HN} [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold I ∞ N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N]

omit [SecondCountableTopology N] in
theorem exists_circle_embedding_of_connected_regularFiber {k : ℕ}
    (hdimE : Module.finrank ℝ E = k + 1)
    (g : N → EuclideanSpace ℝ (Fin k)) (hg : ContMDiff I (𝓡 k) ∞ g)
    (R : Set N) (hR : IsOpen R) (b₀ : EuclideanSpace ℝ (Fin k))
    (hreg : ∀ x ∈ R, g x = b₀ → Surjective (mfderiv I (𝓡 k) g x))
    (hcpt : IsCompact (R ∩ g ⁻¹' {b₀})) (hconn : IsConnected (R ∩ g ⁻¹' {b₀})) :
    ∃ ψ : Circle → N, IsSmoothEmbedding (𝓡 1) I ∞ ψ ∧ range ψ = R ∩ g ⁻¹' {b₀} := by
  classical
  let V : TopologicalSpace.Opens N := ⟨R, hR⟩
  have : LocallyCompactSpace V := hR.locallyCompactSpace
  let gV : V → EuclideanSpace ℝ (Fin k) := fun x => g x
  have hgV : ContMDiff I (𝓡 k) ∞ gV :=
    hg.comp (contMDiff_subtype_val (I := I) (U := V))
  have hregV : ∀ x, gV x = b₀ → Surjective (mfderiv I (𝓡 k) gV x) := by
    intro x hx
    have h := DifferentialGeometry.mfderiv_restrict_open (I := I) (J := 𝓡 k) g V x
    change Surjective (mfderiv I (𝓡 k) (fun z : V => g z) x)
    rw [h]
    exact hreg x.1 x.2 hx
  have himg : Subtype.val '' {x : V | gV x = b₀} = R ∩ g ⁻¹' {b₀} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hcptV : IsCompact {x : V | gV x = b₀} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
    exact hcpt
  have hconnV : IsConnected {x : V | gV x = b₀} := by
    have h2 : IsPreconnected (Subtype.val '' {x : V | gV x = b₀}) := by
      rw [himg]
      exact hconn.isPreconnected
    have h1 : IsPreconnected {x : V | gV x = b₀} :=
      Topology.IsEmbedding.subtypeVal.toIsInducing.isPreconnected_image.mp h2
    obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨⟨⟨p, hp.1⟩, hp.2⟩, h1⟩
  obtain ⟨e⟩ := nonempty_circle_diffeomorph_regularFiber gV b₀ hgV hregV
    (by rw [finrank_euclideanSpace_fin]; exact hdimE) hcptV hconnV
  let _ := regularFiberChartedSpace gV b₀ hgV hregV
  have := regularFiberIsManifold gV b₀ hgV hregV
  have : Nonempty (Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩⟩
  have hincl : IsSmoothEmbedding
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℝ) I ∞
      (Subtype.val ∘ Subtype.val : {x : V // gV x = b₀} → N) := by
    have h1 : IsSmoothEmbedding
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℝ) I ∞
        (Subtype.val : {x : V // gV x = b₀} → V) :=
      isSmoothEmbedding_of_injective_mfderiv_of_interior (by simp)
        (contMDiff_regularFiberInclusion gV b₀ hgV hregV) IsEmbedding.subtypeVal
        (mfderiv_regularFiberInclusion_injective gV b₀ hgV hregV)
        (fun _ => BoundarylessManifold.isInteriorPoint)
    exact (IsSmoothEmbedding.of_opens V).comp h1 (by simp)
  have he : IsSmoothEmbedding (𝓡 1)
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℝ) ∞ e :=
    isSmoothEmbedding_of_isLocalDiffeomorph_of_injective e.isLocalDiffeomorph e.injective
  refine ⟨(Subtype.val ∘ Subtype.val : {x : V // gV x = b₀} → N) ∘ e, hincl.comp he (by simp), ?_⟩
  have hsurj : range (e : Circle → {x : V // gV x = b₀}) = univ := e.surjective.range_eq
  rw [range_comp, hsurj, image_univ]
  ext x
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨hxR, hxg⟩
    exact ⟨⟨⟨x, hxR⟩, hxg⟩, rfl⟩

end ConnectedRegularFiber

end DifferentialGeometry.Topology.Manifold.OneManifold

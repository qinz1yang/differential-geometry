module

public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.Embedding.Factor
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
public import DifferentialGeometry.Topology.Manifold.PartialAtlas
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import all Mathlib.Geometry.Manifold.Immersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold TopologicalSpace Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private theorem isSmoothEmbedding_restrict_open
    {E H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I J : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N]
    [I.Boundaryless] [J.Boundaryless]
    (f : M → N) (U V : Opens M) (hVU : V ≤ U)
    (hf : IsSmoothEmbedding I J ∞ (fun x : U => f x)) :
    IsSmoothEmbedding I J ∞ (fun x : V => f x) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let i : V → U := fun x => ⟨x, hVU x.2⟩
  have hi : ContMDiff I I ∞ i := by
    have : i = Set.inclusion hVU := rfl
    rw [this]
    exact contMDiff_inclusion hVU
  have hval : IsSmoothEmbedding I I ∞ (Subtype.val ∘ (id : V → V)) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen I I V id
      IsSmoothEmbedding.id
  have hiemb : IsSmoothEmbedding I I ∞ i :=
    IsSmoothEmbedding.of_comp (g := (Subtype.val : U → M)) (f := i) hval hn hi
      contMDiff_subtype_val
  exact (IsSmoothEmbedding.comp (g := fun x : U => f x) (f := i) hf hiemb hn :)

theorem isSmoothEmbedding_comp_invFunOn
    {E H M M' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I J K : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold J ∞ M'] [Nonempty M']
    [TopologicalSpace N] [ChartedSpace H N]
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (f : M → N) (phi : M' → N) (U V : Opens M) (U' : Opens M') (hVU : V ≤ U)
    (hf : IsSmoothEmbedding I K ∞ (fun x : U => f x))
    (hphi : IsSmoothEmbedding J K ∞ (fun x : U' => phi x))
    (hmem : ∀ p ∈ V, f p ∈ phi '' (U' : Set M'))
    (hsm : ContMDiffOn I J ∞
      (fun p : M => Function.invFunOn phi (U' : Set M') (f p)) (V : Set M)) :
    IsSmoothEmbedding I J ∞
      (fun p : V => Function.invFunOn phi (U' : Set M') (f p)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let F' : V → U' := fun x =>
    ⟨Function.invFunOn phi (U' : Set M') (f x), Function.invFunOn_mem (hmem x x.2)⟩
  have hval : ContMDiff I J ∞ (fun x : V => (F' x : M')) :=
    hsm.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hF' : ContMDiff I J ∞ F' := (ContMDiff.subtypeVal_comp_iff U' F').mp hval
  have hcomp : ((fun x : U' => phi x) ∘ F') = fun x : V => f x := by
    funext x
    exact Function.invFunOn_eq (hmem x x.2)
  have hfV : IsSmoothEmbedding I K ∞ (fun x : V => f x) :=
    isSmoothEmbedding_restrict_open f U V hVU hf
  have hF'emb : IsSmoothEmbedding I J ∞ F' :=
    IsSmoothEmbedding.of_comp (g := fun x : U' => phi x) (f := F')
      (by rw [hcomp]; exact hfV) hn hF' hphi.contMDiff
  have hvalemb : IsSmoothEmbedding J J ∞ (Subtype.val ∘ (id : U' → U')) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen J J U' id
      IsSmoothEmbedding.id
  exact (IsSmoothEmbedding.comp (g := Subtype.val ∘ (id : U' → U')) (f := F') hvalemb
    hF'emb hn :)


theorem isSmoothEmbedding_of_fderiv_inj {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {σ : E → F} (hs : ContDiff ℝ ∞ σ) (he : IsEmbedding σ)
    (hi : ∀ x, Injective (fderiv ℝ σ x)) : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ σ :=
  ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp)
    hs.contMDiff (fun x => by
      have : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) σ x =
          (NormedSpace.fromTangentSpace (σ x)).symm.toContinuousLinearMap ∘L
            (fderiv ℝ σ x) ∘L (NormedSpace.fromTangentSpace x).toContinuousLinearMap :=
        mfderiv_eq_fderiv
      rw [this]
      exact (NormedSpace.fromTangentSpace (σ x)).symm.injective.comp
        ((hi x).comp (NormedSpace.fromTangentSpace x).injective)), he⟩

theorem mfderiv_surjective_of_isSmoothEmbedding
    {EM HM M EF HF F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
    {φ : EuclideanSpace ℝ (Fin 1) × F → M}
    (hφ : IsSmoothEmbedding ((𝓡 1).prod IF) IM ∞ φ)
    (hdim : Module.finrank ℝ EM = 1 + Module.finrank ℝ EF) (q : EuclideanSpace ℝ (Fin 1) × F) :
    Surjective (mfderiv ((𝓡 1).prod IF) IM φ q) := by
  have hinj : Injective (mfderiv ((𝓡 1).prod IF) IM φ q) :=
    hφ.isImmersion.mfderiv_injective (by simp) q
  have : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod IF) q) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × EF))
  have : FiniteDimensional ℝ (TangentSpace IM (φ q)) := inferInstanceAs (FiniteDimensional ℝ EM)
  have hfin : Module.finrank ℝ (TangentSpace ((𝓡 1).prod IF) q) =
      Module.finrank ℝ (TangentSpace IM (φ q)) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EF) = Module.finrank ℝ EM
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hdim]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (mfderiv ((𝓡 1).prod IF) IM φ q).toLinearMap)).mp hinj

theorem isSmoothEmbedding_codRestrict_opens {E F H G M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace G] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace G N] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [IsManifold J ∞ N] {f : M → N} (hf : IsSmoothEmbedding I J ∞ f)
    (U : TopologicalSpace.Opens N) (hU : ∀ x, f x ∈ U) :
    IsSmoothEmbedding I J ∞ (fun x => (⟨f x, hU x⟩ : U)) := by
  refine ⟨?_, hf.isEmbedding.codRestrict _ hU⟩
  obtain ⟨C, hC, hC', hImm⟩ := hf.isImmersion
  refine ⟨C, hC, hC', fun x => ?_⟩
  let h := hImm x
  have hne : Nonempty U := ⟨⟨f x, hU x⟩⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((hf.isEmbedding.continuous.subtype_mk hU).continuousAt) h.equiv h.domChart
    (h.codChart.subtypeRestr hne) h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas ?_ ?_
  · rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact h.mem_codChart_source
  · exact subtypeRestr_mem_maximalAtlas_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hne
  · intro z hz
    exact h.writtenInCharts hz

theorem isOpen_image_of_isSmoothEmbedding_opens
    {E F H H' M X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace X] [ChartedSpace H' X]
    [I.Boundaryless] [J.Boundaryless]
    (U : Opens M) (f : M → X) (hrank : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf : IsSmoothEmbedding I J ∞ (fun x : U => f x)) {B : Set M} (hB : IsOpen B)
    (hBU : B ⊆ U) : IsOpen (f '' B) := by
  have hrange : IsOpen (Set.range (fun x : U => f x)) :=
    _root_.Manifold.isOpen_range_of_isSmoothEmbedding (I := I) (J := J) hrank hf
  have hOE : IsOpenEmbedding (fun x : U => f x) := ⟨hf.isEmbedding, hrange⟩
  have himg : f '' B = (fun x : U => f x) '' (Subtype.val ⁻¹' B) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hBU hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [himg]
  exact hOE.isOpenMap _ (hB.preimage continuous_subtype_val)

end DifferentialGeometry.Topology.Manifold

import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
import DifferentialGeometry.Topology.Embedding.Factor

set_option autoImplicit false

noncomputable section

open Set Function Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private theorem contMDiff_codRestrict_opens
    {E H M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I J : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M']
    (U' : Opens M') (F : M → U')
    (hF : ContMDiff I J ∞ (fun x => (F x : M'))) :
    ContMDiff I J ∞ F := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_induced_rng.2 hF.continuous).continuousAt, ?_⟩
  have h2 := (contMDiffAt_iff_target.1 (hF x)).2
  convert h2 using 1
  funext y
  rfl

private theorem isSmoothEmbedding_restrict_open
    {E H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I J : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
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
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold K ∞ N]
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
  have hF' : ContMDiff I J ∞ F' := contMDiff_codRestrict_opens U' F' hval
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

end DifferentialGeometry.Topology.Manifold

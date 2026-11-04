module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private def agreeLocus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (f₁ f₂ : M → N) : Set M :=
  (Bundle.TotalSpace.proj ''
    {z : TangentBundle I M |
      tangentMap I J f₁ z ≠ tangentMap I J f₂ z})ᶜ

private theorem mem_agree_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (f₁ f₂ : M → N) (x : M) :
    x ∈ agreeLocus I J f₁ f₂ ↔
      f₁ x = f₂ x ∧
        mfderiv I J f₁ x = mfderiv I J f₂ x := by
  constructor
  · intro hx
    simp only [agreeLocus, mem_compl_iff, mem_image, not_exists, not_and] at hx
    have htan : ∀ v : TangentSpace I x,
        tangentMap I J f₁ (⟨x, v⟩ : TangentBundle I M) =
          tangentMap I J f₂ (⟨x, v⟩ : TangentBundle I M) := by
      intro v
      by_contra hne
      exact hx ⟨x, v⟩ hne rfl
    have hbase : f₁ x = f₂ x :=
      congrArg Bundle.TotalSpace.proj (htan 0)
    refine ⟨hbase, ?_⟩
    ext v
    have hv :
        (⟨f₁ x, mfderiv I J f₁ x v⟩ : TangentBundle J N) =
          ⟨f₂ x, mfderiv I J f₂ x v⟩ := htan v
    rw [Bundle.TotalSpace.mk.injEq] at hv
    exact eq_of_heq hv.2
  · rintro ⟨hbase, hderiv⟩
    simp only [agreeLocus, mem_compl_iff, mem_image, not_exists, not_and]
    rintro ⟨y, v⟩ hne rfl
    refine hne ?_
    simp only [tangentMap, hderiv]
    exact congrArg
      (fun z => (⟨z, mfderiv I J f₂ y v⟩ : TangentBundle J N))
      hbase

private theorem agree_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [T2Space (TangentBundle J N)]
    {f₁ f₂ : M → N}
    (h₁ : ContMDiff I J 2 f₁)
    (h₂ : ContMDiff I J 2 f₂) :
    IsClosed (agreeLocus I J f₁ f₂) :=
  isClosed_compl_iff.mpr <|
    FiberBundle.isOpenMap_proj E (TangentSpace I) _
      (isClosed_eq
        (h₁.continuous_tangentMap (by norm_num))
        (h₂.continuous_tangentMap (by norm_num))).isOpen_compl

theorem eq_of_preconnected_of_locally_eq_of_eq_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [PreconnectedSpace M] [T2Space (TangentBundle J N)]
    {f₁ f₂ : M → N}
    (h₁ : ContMDiff I J 2 f₁)
    (h₂ : ContMDiff I J 2 f₂)
    (hprop : ∀ q : M,
      f₁ q = f₂ q →
      mfderiv I J f₁ q = mfderiv I J f₂ q →
      f₁ =ᶠ[𝓝 q] f₂)
    (p : M) (hp : f₁ p = f₂ p)
    (hdp : mfderiv I J f₁ p = mfderiv I J f₂ p) :
    f₁ = f₂ := by
  have hclosed : IsClosed (agreeLocus I J f₁ f₂) :=
    agree_closed I J h₁ h₂
  have hopen : IsOpen (agreeLocus I J f₁ f₂) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨hbase, hderiv⟩ := (mem_agree_iff I J f₁ f₂ x).mp hx
    obtain ⟨U, hU, hUeq⟩ :=
      Filter.eventually_iff_exists_mem.mp (hprop x hbase hderiv)
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    refine Filter.mem_of_superset (hVopen.mem_nhds hxV) ?_
    intro y hy
    have heq : f₁ =ᶠ[𝓝 y] f₂ :=
      Filter.eventually_iff_exists_mem.mpr
        ⟨V, hVopen.mem_nhds hy, fun z hz => hUeq z (hVU hz)⟩
    exact (mem_agree_iff I J f₁ f₂ y).mpr
      ⟨heq.eq_of_nhds, heq.mfderiv_eq⟩
  have huniv :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩
      ⟨p, (mem_agree_iff I J f₁ f₂ p).mpr ⟨hp, hdp⟩⟩
  funext x
  exact ((mem_agree_iff I J f₁ f₂ x).mp
    (huniv ▸ Set.mem_univ x)).1

end DifferentialGeometry.Topology.Manifold

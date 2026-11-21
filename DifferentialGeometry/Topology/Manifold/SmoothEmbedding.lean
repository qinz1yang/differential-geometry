module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.Manifold.PartialChartEmbedding
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem range_subset_interior_of_boundary_subset_interior {n : ℕ}
    {H H' M N : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hbij : ∀ x, Bijective (mfderiv I J f x))
    (h : f '' I.boundary M ⊆ J.interior N) :
    range f ⊆ J.interior N := by
  rintro _ ⟨x, rfl⟩
  by_cases hx : I.IsInteriorPoint x
  · exact (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hbij x).2 hx
  · exact h ⟨x, I.isBoundaryPoint_iff_not_isInteriorPoint x |>.mpr hx, rfl⟩

section FrontierOfLevel

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [CompactSpace S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [T2Space M]
  {Nc : Type*} [TopologicalSpace Nc] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Nc]

theorem exists_isSmoothEmbedding_frontier_of_level
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M Nc ∞)
    {A : Set M} (hA : IsClosed A) (hAs : A ⊆ Ψ.source) (hcl : IsClosed (Ψ '' A)) (j : S → Nc)
    (hj : ContMDiff IS 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hinj : Injective j)
    (hdj : ∀ x, Injective (mfderiv IS 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hrange : range j = frontier (Ψ '' A)) :
    ∃ e : S → M, IsSmoothEmbedding IS 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e ∧
      range e = frontier A := by
  have hfr : Ψ '' frontier A = frontier (Ψ '' A) :=
    Ψ.toOpenPartialHomeomorph.image_frontier_of_subset_source hAs hA hcl
  have hsub : range j ⊆ Ψ.symm.source := by
    rw [hrange, PartialDiffeomorph.symm_source]
    exact hcl.frontier_subset.trans (fun y ⟨x, hx, hxy⟩ => hxy ▸ Ψ.map_source (hAs hx))
  have he : ContMDiff IS 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Ψ.symm ∘ j) :=
    contMDiffOn_univ.mp (Ψ.symm.contMDiffOn_toFun.comp hj.contMDiffOn (fun x _ ↦ hsub (mem_range_self x)))
  have heinj : Injective (Ψ.symm ∘ j) := fun x y hxy =>
    hinj (Ψ.symm.toOpenPartialHomeomorph.injOn (hsub (mem_range_self x)) (hsub (mem_range_self y))
      hxy)
  have hde : ∀ x, Injective (mfderiv IS 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Ψ.symm ∘ j) x) :=
    injective_mfderiv_comp_partialDiffeomorph Ψ.symm hj hdj hsub
  refine ⟨Ψ.symm ∘ j, ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
    (by simp) he hde, (he.continuous.isClosedEmbedding heinj).isEmbedding⟩, ?_⟩
  rw [range_comp, hrange, ← hfr, image_image]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : (Ψ.symm.toPartialEquiv : Nc → M) (Ψ.toPartialEquiv x) = x :=
      Ψ.left_inv (hAs (hA.frontier_subset hx))
    beta_reduce
    rw [h1]
    exact hx
  · intro hy
    exact ⟨y, hy, Ψ.left_inv (hAs (hA.frontier_subset hy))⟩

end FrontierOfLevel

end DifferentialGeometry.Topology.Manifold

namespace Manifold

namespace IsSmoothEmbedding

theorem contMDiffAt_invFun_comp {𝕜 : Type*} [RCLike 𝕜] {EM EY EZ : Type*}
    [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [NormedAddCommGroup EY] [NormedSpace 𝕜 EY]
    [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] {HM HY HZ : Type*} [TopologicalSpace HM]
    [TopologicalSpace HY] [TopologicalSpace HZ] {I : ModelWithCorners 𝕜 EM HM}
    {J : ModelWithCorners 𝕜 EY HY} {J' : ModelWithCorners 𝕜 EZ HZ} {M Y Z : Type*}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace Y] [ChartedSpace HY Y]
    [TopologicalSpace Z] [ChartedSpace HZ Z] [Nonempty Y] {σ : Y → Z}
    (hσ : IsSmoothEmbedding J J' ∞ σ) {f : M → Z} {x₀ : M} (hf : ContMDiffAt I J' ∞ f x₀)
    (hev : ∀ᶠ x in 𝓝 x₀, f x ∈ range σ) :
    ContMDiffAt I J ∞ (fun x => Function.invFun σ (f x)) x₀ := by
  have heq : (σ ∘ fun x => Function.invFun σ (f x)) =ᶠ[𝓝 x₀] f := by
    filter_upwards [hev] with x hx
    exact Function.invFun_eq hx
  have hcont : ContinuousAt (fun x => Function.invFun σ (f x)) x₀ := by
    rw [hσ.isEmbedding.isInducing.continuousAt_iff]
    exact hf.continuousAt.congr_of_eventuallyEq heq
  exact (ContMDiffAt.iff_comp_isImmersionAt (hσ.isImmersion.isImmersionAt _)).2
    ⟨hcont, hf.congr_of_eventuallyEq heq⟩


theorem comp_diffeomorph_symm {EF HF ES HS EN HN : Type*}
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [NormedAddCommGroup ES]
    [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [Nontrivial ES] [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HF] [TopologicalSpace HS]
    [TopologicalSpace HN] {IF : ModelWithCorners ℝ EF HF} {IS : ModelWithCorners ℝ ES HS}
    {IN : ModelWithCorners ℝ EN HN} [IS.Boundaryless] [IN.Boundaryless]
    {F S N : Type*} [TopologicalSpace F] [ChartedSpace HF F]
    [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (ι : F → N) (hι : ContMDiff IF IN ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hinj : ∀ y, Injective (mfderiv IF IN ι y)) (d : F ≃ₘ⟮IF, IS⟯ S) :
    IsSmoothEmbedding IS IN ∞ (ι ∘ d.symm) ∧ range (ι ∘ d.symm) = range ι := by
  refine ⟨DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) (hι.comp d.symm.contMDiff)
    (hemb.comp d.symm.toHomeomorph.isEmbedding) (fun y => ?_)
    (fun _ => BoundarylessManifold.isInteriorPoint), d.symm.surjective.range_comp ι⟩
  have hιd : MDifferentiableAt IF IN ι (d.symm y) := (hι _).mdifferentiableAt (by simp)
  have hdd : MDifferentiableAt IS IF d.symm y := d.symm.contMDiff.contMDiffAt.mdifferentiableAt
    (by simp)
  rw [mfderiv_comp y hιd hdd]
  exact (hinj (d.symm y)).comp (d.symm.mfderivToContinuousLinearEquiv (by simp) y).injective

end IsSmoothEmbedding

end Manifold

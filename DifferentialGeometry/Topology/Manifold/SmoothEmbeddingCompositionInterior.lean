module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.PerfectSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false
noncomputable section
open Function Set Topology Filter
open scoped Manifold ContDiff Topology

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} [IsManifold I n M] {e e' : OpenPartialHomeomorph M H} {x : M}

lemma mem_interior_range_of_mem_interior_range_of_mem_maximalAtlas (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I n M) (he' : e' ∈ IsManifold.maximalAtlas I n M)
    (hex : x ∈ e.source) (hex' : x ∈ e'.source)
    (hx : e.extend I x ∈ interior (e.extend I).target) :
    e'.extend I x ∈ interior (e'.extend I).target := by
  let φ := I.extendCoordChange e e'
  have hφ : ContDiffOn 𝕜 n φ φ.source := contDiffOn_extendCoordChange he he'
  suffices h : Function.Surjective (fderivWithin 𝕜 φ φ.source (e.extend I x)) →
      e'.extend I x ∈ interior (range I) by
    refine e'.mem_interior_extend_target (by simp [hex']) <| h ?_
    exact (isInvertible_fderivWithin_extendCoordChange hn he he' <| by simp [hex, hex']).surjective
  intro hφx'
  wlog _ : IsRCLikeNormedField 𝕜
  · simp [I.range_eq_univ_of_not_isRCLikeNormedField ‹_›]
  let _ := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hφx : φ.source ∈ 𝓝 (e.extend I x) := by
    simp_rw [φ, extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      Filter.inter_mem_iff, mem_interior_iff_mem_nhds.1 hx, true_and, e'.extend_source]
    exact e.extend_preimage_mem_nhds hex <| e'.open_source.mem_nhds hex'
  rw [← ContinuousLinearMap.coe_restrictScalars' (R := ℝ),
    (hφ.differentiableOn hn _ (by simp [φ, hex, hex'])).restrictScalars_fderivWithin (𝕜 := ℝ)
      (uniqueDiffWithinAt_of_mem_nhds hφx), fderivWithin_of_mem_nhds <| hφx] at hφx'
  have hφx_eq : e'.extend I x = φ (e.extend I x) := by simp [φ, hex]
  rw [hφx_eq]
  replace hφ := ((hφ.restrict_scalars ℝ).differentiableOn hn).differentiableAt hφx
  exact hφ.mem_interior_convex_of_surjective_fderiv hφx I.convex_range I.isClosed_range
    I.nonempty_interior (φ.mapsTo.mono_right <| by simp [φ, inter_assoc]) hφx'

lemma mem_interior_range_iff_of_mem_maximalAtlas (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I n M) (he' : e' ∈ IsManifold.maximalAtlas I n M)
    (hex : x ∈ e.source) (hex' : x ∈ e'.source) :
    e.extend I x ∈ interior (e.extend I).target ↔
      e'.extend I x ∈ interior (e'.extend I).target := by
  constructor
  · exact mem_interior_range_of_mem_interior_range_of_mem_maximalAtlas (I := I) hn he he' hex hex'
  · exact mem_interior_range_of_mem_interior_range_of_mem_maximalAtlas (I := I) hn he' he hex' hex

lemma isInteriorPoint_iff_of_mem_maximalAtlas (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ e.extend I x ∈ interior (e.extend I).target := by
  rw [isInteriorPoint_iff]
  exact mem_interior_range_iff_of_mem_maximalAtlas (I := I) hn (IsManifold.chart_mem_maximalAtlas x) he
    (mem_chart_source H x) hx

end ModelWithCorners

namespace Manifold

section CompInterior

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' E'' F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
  {H G G' : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {J' : ModelWithCorners 𝕜 E'' G'}
  [J'.Boundaryless]
  {n : ℕ∞ω} {M N N' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  [TopologicalSpace N] [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G' N']
  {f : M → N} {g : N → N'} {x : M}

theorem IsImmersionAtOfComplement.comp_of_isInteriorPoint
    (hf : IsImmersionAtOfComplement F I J n f x)
    (hg : IsImmersionAtOfComplement F' J J' n g (f x))
    (hn : n ≠ 0) (hxI : I.IsInteriorPoint x) :
    IsImmersionAtOfComplement (F × F') I J' n (g ∘ f) x := by
  classical
  set A := hf.domChart with hA
  set C := hg.domChart with hC
  set s₀ : Set M := A.source ∩ f ⁻¹' C.source with hs₀
  have hfOn : ContMDiffOn I J n f A.source := by
    rw [hA]
    exact hf.contMDiffOn_domChart
  have hs₀open : IsOpen s₀ := by
    rw [hs₀]
    exact hfOn.continuousOn.isOpen_inter_preimage A.open_source C.open_source
  have hxs₀ : x ∈ s₀ := by
    rw [hs₀]
    exact ⟨hf.mem_domChart_source, hg.mem_domChart_source⟩
  set A' : OpenPartialHomeomorph M H := A.restr s₀ with hA'
  have hA'src : A'.source = s₀ := by
    rw [hA', OpenPartialHomeomorph.restr_source' A s₀ hs₀open, hs₀, Set.inter_eq_right]
    intro z hz
    exact hz.1
  set T : Set E := (A'.extend I).target with hT
  set v₀ : E := (A'.extend I) x with hv₀
  have hAx : (A.extend I) x = v₀ := by
    rw [hv₀, hA']
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.restr_apply,
      Function.comp_apply]
  have hAextimage : (A.extend I) '' s₀ = T := by
    rw [hT, hA', OpenPartialHomeomorph.extend_target_eq_image_source, hA'src]
    exact Set.image_congr fun _ _ => by
      simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.restr_apply,
        Function.comp_apply]
  have hTmem : T ∈ 𝓝 v₀ := by
    have hinterA : (A.extend I) x ∈ interior (range I) := by
      have hpref : (chartAt H x).extend I x ∈ interior ((chartAt H x).extend I).target :=
        ModelWithCorners.isInteriorPoint_iff.mp hxI
      have hAint : (A.extend I) x ∈ interior ((A.extend I).target) :=
        ModelWithCorners.mem_interior_range_of_mem_interior_range_of_mem_maximalAtlas (I := I) hn
          (IsManifold.chart_mem_maximalAtlas x) hf.domChart_mem_maximalAtlas
          (mem_chart_source H x) hf.mem_domChart_source hpref
      exact OpenPartialHomeomorph.interior_extend_target_subset_interior_range A hAint
    have := A.extend_image_nhds_mem_nhds_of_mem_interior_range hf.mem_domChart_source hinterA
      (hs₀open.mem_nhds hxs₀)
    rwa [hAextimage, hAx] at this
  exact IsImmersionAtOfComplement.comp_of_extend_target_mem_nhds hf hg hn
    (by simpa only [← hA', ← hA, ← hC, ← hs₀, ← hT, ← hv₀] using hTmem)
end CompInterior

section CompBoundarylessManifold

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type v} {E' E'' F F' : Type u}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
  {H G G' : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {J' : ModelWithCorners 𝕜 E'' G'}
  [J'.Boundaryless]
  {n : ℕ∞ω} {M N N' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  [TopologicalSpace N] [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G' N']
  {f : M → N} {g : N → N'}

theorem IsImmersionOfComplement.comp_of_boundarylessManifold [BoundarylessManifold I M]
    (hf : IsImmersionOfComplement F I J n f) (hg : IsImmersionOfComplement F' J J' n g)
    (hn : n ≠ 0) : IsImmersionOfComplement (F × F') I J' n (g ∘ f) := by
  exact fun x => IsImmersionAtOfComplement.comp_of_isInteriorPoint (hf x) (hg (f x)) hn
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x))

end CompBoundarylessManifold

section CompBoundarylessUniverse

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type v} {E' E'' F F' : Type u}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H G G' : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {J' : ModelWithCorners 𝕜 E'' G'}
  [J'.Boundaryless]
  {n : ℕ∞ω} {M N N' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  [TopologicalSpace N] [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G' N']
  {f : M → N} {g : N → N'}

theorem IsImmersion.comp_of_boundarylessManifold [BoundarylessManifold I M]
    (hf : IsImmersion I J n f) (hg : IsImmersion J J' n g) (hn : n ≠ 0) :
    IsImmersion I J' n (g ∘ f) := by
  obtain ⟨F, hFc, hFs, hf⟩ := hf
  obtain ⟨F', hF'c, hF's, hg⟩ := hg
  let _ := hFc
  let _ := hFs
  let _ := hF'c
  let _ := hF's
  by_cases hM : IsEmpty M
  · exact ⟨PUnit, inferInstance, inferInstance, fun x => (hM.false x).elim⟩
  · have hne : Nonempty M := not_isEmpty_iff.mp hM
    let x : M := Classical.choice hne
    have : CompleteSpace F := completeSpace_of_continuousLinearEquiv_prod (hf x).equiv
    have : CompleteSpace F' := completeSpace_of_continuousLinearEquiv_prod (hg (f x)).equiv
    exact ⟨F × F', inferInstance, inferInstance,
      IsImmersionOfComplement.comp_of_boundarylessManifold hf hg hn⟩

theorem IsSmoothEmbedding.comp_of_boundarylessManifold [BoundarylessManifold I M]
    (hg : IsSmoothEmbedding J J' n g) (hf : IsSmoothEmbedding I J n f) (hn : n ≠ 0) :
    IsSmoothEmbedding I J' n (g ∘ f) :=
  ⟨IsImmersion.comp_of_boundarylessManifold hf.isImmersion hg.isImmersion hn,
    hg.isEmbedding.comp hf.isEmbedding⟩

end CompBoundarylessUniverse

end Manifold

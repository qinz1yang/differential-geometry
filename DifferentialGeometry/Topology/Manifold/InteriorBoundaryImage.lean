module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.ImmersionInterior

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private theorem image_mem_nhds_of_bijective_mfderiv {E H M F G N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] {ι : M → N} (hι : ContMDiff I J ∞ ι)
    (hbij : ∀ q, Bijective (mfderiv I J ι q)) {q : M} (hq : I.IsInteriorPoint q)
    {s : Set M} (hs : s ∈ 𝓝 q) : ι '' s ∈ 𝓝 (ι q) := by
  have hint : J.IsInteriorPoint (ι q) :=
    (hι.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij q).2 hq
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (hbij q).1)
      (LinearMap.finrank_le_finrank_of_surjective (hbij q).2)
  let c := DifferentialGeometry.Manifold.interiorChart J ∞ (ι q)
  have hxc : ι q ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff J ∞ (ι q)).mpr hint
  let O : TopologicalSpace.Opens M :=
    ⟨ι ⁻¹' c.source ∩ interior s,
      (c.open_source.preimage hι.continuous).inter isOpen_interior⟩
  let q' : O := ⟨q, hxc, mem_interior_iff_mem_nhds.mpr hs⟩
  let g : O → F := fun y => c (ι y.val)
  have hg : ContMDiff I 𝓘(ℝ, F) ∞ g := by
    intro y
    have h1 : ContMDiffAt J 𝓘(ℝ, F) ∞ c (ι y.val) :=
      c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds y.2.1)
    exact h1.comp y (hι.contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt)
  have hq' : I.IsInteriorPoint q' :=
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.mpr hq
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) g q') := by
    have hcd : MDifferentiableAt J 𝓘(ℝ, F) c (ι q) :=
      (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hxc)).mdifferentiableAt (by simp)
    have hιd : MDifferentiableAt I J ι q := hι.mdifferentiableAt (by simp)
    have hvd : MDifferentiableAt I I (Subtype.val : O → M) q' :=
      (contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp)
    have h1 : mfderiv I 𝓘(ℝ, F) g q' = (mfderiv J 𝓘(ℝ, F) c (ι q)).comp
        ((mfderiv I J ι q).comp (mfderiv I I (Subtype.val : O → M) q')) := by
      rw [← mfderiv_comp q' hιd hvd]
      exact mfderiv_comp q' hcd (hιd.comp q' hvd)
    have hloc : IsLocalDiffeomorphAt J 𝓘(ℝ, F) ∞ c (ι q) := c.isLocalDiffeomorphAt J 𝓘(ℝ, F) ∞ hxc
    have hc : Function.Injective (mfderiv J 𝓘(ℝ, F) c (ι q)) :=
      (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    have hv : mfderiv I I (Subtype.val : O → M) q' = ContinuousLinearMap.id ℝ _ :=
      mfderiv_subtype_val (I := I) O q'
    rw [h1, hv]
    exact hc.comp ((hbij q).1.comp fun v w h => h)
  obtain ⟨Φ, hqΦ, hgΦ⟩ :=
    isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hg hq' hdim hinj
  let W : Set N := c.source ∩ c ⁻¹' Φ.target
  have hW : IsOpen W :=
    c.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage c.open_source Φ.open_target
  have hxW : ι q ∈ W := by
    refine ⟨hxc, ?_⟩
    change g q' ∈ Φ.target
    rw [hgΦ hqΦ]
    exact Φ.map_source hqΦ
  refine Filter.mem_of_superset (hW.mem_nhds hxW) ?_
  rintro y ⟨hyc, hyΦ⟩
  let z := Φ.symm (c y)
  have hz : z ∈ Φ.source := Φ.map_target hyΦ
  have h1 : g z = c y := by
    rw [hgΦ hz]
    exact Φ.right_inv hyΦ
  exact ⟨z.val, interior_subset z.2.2, c.toOpenPartialHomeomorph.injOn z.2.1 hyc h1⟩

theorem isInteriorPoint_image_of_isInteriorPoint {E H M F G N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hbij : ∀ q, Bijective (mfderiv I J f q)) {q : M} (hq : I.IsInteriorPoint q) :
    f q ∈ interior (range f) := by
  have h : range f ∈ 𝓝 (f q) := by
    simpa using image_mem_nhds_of_bijective_mfderiv hf hbij hq (s := univ) univ_mem
  exact mem_interior_iff_mem_nhds.mpr h

end DifferentialGeometry.Topology.Manifold

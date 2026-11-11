module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Neighborhoods
public import DifferentialGeometry.Topology.Manifold.ImmersionInterior
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold

variable {X H H' M : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

theorem mem_interior_range_of_isInteriorPoint {ι : X → M}
    (hι : _root_.Manifold.IsSmoothEmbedding I J ∞ ι) {q : X} (hq : I.IsInteriorPoint q)
    (hqi : J.IsInteriorPoint (ι q)) : ι q ∈ interior (range ι) := by
  let c := DifferentialGeometry.Manifold.interiorChart J ∞ (ι q)
  have hxc : ι q ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff J ∞ (ι q)).mpr hqi
  let O : TopologicalSpace.Opens X :=
    ⟨ι ⁻¹' c.source, c.open_source.preimage hι.contMDiff.continuous⟩
  let q' : O := ⟨q, hxc⟩
  let f : O → E := fun y => c (ι y.val)
  have hf : ContMDiff I 𝓘(ℝ, E) ∞ f := by
    intro y
    have h1 : ContMDiffAt J 𝓘(ℝ, E) ∞ c (ι y.val) :=
      c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds y.2)
    exact h1.comp y (hι.contMDiff.contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt)
  have hq' : I.IsInteriorPoint q' := ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.mpr hq
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) f q') := by
    have hcd : MDifferentiableAt J 𝓘(ℝ, E) c (ι q) :=
      (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hxc)).mdifferentiableAt (by simp)
    have hιd : MDifferentiableAt I J ι q := hι.contMDiff.mdifferentiableAt (by simp)
    have hvd : MDifferentiableAt I I (Subtype.val : O → X) q' :=
      (contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp)
    have h1 : mfderiv I 𝓘(ℝ, E) f q' = (mfderiv J 𝓘(ℝ, E) c (ι q)).comp
        ((mfderiv I J ι q).comp (mfderiv I I (Subtype.val : O → X) q')) := by
      rw [← mfderiv_comp q' hιd hvd]
      exact mfderiv_comp q' hcd (hιd.comp q' hvd)
    have hloc : IsLocalDiffeomorphAt J 𝓘(ℝ, E) ∞ c (ι q) := c.isLocalDiffeomorphAt J 𝓘(ℝ, E) ∞ hxc
    have hc : Function.Injective (mfderiv J 𝓘(ℝ, E) c (ι q)) :=
      (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    have hv : mfderiv I I (Subtype.val : O → X) q' = ContinuousLinearMap.id ℝ _ :=
      mfderiv_subtype_val (I := I) O q'
    rw [h1, hv]
    exact hc.comp ((hι.isImmersion.mfderiv_injective (by simp) q).comp fun _ _ h => h)
  obtain ⟨Φ, hqΦ, hfΦ⟩ :=
    isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hf hq' rfl hinj
  let W : Set M := c.source ∩ c ⁻¹' Φ.target
  have hW : IsOpen W :=
    c.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage c.open_source Φ.open_target
  have hxW : ι q ∈ W := by
    refine ⟨hxc, ?_⟩
    change f q' ∈ Φ.target
    rw [hfΦ hqΦ]
    exact Φ.map_source hqΦ
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hW.mem_nhds hxW) ?_)
  rintro y ⟨hyc, hyΦ⟩
  let z := Φ.symm (c y)
  have hz : z ∈ Φ.source := Φ.map_target hyΦ
  have h1 : f z = c y := by
    rw [hfΦ hz]
    exact Φ.right_inv hyΦ
  exact ⟨z.val, c.toOpenPartialHomeomorph.injOn z.2 hyc h1⟩

end DifferentialGeometry.Topology

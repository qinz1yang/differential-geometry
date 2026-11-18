module

public import DifferentialGeometry.Topology.Manifold.ImmersionInterior
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open Set Filter

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {X H H' M : Type*} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H} {J : ModelWithCorners ℝ E H'}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

theorem image_mem_nhds_of_mfderiv_injective {ι : X → M} (hι : ContMDiff I J ∞ ι) {q : X}
    (hq : I.IsInteriorPoint q) (hqi : J.IsInteriorPoint (ι q))
    (hinjq : Function.Injective (mfderiv I J ι q)) (hdim : Module.finrank ℝ E' = Module.finrank ℝ E)
    {N : Set X} (hN : N ∈ 𝓝 q) : ι '' N ∈ 𝓝 (ι q) := by
  let c := DifferentialGeometry.Manifold.interiorChart J ∞ (ι q)
  have hxc : ι q ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff J ∞ (ι q)).mpr hqi
  let O : TopologicalSpace.Opens X :=
    ⟨ι ⁻¹' c.source ∩ interior N,
      (c.open_source.preimage hι.continuous).inter isOpen_interior⟩
  let q' : O := ⟨q, hxc, mem_interior_iff_mem_nhds.mpr hN⟩
  let f : O → E := fun y => c (ι y.val)
  have hf : ContMDiff I 𝓘(ℝ, E) ∞ f := by
    intro y
    have h1 : ContMDiffAt J 𝓘(ℝ, E) ∞ c (ι y.val) :=
      c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds y.2.1)
    exact h1.comp y (hι.contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt)
  have hq' : I.IsInteriorPoint q' :=
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.mpr hq
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) f q') := by
    have hcd : MDifferentiableAt J 𝓘(ℝ, E) c (ι q) :=
      (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hxc)).mdifferentiableAt (by simp)
    have hιd : MDifferentiableAt I J ι q := hι.mdifferentiableAt (by simp)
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
    exact hc.comp (hinjq.comp fun v w h => h)
  obtain ⟨Φ, hqΦ, hfΦ⟩ :=
    isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hf hq' hdim hinj
  let W : Set M := c.source ∩ c ⁻¹' Φ.target
  have hW : IsOpen W :=
    c.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage c.open_source Φ.open_target
  have hxW : ι q ∈ W := by
    refine ⟨hxc, ?_⟩
    change f q' ∈ Φ.target
    rw [hfΦ hqΦ]
    exact Φ.map_source hqΦ
  refine Filter.mem_of_superset (hW.mem_nhds hxW) ?_
  rintro y ⟨hyc, hyΦ⟩
  let z := Φ.symm (c y)
  have hz : z ∈ Φ.source := Φ.map_target hyΦ
  have h1 : f z = c y := by
    rw [hfΦ hz]
    exact Φ.right_inv hyΦ
  exact ⟨z.val, interior_subset z.2.2, c.toOpenPartialHomeomorph.injOn z.2.1 hyc h1⟩

end DifferentialGeometry.Topology.Manifold

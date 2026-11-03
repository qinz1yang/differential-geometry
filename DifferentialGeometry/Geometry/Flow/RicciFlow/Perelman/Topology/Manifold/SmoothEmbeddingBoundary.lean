module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem fderiv_writtenInExtChartAt_of_isInteriorPoint {f : M → N} {x : M}
    (hf : ContMDiffAt I J ∞ f x) (hx : I.IsInteriorPoint x) :
    fderiv ℝ (writtenInExtChartAt I J x f) (extChartAt I x x) = mfderiv I J f x := by
  rw [(hf.mdifferentiableAt (by simp)).mfderiv]
  exact (fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)).symm

omit [FiniteDimensional ℝ F] in
private theorem eventually_isInvertible_fderiv {G : E → F} {V : Set E} {a : E}
    (hV : IsOpen V) (ha : a ∈ V) (hG : ContDiffOn ℝ ∞ G V)
    (hinv : (fderiv ℝ G a).IsInvertible) : ∀ᶠ y in 𝓝 a, (fderiv ℝ G y).IsInvertible := by
  obtain ⟨e, he⟩ := hinv
  have hn : {L : E →L[ℝ] F | L.IsInvertible} ∈ 𝓝 (fderiv ℝ G a) := by
    rw [← he]
    exact e.nhds
  exact ((hG.contDiffAt (hV.mem_nhds ha)).continuousAt_fderiv (by simp)).preimage_mem_nhds hn

omit [FiniteDimensional ℝ F] in
private theorem isLocalDiffeomorphAt_of_isInteriorPoint_of_bijective {f : M → N} {x : M}
    (hf : ContMDiff I J ∞ f) (hx : I.IsInteriorPoint x)
    (hb : Function.Bijective (mfderiv I J f x)) : IsLocalDiffeomorphAt I J ∞ f x := by
  have hy : J.IsInteriorPoint (f x) :=
    (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv hb.2 hx
  let c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  let d := DifferentialGeometry.Manifold.interiorChart J ∞ (f x)
  have hxc : x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  have hyd : f x ∈ d.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff J ∞ (f x)).mpr hy
  let V : Set E := c.target ∩ (c.symm : E → M) ⁻¹' (f ⁻¹' d.source)
  let K : E → F := fun w => d (f (c.symm w))
  have hV : IsOpen V :=
    c.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage c.open_target
      (d.open_source.preimage hf.continuous)
  have hcxV : c x ∈ V := by
    refine ⟨c.map_source hxc, ?_⟩
    change f ((extChartAt I x).symm (extChartAt I x x)) ∈ d.source
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact hyd
  have hinner : ContMDiffOn 𝓘(ℝ, E) J ∞ (fun w => f (c.symm w)) V :=
    hf.comp_contMDiffOn (c.contMDiffOn_invFun.mono inter_subset_left)
  have hK : ContDiffOn ℝ ∞ K V :=
    (d.contMDiffOn_toFun.comp hinner (fun w hw => hw.2)).contDiffOn
  have hinvK : (fderiv ℝ K (c x)).IsInvertible := by
    have hKdef : K = writtenInExtChartAt I J x f := rfl
    have hcz : c x = extChartAt I x x := rfl
    rw [hKdef, hcz, fderiv_writtenInExtChartAt_of_isInteriorPoint hf.contMDiffAt hx]
    exact ⟨(LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap hb).toContinuousLinearEquiv,
      rfl⟩
  have hevent := eventually_isInvertible_fderiv hV hcxV hK hinvK
  obtain ⟨W, hWsub, hW, hcxW⟩ := mem_nhds_iff.mp (inter_mem hevent (hV.mem_nhds hcxV))
  exact DifferentialGeometry.Coordinates.isLocalDiffeomorphAt_of_coordinates c d hW hxc hcxW
    (fun w hw => (hWsub hw).2.2) (hK.mono fun w hw => (hWsub hw).2)
    (fun w hw => (hWsub hw).1)

end DifferentialGeometry.Topology.Manifold

namespace Manifold

namespace IsSmoothEmbedding

variable {E E' H H' X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {g : X → M}

theorem isBoundaryPoint_of_mem_boundary
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hg : IsSmoothEmbedding I J ∞ g) {x : X}
    (hx : g x ∈ J.boundary M) : I.IsBoundaryPoint x := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  intro hint
  have hb := DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
    I J g x (hg.isImmersion.isImmersionAt x) hdim
  have hloc := DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_isInteriorPoint_of_bijective
    hg.contMDiff hint hb
  have hi := (hloc.isInteriorPoint_iff (by simp)).mp hint
  exact ((J.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi) hx

end IsSmoothEmbedding

end Manifold

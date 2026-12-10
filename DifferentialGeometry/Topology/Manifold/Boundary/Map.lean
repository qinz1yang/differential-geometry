module

public import DifferentialGeometry.Topology.Manifold.Boundary.SmoothMap

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Module Manifold
open DifferentialGeometry.Geometry.Boundary.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit hI [IsManifold I ∞ M] [IsManifold I ∞ N] in
def boundaryMap (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) :
    BoundaryManifold I M → BoundaryManifold I N :=
  fun b => ⟨f b.val, ((hf b.val).isBoundaryPoint_iff (by simp)).mp b.property⟩

omit hI [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem boundaryMap_apply (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (b : BoundaryManifold I M) :
    (boundaryMap f hf b : N) = f b.val := rfl

theorem boundaryMap_contMDiff (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) :
    ContMDiff hI.boundaryI hI.boundaryI ∞ (boundaryMap f hf) := by
  rw [DifferentialGeometry.Manifold.Boundary.contMDiff_boundary_iff (hk := le_rfl)]
  exact hf.contMDiff.comp (DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusion_contMDiff (I := I) (M := M))

theorem boundaryMap_mfderiv_chain (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (b : BoundaryManifold I M) :
    let DN := mfderiv hI.boundaryI I (boundaryInclusion I N) (boundaryMap f hf b)
    let DB := mfderiv hI.boundaryI hI.boundaryI (boundaryMap f hf) b
    let DF := mfderiv I I f b.val
    let DM := mfderiv hI.boundaryI I (boundaryInclusion I M) b
    DN.comp DB = DF.comp DM := by
  have hN := mfderiv_comp b
    ((DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusion_contMDiff (I := I) (M := N)).mdifferentiableAt (by simp))
    ((boundaryMap_contMDiff f hf).mdifferentiableAt (by simp))
  have hM := mfderiv_comp b (hf.contMDiff.mdifferentiableAt (by simp))
    ((DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusion_contMDiff (I := I) (M := M)).mdifferentiableAt (by simp))
  exact hN.symm.trans hM

theorem boundaryMap_mfderiv_bijective (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (b : BoundaryManifold I M) :
    Bijective (mfderiv hI.boundaryI hI.boundaryI (boundaryMap f hf) b) := by
  let DN := mfderiv hI.boundaryI I (boundaryInclusion I N) (boundaryMap f hf b)
  let DB := mfderiv hI.boundaryI hI.boundaryI (boundaryMap f hf) b
  let DF := mfderiv I I f b.val
  let DM := mfderiv hI.boundaryI I (boundaryInclusion I M) b
  have hchain : DN.comp DB = DF.comp DM := boundaryMap_mfderiv_chain f hf b
  have hsrc : Injective DM := DifferentialGeometry.Geometry.Boundary.Metric.dincl_injective (I := I) (M := M) b
  have hamb : Injective DF :=
    ((hf b.val).mfderivToContinuousLinearEquiv (by simp)).injective
  have hbij : Injective DB := by
    intro v w hvw
    apply hsrc
    apply hamb
    have hv := congrArg (fun D => D v) hchain
    have hw := congrArg (fun D => D w) hchain
    exact hv.symm.trans ((congrArg DN hvw).trans hw)
  exact DB.toLinearMap.linearEquivOfInjective hbij rfl |>.bijective

end DifferentialGeometry.Topology.Manifold

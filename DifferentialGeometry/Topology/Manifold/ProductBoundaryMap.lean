module

public import DifferentialGeometry.Topology.Manifold.Boundary.Map
public import DifferentialGeometry.Analysis.Multilinear.PredualBasis
public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Module Manifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
abbrev ProductBoundaryMap.E2 := EuclideanSpace ℝ (Fin 2)
local instance ProductBoundaryMap.instHasSmoothBoundaryERIHIR : HasSmoothBoundary ProductHalfSpaceBoundary.ProductEuclideanSpace ProductHalfSpaceBoundary.HalfSpaceProduct ProductHalfSpaceBoundary.SphereHalfSpaceModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH ProductHalfSpaceBoundary.SphereHalfSpaceModel) := show Nonempty ProductBoundaryMap.E2 from inferInstance
local instance ProductBoundaryMap.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {M : Type*} [TopologicalSpace M] [ChartedSpace ProductHalfSpaceBoundary.HalfSpaceProduct M]
    [IsManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ M] : ChartedSpace ProductBoundaryMap.E2 (BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) := BoundaryManifold.chartedSpace (I := ProductHalfSpaceBoundary.SphereHalfSpaceModel)
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace ProductHalfSpaceBoundary.HalfSpaceProduct M]
    [IsManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ M] : IsManifold (𝓡 2) ∞ (BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) := BoundaryManifold.isManifold (I := ProductHalfSpaceBoundary.SphereHalfSpaceModel)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ProductHalfSpaceBoundary.HalfSpaceProduct M] [IsManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ M]
variable [TopologicalSpace N] [ChartedSpace ProductHalfSpaceBoundary.HalfSpaceProduct N] [IsManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ N]

def productBoundaryMap (f : M → N) (hf : IsLocalDiffeomorph ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ f) :
    BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M → BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel N :=
  fun b => ⟨f b.val, ((hf b.val).isBoundaryPoint_iff (by simp)).mp b.property⟩

omit [IsManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ M] [IsManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ N] in
theorem productBoundaryMap_apply (f : M → N) (hf : IsLocalDiffeomorph ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ f) (b : BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) :
    (productBoundaryMap f hf b).val = f b.val := by
  exact boundaryMap_apply f hf b

theorem productBoundaryMap_contMDiff (f : M → N) (hf : IsLocalDiffeomorph ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ f) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (productBoundaryMap f hf) := by
  exact boundaryMap_contMDiff (I := ProductHalfSpaceBoundary.SphereHalfSpaceModel) (M := M) (N := N) f hf

private def sourceInclusionDerivative (b : BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) : ProductBoundaryMap.E2 →L[ℝ] ProductHalfSpaceBoundary.ProductEuclideanSpace :=
  mfderiv (𝓡 2) ProductHalfSpaceBoundary.SphereHalfSpaceModel (boundaryInclusion ProductHalfSpaceBoundary.SphereHalfSpaceModel M) b
private def targetInclusionDerivative (b : BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel N) : ProductBoundaryMap.E2 →L[ℝ] ProductHalfSpaceBoundary.ProductEuclideanSpace :=
  mfderiv (𝓡 2) ProductHalfSpaceBoundary.SphereHalfSpaceModel (boundaryInclusion ProductHalfSpaceBoundary.SphereHalfSpaceModel N) b
private def ambientDerivative (f : M → N) (b : BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) : ProductHalfSpaceBoundary.ProductEuclideanSpace →L[ℝ] ProductHalfSpaceBoundary.ProductEuclideanSpace :=
  mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel f b.val
private def restrictedDerivative (f : M → N) (hf : IsLocalDiffeomorph ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ f)
    (b : BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.E2 :=
  mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b

theorem productBoundaryMap_mfderiv_chain (f : M → N) (hf : IsLocalDiffeomorph ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ f)
    (b : BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) :
    let DN : ProductBoundaryMap.E2 →L[ℝ] ProductHalfSpaceBoundary.ProductEuclideanSpace := mfderiv (𝓡 2) ProductHalfSpaceBoundary.SphereHalfSpaceModel (boundaryInclusion ProductHalfSpaceBoundary.SphereHalfSpaceModel N) (productBoundaryMap f hf b)
    let DB : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.E2 := mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b
    let DF : ProductHalfSpaceBoundary.ProductEuclideanSpace →L[ℝ] ProductHalfSpaceBoundary.ProductEuclideanSpace := mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel f b.val
    let DM : ProductBoundaryMap.E2 →L[ℝ] ProductHalfSpaceBoundary.ProductEuclideanSpace := mfderiv (𝓡 2) ProductHalfSpaceBoundary.SphereHalfSpaceModel (boundaryInclusion ProductHalfSpaceBoundary.SphereHalfSpaceModel M) b
    DN.comp DB = DF.comp DM := by
  exact boundaryMap_mfderiv_chain (I := ProductHalfSpaceBoundary.SphereHalfSpaceModel) (M := M) (N := N) f hf b

theorem productBoundaryMap_mfderiv_bijective (f : M → N) (hf : IsLocalDiffeomorph ProductHalfSpaceBoundary.SphereHalfSpaceModel ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ f)
    (b : BoundaryManifold ProductHalfSpaceBoundary.SphereHalfSpaceModel M) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b) := by
  exact boundaryMap_mfderiv_bijective (I := ProductHalfSpaceBoundary.SphereHalfSpaceModel) (M := M) (N := N) f hf b
end DifferentialGeometry.Topology.Manifold

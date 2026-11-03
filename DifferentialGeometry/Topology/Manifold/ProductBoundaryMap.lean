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
abbrev ProductBoundaryMap.E1 := EuclideanSpace ℝ (Fin 1)
abbrev ProductBoundaryMap.ER := ProductBoundaryMap.E2 × ProductBoundaryMap.E1
abbrev ProductBoundaryMap.IH := ModelProd ProductBoundaryMap.E2 (EuclideanHalfSpace 1)
abbrev ProductBoundaryMap.IR := (𝓡 2).prod (𝓡∂ 1)
local instance ProductBoundaryMap.instHasSmoothBoundaryERIHIR : HasSmoothBoundary ProductBoundaryMap.ER IH ProductBoundaryMap.IR := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH ProductBoundaryMap.IR) := show Nonempty ProductBoundaryMap.E2 from inferInstance
local instance ProductBoundaryMap.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {M : Type*} [TopologicalSpace M] [ChartedSpace ProductBoundaryMap.IH M]
    [IsManifold ProductBoundaryMap.IR ∞ M] : ChartedSpace ProductBoundaryMap.E2 (BoundaryManifold ProductBoundaryMap.IR M) := BoundaryManifold.chartedSpace (I := ProductBoundaryMap.IR)
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace ProductBoundaryMap.IH M]
    [IsManifold ProductBoundaryMap.IR ∞ M] : IsManifold (𝓡 2) ∞ (BoundaryManifold ProductBoundaryMap.IR M) := BoundaryManifold.isManifold (I := ProductBoundaryMap.IR)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ProductBoundaryMap.IH M] [IsManifold ProductBoundaryMap.IR ∞ M]
variable [TopologicalSpace N] [ChartedSpace ProductBoundaryMap.IH N] [IsManifold ProductBoundaryMap.IR ∞ N]

def productBoundaryMap (f : M → N) (hf : IsLocalDiffeomorph ProductBoundaryMap.IR ProductBoundaryMap.IR ∞ f) :
    BoundaryManifold ProductBoundaryMap.IR M → BoundaryManifold ProductBoundaryMap.IR N :=
  fun b => ⟨f b.val, ((hf b.val).isBoundaryPoint_iff (by simp)).mp b.property⟩

omit [IsManifold ProductBoundaryMap.IR ∞ M] [IsManifold ProductBoundaryMap.IR ∞ N] in
theorem productBoundaryMap_apply (f : M → N) (hf : IsLocalDiffeomorph ProductBoundaryMap.IR ProductBoundaryMap.IR ∞ f) (b : BoundaryManifold ProductBoundaryMap.IR M) :
    (productBoundaryMap f hf b).val = f b.val := by
  exact boundaryMap_apply f hf b

theorem productBoundaryMap_contMDiff (f : M → N) (hf : IsLocalDiffeomorph ProductBoundaryMap.IR ProductBoundaryMap.IR ∞ f) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (productBoundaryMap f hf) := by
  exact boundaryMap_contMDiff (I := ProductBoundaryMap.IR) (M := M) (N := N) f hf

private def sourceInclusionDerivative (b : BoundaryManifold ProductBoundaryMap.IR M) : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.ER :=
  mfderiv (𝓡 2) ProductBoundaryMap.IR (boundaryInclusion ProductBoundaryMap.IR M) b
private def targetInclusionDerivative (b : BoundaryManifold ProductBoundaryMap.IR N) : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.ER :=
  mfderiv (𝓡 2) ProductBoundaryMap.IR (boundaryInclusion ProductBoundaryMap.IR N) b
private def ambientDerivative (f : M → N) (b : BoundaryManifold ProductBoundaryMap.IR M) : ProductBoundaryMap.ER →L[ℝ] ProductBoundaryMap.ER :=
  mfderiv ProductBoundaryMap.IR ProductBoundaryMap.IR f b.val
private def restrictedDerivative (f : M → N) (hf : IsLocalDiffeomorph ProductBoundaryMap.IR ProductBoundaryMap.IR ∞ f)
    (b : BoundaryManifold ProductBoundaryMap.IR M) : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.E2 :=
  mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b

theorem productBoundaryMap_mfderiv_chain (f : M → N) (hf : IsLocalDiffeomorph ProductBoundaryMap.IR ProductBoundaryMap.IR ∞ f)
    (b : BoundaryManifold ProductBoundaryMap.IR M) :
    let DN : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.ER := mfderiv (𝓡 2) ProductBoundaryMap.IR (boundaryInclusion ProductBoundaryMap.IR N) (productBoundaryMap f hf b)
    let DB : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.E2 := mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b
    let DF : ProductBoundaryMap.ER →L[ℝ] ProductBoundaryMap.ER := mfderiv ProductBoundaryMap.IR ProductBoundaryMap.IR f b.val
    let DM : ProductBoundaryMap.E2 →L[ℝ] ProductBoundaryMap.ER := mfderiv (𝓡 2) ProductBoundaryMap.IR (boundaryInclusion ProductBoundaryMap.IR M) b
    DN.comp DB = DF.comp DM := by
  exact boundaryMap_mfderiv_chain (I := ProductBoundaryMap.IR) (M := M) (N := N) f hf b

theorem productBoundaryMap_mfderiv_bijective (f : M → N) (hf : IsLocalDiffeomorph ProductBoundaryMap.IR ProductBoundaryMap.IR ∞ f)
    (b : BoundaryManifold ProductBoundaryMap.IR M) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) (productBoundaryMap f hf) b) := by
  exact boundaryMap_mfderiv_bijective (I := ProductBoundaryMap.IR) (M := M) (N := N) f hf b
end DifferentialGeometry.Topology.Manifold

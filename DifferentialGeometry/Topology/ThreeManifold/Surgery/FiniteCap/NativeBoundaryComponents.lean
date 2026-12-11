module

public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.SetTheory.Cardinal.Finite
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCuttingSpheres
public import DifferentialGeometry.Topology.Manifold.BoundaryComponents
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Module Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Boundary.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.NativeBoundaryComponents.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.NativeBoundaryComponents.E2 := EuclideanSpace ℝ (Fin 2)
abbrev FiniteCap.NativeBoundaryComponents.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCap.NativeBoundaryComponents.S2 := Metric.sphere (0 : NativeBoundaryComponents.E3) 1
private abbrev Collar (B : ℝ) := FiniteCap.NativeBoundaryComponents.S2 × Ico (0 : ℝ) B
local instance FiniteCap.NativeBoundaryComponents.instHasSmoothBoundary : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary DifferentialGeometry.Manifold.ProdSpace DifferentialGeometry.Manifold.ProdModel NativeBoundaryComponents.halfSpaceProdModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryH FiniteCap.NativeBoundaryComponents.halfSpaceProdModel) := show Nonempty FiniteCap.NativeBoundaryComponents.E2 from inferInstance
local instance FiniteCap.NativeBoundaryComponents.instChartedSpaceE2BoundaryManifold {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold NativeBoundaryComponents.halfSpaceProdModel ∞ X] :
    ChartedSpace NativeBoundaryComponents.E2 (BoundaryManifold NativeBoundaryComponents.halfSpaceProdModel X) := BoundaryManifold.chartedSpace (I := NativeBoundaryComponents.halfSpaceProdModel)
private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel X) := BoundaryManifold.isManifold (I := FiniteCap.NativeBoundaryComponents.halfSpaceProdModel)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))

theorem nativeCuttingSphereMap_connectedComponent (b : ι × Bool) (y : FiniteCap.NativeBoundaryComponents.S2) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    connectedComponent (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b y) =
      range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ConnectedSpace FiniteCap.NativeBoundaryComponents.S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) (0 : FiniteCap.NativeBoundaryComponents.E3) (by norm_num : (0 : ℝ) ≤ 1))
  have hc := isConnected_range (nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b).continuous
  have ho : IsClopen (range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b)) :=
    ⟨nativeCuttingSphereMap_range_isClosed I hdim hδ f hf hdisj hs b, (nativeCuttingSphereMap_isOpenEmbedding I hdim hδ f hf hdisj hs b).isOpen_range⟩
  exact Subset.antisymm (ho.connectedComponent_subset ⟨y, rfl⟩) (hc.subset_connectedComponent ⟨y, rfl⟩)

def nativeCuttingSphereComponentsEquiv :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    (ι × Bool) ≃ ConnectedComponents (BoundaryManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel (cutCore f)) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ConnectedSpace FiniteCap.NativeBoundaryComponents.S2 := isConnected_iff_connectedSpace.mp (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) (0 : FiniteCap.NativeBoundaryComponents.E3) (by norm_num : (0 : ℝ) ≤ 1))
  let U : (ι × Bool) → Set (BoundaryManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel (cutCore f)) := fun b => range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b)
  have hclopen : ∀ b, IsClopen (U b) := fun b => ⟨(nativeCuttingSphereMap_range_isClosed I hdim hδ f hf hdisj hs b), (nativeCuttingSphereMap_isOpenEmbedding I hdim hδ f hf hdisj hs b).isOpen_range⟩
  have hUdisj : Pairwise fun b c => Disjoint (U b) (U c) := fun b c hbc => nativeCuttingSphereMap_ranges_disjoint I hdim hδ f hf hdisj hs hbc
  have hcover : ⋃ b, U b = univ := by
    ext p
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨b, y, hy⟩ := nativeCuttingSphereMap_cover I hdim hδ f hf hdisj hs p
      exact mem_iUnion.mpr ⟨b, ⟨y, hy⟩⟩
  have hconn : ∀ b, IsConnected (U b) := fun b => isConnected_range (nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b).continuous
  let E := DifferentialGeometry.Topology.Manifold.boundaryComponentsEquivOfCollar FiniteCap.NativeBoundaryComponents.halfSpaceProdModel U hclopen hUdisj hcover hconn
  let g : (ι × Bool) → ConnectedComponents (BoundaryManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel (cutCore f)) := fun b => ConnectedComponents.mk (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b spherePoint)
  have hg : g = E := funext fun b => (DifferentialGeometry.Topology.Manifold.boundaryComponentsEquivOfCollar_apply_mk FiniteCap.NativeBoundaryComponents.halfSpaceProdModel U hclopen hUdisj hcover hconn (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b spherePoint) ⟨spherePoint, rfl⟩).symm
  exact Equiv.ofBijective g (by simpa [hg] using E.bijective)

theorem nativeCuttingSphereComponentsEquiv_apply (b : ι × Bool) (y : FiniteCap.NativeBoundaryComponents.S2) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    nativeCuttingSphereComponentsEquiv I hdim hδ f hf hdisj hs b =
      ConnectedComponents.mk (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b y) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ConnectedSpace FiniteCap.NativeBoundaryComponents.S2 := isConnected_iff_connectedSpace.mp (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) (0 : FiniteCap.NativeBoundaryComponents.E3) (by norm_num : (0 : ℝ) ≤ 1))
  let U : (ι × Bool) → Set (BoundaryManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel (cutCore f)) := fun b => range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b)
  have hclopen : ∀ b, IsClopen (U b) := fun b => ⟨(nativeCuttingSphereMap_range_isClosed I hdim hδ f hf hdisj hs b), (nativeCuttingSphereMap_isOpenEmbedding I hdim hδ f hf hdisj hs b).isOpen_range⟩
  have hUdisj : Pairwise fun b c => Disjoint (U b) (U c) := fun b c hbc => nativeCuttingSphereMap_ranges_disjoint I hdim hδ f hf hdisj hs hbc
  have hcover : ⋃ b, U b = univ := by
    ext p
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨b, y, hy⟩ := nativeCuttingSphereMap_cover I hdim hδ f hf hdisj hs p
      exact mem_iUnion.mpr ⟨b, ⟨y, hy⟩⟩
  have hconn : ∀ b, IsConnected (U b) := fun b => isConnected_range (nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b).continuous
  let E := DifferentialGeometry.Topology.Manifold.boundaryComponentsEquivOfCollar FiniteCap.NativeBoundaryComponents.halfSpaceProdModel U hclopen hUdisj hcover hconn
  let g : (ι × Bool) → ConnectedComponents (BoundaryManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel (cutCore f)) := fun b => ConnectedComponents.mk (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b spherePoint)
  have hg : g = E := funext fun b => (DifferentialGeometry.Topology.Manifold.boundaryComponentsEquivOfCollar_apply_mk FiniteCap.NativeBoundaryComponents.halfSpaceProdModel U hclopen hUdisj hcover hconn (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b spherePoint) ⟨spherePoint, rfl⟩).symm
  have hspec : nativeCuttingSphereComponentsEquiv I hdim hδ f hf hdisj hs b = g b := rfl
  have hEb : E b = ConnectedComponents.mk (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b spherePoint) :=
    DifferentialGeometry.Topology.Manifold.boundaryComponentsEquivOfCollar_apply_mk FiniteCap.NativeBoundaryComponents.halfSpaceProdModel U hclopen hUdisj hcover hconn (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b spherePoint) ⟨spherePoint, rfl⟩
  have hsphere : ConnectedComponents.mk (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b spherePoint) =
      ConnectedComponents.mk (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b y) := by
    apply ConnectedComponents.coe_eq_coe.mpr
    rw [nativeCuttingSphereMap_connectedComponent, nativeCuttingSphereMap_connectedComponent]
  exact hspec.trans ((congrFun hg b).trans (hEb.trans hsphere))

theorem nativeCuttingSphereComponents_card :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Nat.card (ConnectedComponents (BoundaryManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel (cutCore f))) = 2 * Nat.card ι := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.NativeBoundaryComponents.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  have h := (Nat.card_congr (nativeCuttingSphereComponentsEquiv I hdim hδ f hf hdisj hs)).symm
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm] using h
end DifferentialGeometry.Topology.ThreeManifold.Surgery

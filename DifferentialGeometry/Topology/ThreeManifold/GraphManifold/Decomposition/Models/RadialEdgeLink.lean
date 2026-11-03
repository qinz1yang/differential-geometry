module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeRegistry
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
local instance radialEdgeLinkCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialEdgeLink_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialEdgeLayer : EdgeLayer carrier where
  handleCount := 0
  handle i := i.elim0
  edgeCircleCount := 1
  edgeCircle _ := radialEdgeCircle

theorem radialEdgeCircle_proj (q : radialEdgeSet) :
    ∃ hx : edgeToCarrier q ∈ radialEdgeBundle.source,
      radialEdgeBundle.proj ⟨edgeToCarrier q, hx⟩ = radialEdgeProjection q :=
  ⟨(sub_nonpos.mp q.property).trans_lt (by norm_num : -(3 / 4 : ℝ) < 0), edgeLongitude_core q⟩

theorem radialEdgeCircle_disk (c : Circle) :
    edgeToCarrier '' {q | radialEdgeProjection q = c} = radialEdgeBundle.disk c := by
  ext p
  constructor
  · rintro ⟨q, hc, rfl⟩
    obtain ⟨hs, he⟩ := radialEdgeCircle_proj q
    exact ⟨⟨edgeToCarrier q, hs⟩, ⟨he.trans hc, sub_nonpos.mp q.property⟩, rfl⟩
  · rintro ⟨q, ⟨hc, hh⟩, rfl⟩
    have hq : q.val ∈ range edgeToCarrier := by
      rw [edgeToCarrier_range]
      exact hh
    obtain ⟨r, hr⟩ := hq
    exact ⟨r, (edgeLongitude_core r).symm.trans ((congrArg edgeLongitude hr).trans hc), hr⟩

theorem radialEdgeCircle_rim (c : Circle) :
    edgeToCarrier '' {q | radialEdgeProjection q = c ∧ (𝓡∂ 3).IsBoundaryPoint q} =
      radialEdgeBundle.rim c := by
  ext p
  constructor
  · rintro ⟨q, ⟨hc, hb⟩, rfl⟩
    obtain ⟨hs, he⟩ := radialEdgeCircle_proj q
    exact ⟨⟨edgeToCarrier q, hs⟩, ⟨he.trans hc, radialEdge_boundary_iff.mp hb⟩, rfl⟩
  · rintro ⟨q, ⟨hc, hh⟩, rfl⟩
    have hq : q.val ∈ range edgeToCarrier := by
      rw [edgeToCarrier_range]
      exact hh.le
    obtain ⟨r, hr⟩ := hq
    refine ⟨r, ⟨(edgeLongitude_core r).symm.trans ((congrArg edgeLongitude hr).trans hc), ?_⟩, hr⟩
    apply radialEdge_boundary_iff.mpr
    change height (edgeToCarrier r) = -(3 / 4 : ℝ)
    exact (congrArg height hr).trans hh

def radialEdgeComponentsLink :
    EdgeComponentsLink radialEdgeBundle radialEdgeComponentModels radialEdgeLayer where
  handleEquiv := Equiv.refl (Fin 0)
  circleEquiv := Equiv.refl (Fin 1)
  handle_whole i := i.elim0
  circle_whole _ := by rw [radialWholeComponent]; exact edgeToCarrier_range
  handle_proj i := i.elim0
  handle_disk i := i.elim0
  handle_rim i := i.elim0
  circle_proj _ := radialEdgeCircle_proj
  circle_disk _ := radialEdgeCircle_disk
  circle_rim _ := radialEdgeCircle_rim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

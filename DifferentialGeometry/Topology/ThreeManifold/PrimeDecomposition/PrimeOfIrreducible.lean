module

public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Construction
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.Manifold.ChartRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

local notation "E³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private theorem seamChartX_mem_atlas (A B : ConnectedClosedOrientedManifold.{u} 3) :
    ConnectedSumQuotient.seamChartX (orientedBallChart A).toBallChart
      (orientedBallChart B).toBallChart boundaryAttachment.1.toHomeomorph ∈
      atlas E³ (connectedSum A B).Carrier :=
  ⟨.inr (.inr ()), rfl⟩

def seamPartialDiffeomorph (A B : ConnectedClosedOrientedManifold.{u} 3) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (connectedSum A B).Carrier E³ ∞ where
  toPartialEquiv := (ConnectedSumQuotient.seamChartX (orientedBallChart A).toBallChart
    (orientedBallChart B).toBallChart boundaryAttachment.1.toHomeomorph).toPartialEquiv
  open_source := (ConnectedSumQuotient.seamChartX _ _ _).open_source
  open_target := (ConnectedSumQuotient.seamChartX _ _ _).open_target
  contMDiffOn_toFun := by
    have h := IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞) (seamChartX_mem_atlas A B)
    exact contMDiffOn_of_mem_maximalAtlas h
  contMDiffOn_invFun := by
    have h := IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞) (seamChartX_mem_atlas A B)
    exact contMDiffOn_symm_of_mem_maximalAtlas (M := (connectedSum A B).Carrier) (H := E³) h

def seamSphere (A B : ConnectedClosedOrientedManifold.{u} 3) :
    S² → (connectedSum A B).Carrier :=
  fun z => (seamPartialDiffeomorph A B).symm (z : E³)

section Punctured

variable {X : Type u} [TopologicalSpace X] [ChartedSpace E³ X] (c : BallChart 3 (𝓡 3) X)

def outerSet : Set c.Punctured := {p | p.1 ∉ c.chart '' closedBall (0 : E³) 1}

theorem chart_injOn :
    InjOn c.chart (closedBall (0 : E³) 2) := fun _ hv _ hw h =>
  DifferentialGeometry.Topology.Manifold.partialDiffeomorph_injOn_closedBall
    c.closedBall_subset_source (mem_closedBall_zero_iff.mp hv) (mem_closedBall_zero_iff.mp hw) h

private theorem outerSet_nonempty : (outerSet c).Nonempty := by
  let v : E³ := EuclideanSpace.single 0 (3 / 2)
  have hv : ‖v‖ = 3 / 2 := by simp [v]
  have hv2 : v ∈ closedBall (0 : E³) 2 := by
    rw [mem_closedBall_zero_iff, hv]; norm_num
  have hout : c.chart v ∉ c.chart '' closedBall (0 : E³) 1 := by
    rintro ⟨y, hy, hyv⟩
    have hy2 : y ∈ closedBall (0 : E³) 2 :=
      _root_.Metric.closedBall_subset_closedBall (by norm_num) hy
    have := chart_injOn c hy2 hv2 hyv
    rw [mem_closedBall_zero_iff, this, hv] at hy
    norm_num at hy
  exact ⟨⟨c.chart v, fun h => hout ⟨_, ball_subset_closedBall h.choose_spec.1,
    h.choose_spec.2⟩⟩, hout⟩

end Punctured

end DifferentialGeometry.Topology.ThreeManifold

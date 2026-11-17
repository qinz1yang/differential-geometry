module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.BlockIsolation
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.Decomposition
public import DifferentialGeometry.Topology.CompactIntervalPartition
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.ExactMarker
public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.SupportLists
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.TorusCollar
public import DifferentialGeometry.Analysis.InnerProductSpace.AffineMarkerSpectralSection
public import DifferentialGeometry.Topology.MetricSpace.LipschitzBallSeparation

@[expose] public section

set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

open DifferentialGeometry.Analysis

theorem subsingleton_supports_meeting_reference_ball {X ι : Type*} [PseudoMetricSpace X]
    (S : ι → Set X) (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, 1 ≤ dist x y)
    {p : X} {C R L r : ℝ} (hC : C ≤ 95 / 100 * L) (hL : 0 < L) (hR0 : 0 ≤ R) (hR : R < 2 * r)
    (hr : r * (1000 * L) < 1) :
    {i | (S i ∩ ball p (C * R)).Nonempty}.Subsingleton := by
  intro i hi j hj
  refine Topology.eq_of_supports_meet_small_set S (ball p (C * R)) hsep (fun x hx y hy => ?_) hi hj
  have := dist_lt_of_mem_reference_ball hC hL hR0 hR hr hx hy
  linarith

theorem abs_height_sub_forty_lt_thousandth {u v η ζ ε : ℝ} (hu : |u - η * ζ| < ε)
    (hv : |v - ζ| < ε) (hv9 : 9 / 10 ≤ v) (hε : ε < 1 / 1000000) (heq : u = 40 * v) :
    |η - 40| < 1 / 1000 :=
  (abs_height_sub_forty_lt_of_frontier hu hv hv9 (by linarith) heq).trans
    (height_frontier_bound hε)

theorem boundary_marker_eq_one_of_near_band_point {s t r : ℝ} (ht : t ∈ Icc (32 : ℝ) 78)
    (hnear : ‖boundaryBlock s - boundaryBlock t‖ < r) (hr : r < 1 / 10000) :
    s ∈ Ioo (31 : ℝ) 79 ∧ boundaryProfile s = 1 := by
  obtain ⟨hclose, hone⟩ := abs_sub_lt_and_boundaryProfile_eq_one_of_block_near ht hnear hr
  exact ⟨⟨by linarith [(abs_lt.mp hclose).1, ht.1], by linarith [(abs_lt.mp hclose).2, ht.2]⟩,
    hone⟩

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud

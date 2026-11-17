module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SourceTarget
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Function

namespace DifferentialGeometry.MetricGeometry

theorem infDist_le_of_local_match {X : Type*} {X' : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace X'] {x : X} {x' : X'} {S : Set X} {S' : Set X'}
    {r : ℝ} (hS : infDist x S < r) (hne : S.Nonempty)
    (h : ∀ y ∈ S, dist x y < r → ∃ y' ∈ S', dist x' y' = dist x y) :
    infDist x' S' ≤ infDist x S := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).mp (lt_min hc hS)
  obtain ⟨y', hy', hd⟩ := h y hy (hxy.trans_le (min_le_right _ _))
  calc infDist x' S' ≤ dist x' y' := infDist_le_dist_of_mem hy'
    _ = dist x y := hd
    _ < c := hxy.trans_le (min_le_left _ _)

theorem infDist_eq_of_local_match {X : Type*} {X' : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace X'] {x : X} {x' : X'} {S : Set X} {S' : Set X'}
    {r : ℝ} (hS : infDist x S < r) (hS' : infDist x' S' < r) (hne : S.Nonempty)
    (hne' : S'.Nonempty)
    (h₁ : ∀ y ∈ S, dist x y < r → ∃ y' ∈ S', dist x' y' = dist x y)
    (h₂ : ∀ y' ∈ S', dist x' y' < r → ∃ y ∈ S, dist x y = dist x' y') :
    infDist x S = infDist x' S' :=
  le_antisymm (infDist_le_of_local_match hS' hne' h₂)
    (infDist_le_of_local_match hS hne h₁)

end DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Metric

theorem image_ball_eq_of_ball_isometry {M M' : Type*} [MetricSpace M] [MetricSpace M']
    (φ : M' → M) {j' : M'} {R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hdist : ∀ x ∈ ball j' R, ∀ y ∈ ball j' R, dist (φ x) (φ y) = dist x y)
    (himage : φ '' ball j' R = ball (φ j') R) :
    φ '' ball j' r = ball (φ j') r := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [Metric.ball_eq_empty.mpr le_rfl, image_empty, Metric.ball_eq_empty.mpr le_rfl]
  have hR : 0 < R := lt_of_lt_of_le hrpos hrR
  have hj'R : j' ∈ ball j' R := mem_ball_self hR
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball, hdist x (ball_subset_ball hrR hx) j' hj'R]
    exact hx
  · intro y hy
    have hyR : y ∈ ball (φ j') R := ball_subset_ball hrR hy
    rw [← himage] at hyR
    obtain ⟨x, hxR, rfl⟩ := hyR
    refine ⟨x, ?_, rfl⟩
    rw [mem_ball, ← hdist x hxR j' hj'R]
    exact hy

theorem infDist_eq_of_ball_isometry {M M' : Type*} [MetricSpace M] [MetricSpace M']
    (φ : M' → M) (ρ' : M' → ℝ) (hρ' : ∀ y, 0 < ρ' y)
    {j' : M'} {a R β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {S : Set M} {S' : Set M'}
    (hdist : ∀ x ∈ ball j' R, ∀ y ∈ ball j' R, dist (φ x) (φ y) = dist x y)
    (himage : φ '' ball j' R = ball (φ j') R)
    (hbudget : ∀ y ∈ ball j' (3 * a), 3 * a + β⁻¹ * ρ' y ≤ R)
    (htrans : ∀ y ∈ ball j' (3 * a), (y ∈ S' ↔ φ y ∈ S))
    (hj : j' ∈ closure S') (x' : M') (hx : x' ∈ ball j' a) :
    infDist x' (closure S') = infDist (φ x') (closure S) := by
  rw [infDist_closure, infDist_closure]
  have hj3 : j' ∈ ball j' (3 * a) := mem_ball_self (by positivity)
  have hRb3 : 3 * a < R := by
    have h1 := hbudget j' hj3
    have h2 : 0 < β⁻¹ * ρ' j' := mul_pos (inv_pos.mpr hβ) (hρ' j')
    linarith
  have hjR : j' ∈ ball j' R := mem_ball_self (by linarith)
  have h3R : ∀ y ∈ ball j' (3 * a), y ∈ ball j' R := fun y hy => ball_subset_ball hRb3.le hy
  obtain ⟨y0, hy0S, hy0⟩ := Metric.mem_closure_iff.mp hj a ha
  have hxj : dist x' j' < a := hx
  have hy0j : dist y0 j' < a := by rw [dist_comm]; exact hy0
  have hy03 : y0 ∈ ball j' (3 * a) := by rw [mem_ball]; linarith
  have hx3 : x' ∈ ball j' (3 * a) := by rw [mem_ball]; linarith
  have hxy0 : dist x' y0 < 2 * a := by
    calc dist x' y0 ≤ dist x' j' + dist j' y0 := dist_triangle _ _ _
      _ < a + a := add_lt_add hxj hy0
      _ = 2 * a := by ring
  have hφy0 : φ y0 ∈ S := (htrans y0 hy03).mp hy0S
  have hdxy0 : dist (φ x') (φ y0) = dist x' y0 := hdist x' (h3R x' hx3) y0 (h3R y0 hy03)
  refine DifferentialGeometry.MetricGeometry.infDist_eq_of_local_match (r := 2 * a)
    ((infDist_le_dist_of_mem hy0S).trans_lt hxy0)
    ((infDist_le_dist_of_mem hφy0).trans_lt (hdxy0 ▸ hxy0)) ⟨y0, hy0S⟩ ⟨φ y0, hφy0⟩ ?_ ?_
  · intro y' hy'S hxy'
    have hy'3 : y' ∈ ball j' (3 * a) := by
      rw [mem_ball]
      calc dist y' j' ≤ dist y' x' + dist x' j' := dist_triangle _ _ _
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy' hxj
        _ = 3 * a := by ring
    exact ⟨φ y', (htrans y' hy'3).mp hy'S, hdist x' (h3R x' hx3) y' (h3R y' hy'3)⟩
  · intro y hyS hxy
    have hyj : y ∈ ball (φ j') R := by
      rw [mem_ball]
      calc dist y (φ j') ≤ dist y (φ x') + dist (φ x') (φ j') := dist_triangle _ _ _
        _ = dist y (φ x') + dist x' j' := by rw [hdist x' (h3R x' hx3) j' hjR]
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy hxj
        _ ≤ R := by linarith
    rw [← himage] at hyj
    obtain ⟨y', hy'R, rfl⟩ := hyj
    have hy'3 : y' ∈ ball j' (3 * a) := by
      rw [mem_ball, ← hdist y' hy'R j' hjR]
      calc dist (φ y') (φ j') ≤ dist (φ y') (φ x') + dist (φ x') (φ j') := dist_triangle _ _ _
        _ = dist (φ y') (φ x') + dist x' j' := by rw [hdist x' (h3R x' hx3) j' hjR]
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy hxj
        _ = 3 * a := by ring
    exact ⟨y', (htrans y' hy'3).mpr hyS, (hdist x' (h3R x' hx3) y' hy'R).symm⟩

namespace LocalIsometry

open scoped Manifold ContDiff

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric ThreeSpaceModel M}

omit [SigmaCompactSpace M] in
theorem subtypeVal_symm_isometry (O : TopologicalSpace.Opens M)
    (i : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel O M ∞) (hi : ∀ q : O, i q = q) :
    ∀ z ∈ i.symm.source, ∀ v w : TangentSpace ThreeSpaceModel z,
      (g.restrictOpen O).inner (i.symm z) (mfderiv ThreeSpaceModel ThreeSpaceModel i.symm z v) (mfderiv ThreeSpaceModel ThreeSpaceModel i.symm z w) =
        g.inner z v w := by
  intro z hz v w
  have hval : ((i.symm z : O) : M) = z := (hi _).symm.trans (i.right_inv' hz)
  have hd : ∀ u : TangentSpace ThreeSpaceModel z, mfderiv ThreeSpaceModel ThreeSpaceModel i.symm z u = u := by
    intro u
    have hloc : (fun q => ((i.symm q : O) : M)) =ᶠ[nhds z] id :=
      Filter.eventuallyEq_of_mem (i.open_target.mem_nhds hz) fun q hq =>
        (hi _).symm.trans (i.right_inv' hq)
    have hcomp := mfderiv_comp z
      (hasMFDerivAt_subtype_val (I := ThreeSpaceModel) O (i.symm z)).mdifferentiableAt
      (i.symm.mdifferentiableAt (by decide) hz)
    rw [mfderiv_subtype_val] at hcomp
    have h1 : mfderiv ThreeSpaceModel ThreeSpaceModel (fun q => ((i.symm q : O) : M)) z u = mfderiv ThreeSpaceModel ThreeSpaceModel i.symm z u :=
      DFunLike.congr_fun hcomp u
    rw [hloc.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  rw [SmoothRiemannianMetric.restrictOpen_inner, hd, hd]
  generalize ((i.symm z : O) : M) = a at hval ⊢
  subst hval
  rfl

end LocalIsometry

end DifferentialGeometry.Geometry.Metric

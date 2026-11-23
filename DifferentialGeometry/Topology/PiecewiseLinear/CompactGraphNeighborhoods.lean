/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.PseudoCell
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactFaceEnvelopes
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem dist_le_two_mul_of_forall_mem_Icc {c y : E3} {r : ℝ} (hr : 0 ≤ r)
    (hy : ∀ i, y i ∈ Icc (c i - r) (c i + r)) : dist y c ≤ 2 * r := by
  rw [EuclideanSpace.dist_eq]
  have hi : ∀ i, dist (y i) (c i) ^ 2 ≤ r ^ 2 := fun i => by
    rw [Real.dist_eq, sq_abs]
    exact sq_le_sq' (by linarith [(hy i).1]) (by linarith [(hy i).2])
  have hsum : ∑ i, dist (y i) (c i) ^ 2 ≤ (2 * r) ^ 2 := by
    calc ∑ i, dist (y i) (c i) ^ 2 ≤ ∑ _i : Fin 3, r ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = 3 * r ^ 2 := by simp
      _ ≤ (2 * r) ^ 2 := by nlinarith
  calc √(∑ i, dist (y i) (c i) ^ 2) ≤ √((2 * r) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * r := Real.sqrt_sq (by linarith)

theorem exists_isPLCellOn_frontier_subset_interior_of_diam_lt {S : Set E3}
    (hS : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε) (hdiam : Metric.diam S < ε / 4) :
    ∃ H : Set E3, IsPLCellOn 3 H (frontier H) ∧ S ⊆ interior H ∧
      ∀ y ∈ H, ∀ z ∈ H, dist y z < ε := by
  obtain ⟨c, r, hr, hrε, hSc⟩ : ∃ (c : E3) (r : ℝ), 0 < r ∧ r < ε / 4 ∧
      S ⊆ Metric.ball c r := by
    rcases S.eq_empty_or_nonempty with hSe | ⟨c, hc⟩
    · exact ⟨0, ε / 8, by positivity, by linarith, by rw [hSe]; exact empty_subset _⟩
    · have hd := Metric.diam_nonneg (s := S)
      refine ⟨c, (Metric.diam S + ε / 4) / 2, by linarith, by linarith, fun x hx => ?_⟩
      rw [Metric.mem_ball]
      calc dist x c ≤ Metric.diam S := Metric.dist_le_diam_of_mem hS hx hc
        _ < (Metric.diam S + ε / 4) / 2 := by linarith
  set H : Set E3 := ⋂ i : Fin 3, euclideanCoord i ⁻¹' Icc (c i - r) (c i + r) with hHdef
  have hmem : ∀ y : E3, y ∈ H ↔ ∀ i, y i ∈ Icc (c i - r) (c i + r) := by
    intro y
    simp only [hHdef, mem_iInter, mem_preimage, euclideanCoord_apply]
  have hball : Metric.ball c r ⊆ H := by
    intro y hy
    rw [hmem]
    intro i
    have h1 := (PiLp.dist_apply_le y c i).trans_lt (Metric.mem_ball.mp hy)
    rw [Real.dist_eq, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hclosed : IsClosed H := isClosed_iInter fun i =>
    isClosed_Icc.preimage (euclideanCoord i).continuous_of_finiteDimensional
  have hbdd : Bornology.IsBounded H := by
    refine (Metric.isBounded_closedBall (x := c) (r := 2 * r)).subset fun y hy => ?_
    exact Metric.mem_closedBall.mpr (dist_le_two_mul_of_forall_mem_Icc hr.le ((hmem y).mp hy))
  have hcpt : IsCompact H := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hpoly : IsHPolytope H := isHPolytope_of_coordBox hcpt (fun i => c i - r)
    (fun i => c i + r) (by ext y; exact hmem y)
  have hint : Metric.ball c r ⊆ interior H := interior_maximal hball Metric.isOpen_ball
  have hball3 : IsPLBall 3 H := by
    have h := hpoly.isPLBall ⟨c, hint (Metric.mem_ball_self hr)⟩
    rwa [finrank_euclideanSpace_fin] at h
  refine ⟨H, hball3.isPLCellOn_frontier, hSc.trans hint, fun y hy z hz => ?_⟩
  have h1 := dist_le_two_mul_of_forall_mem_Icc hr.le ((hmem y).mp hy)
  have h2 := dist_le_two_mul_of_forall_mem_Icc hr.le ((hmem z).mp hz)
  calc dist y z ≤ dist y c + dist z c := dist_triangle_right y z c
    _ < ε := by linarith

theorem exists_compactCarrierControl (K : Geometry.SimplicialComplex ℝ E3)
    {h : E3 → E3} {ε : ℝ} (hε : 0 < ε) {X : Finset E3 → Set E3}
    (hX : ∀ t ∈ K.faces, h '' compactCarrierSupport K t ⊆ X t)
    (hXb : ∀ t ∈ K.faces, Bornology.IsBounded (X t))
    (hXd : ∀ t ∈ K.faces, Metric.diam (X t) < ε / 4) :
    ∃ H : Finset E3 → Set E3, CompactCarrierControl K h ε H ∧
      ∀ t ∈ K.faces, X t ⊆ interior (H t) := by
  have hex : ∀ t : Finset E3, ∃ Ht : Set E3, t ∈ K.faces →
      IsPLCellOn 3 Ht (frontier Ht) ∧ X t ⊆ interior Ht ∧ ∀ y ∈ Ht, ∀ z ∈ Ht, dist y z < ε := by
    intro t
    by_cases ht : t ∈ K.faces
    · obtain ⟨Ht, hHt⟩ := exists_isPLCellOn_frontier_subset_interior_of_diam_lt (hXb t ht) hε
        (hXd t ht)
      exact ⟨Ht, fun _ => hHt⟩
    · exact ⟨∅, fun h' => absurd h' ht⟩
  choose H hH using hex
  exact ⟨H, ⟨fun t ht => (hX t ht).trans (hH t ht).2.1, fun t ht => (hH t ht).2.2,
    fun t ht => (hH t ht).1⟩, fun t ht => (hH t ht).2.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace F]

theorem dist_image_lt_of_mem_closedStar {M : Geometry.SimplicialComplex ℝ E}
    {h : E → F} {δ η : ℝ}
    (hmesh : ∀ s ∈ M.faces, Metric.diam (convexHull ℝ (s : Set E)) < δ)
    (hclose : ∀ x ∈ M.space, ∀ y ∈ M.space, dist x y < δ → dist (h x) (h y) < η)
    {v x : E} (hx : x ∈ closedStar M v) : dist (h x) (h v) < η := by
  obtain ⟨s, ⟨hs, hvs⟩, hxs⟩ := mem_iUnion₂.mp hx
  exact hclose x (M.convexHull_subset_space hs hxs) v
    (M.convexHull_subset_space hs hvs)
    ((Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
      hxs hvs).trans_lt (hmesh s hs))

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_compactGraphCarriers
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) {h : E3 → E3} (hh : ContinuousOn h M.space)
    {ε : ℝ} (hε : 0 < ε)
    (hstar : ∀ v ∈ K.vertices, ∀ x ∈ closedStar M v, dist (h x) (h v) < ε / 100) :
    ∃ H : Finset E3 → Set E3, CompactCarrierControl K h ε H ∧
      ∀ t ∈ K.faces, ∀ v ∈ t,
        h '' (graphDualCell M (restrict K (compactGraphSkeleton K)) v).space ⊆
          interior (H t) := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  let X : Finset E3 → Set E3 := fun t => h '' ⋃ v ∈ (t : Set E3), closedStar M v
  have hXM (t : Finset E3) : (⋃ v ∈ (t : Set E3), closedStar M v) ⊆ M.space :=
    iUnion₂_subset fun v _ => closedStar_subset_space M v
  have hXb (t : Finset E3) : Bornology.IsBounded (X t) :=
    ((SimplicialComplex.isCompact_geometricSpace M).image_of_continuousOn hh).isBounded.subset
      (image_mono (hXM t))
  have hvK {t : Finset E3} (ht : t ∈ K.faces) {v : E3} (hv : v ∈ t) : v ∈ K.vertices :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hXd (t : Finset E3) (ht : t ∈ K.faces) : Metric.diam (X t) < ε / 4 := by
    obtain ⟨c, hc⟩ := K.nonempty_of_mem_faces ht
    have hrad : ∀ y ∈ X t, dist y (h c) < ε / 50 := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      have hcv : v ∈ closedStar M c := mem_iUnion₂.mpr
        ⟨t, ⟨hKM ht, subset_convexHull ℝ _ hc⟩, subset_convexHull ℝ _ hv⟩
      have h1 := hstar v (hvK ht hv) x hxv
      have h2 := hstar c (hvK ht hc) v hcv
      exact (dist_triangle (h x) (h v) (h c)).trans_lt (by linarith)
    have hdiam : Metric.diam (X t) ≤ ε / 25 :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz =>
        (dist_triangle_right y z (h c)).trans (by linarith [hrad y hy, hrad z hz])
    exact hdiam.trans_lt (by linarith)
  have hsupport (t : Finset E3) (_ht : t ∈ K.faces) :
      h '' compactCarrierSupport K t ⊆ X t := by
    apply image_mono
    rintro x hx
    obtain ⟨v, hvt, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨v, hvt, mem_iUnion₂.mpr
      ⟨s, ⟨hKM hs.1, subset_convexHull ℝ _ hs.2⟩, hxs⟩⟩
  obtain ⟨H, hH, hXH⟩ := exists_compactCarrierControl K hε hsupport
    (fun t _ => hXb t) hXd
  refine ⟨H, hH, fun t ht v hv => (image_mono ?_).trans (hXH t ht)⟩
  exact (graphDualCell_space_subset_closedStar M _ v).trans
    ((closedStar_subset_of_isSubdivision (barycentricSubdivision_isSubdivision M) v).trans
      (subset_iUnion₂_of_subset v hv subset_rfl))

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_compactGraphNeighborhoods
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) {h : E3 → E3} (hh : ContinuousOn h M.space)
    (hinj : InjOn h M.space) {ε : ℝ} (hε : 0 < ε)
    (hstar : ∀ v ∈ K.vertices, ∀ x ∈ closedStar M v, dist (h x) (h v) < ε / 100) :
    let L := restrict K (compactGraphSkeleton K)
    ∃ (H : Finset E3 → Set E3) (W : E3 → Set E3),
      CompactCarrierControl K h ε H ∧
      (∀ t ∈ K.faces, ∀ v ∈ t, h '' (graphDualCell M L v).space ⊆ interior (H t)) ∧
      (∀ v, IsOpen (W v)) ∧
      (∀ v ∈ K.vertices, h '' (graphDualCell M L v).space ⊆ W v) ∧
      (∀ v, W v ⊆ Metric.ball (h v) (ε / 50)) ∧
      (∀ v, ∀ t ∈ K.faces, v ∈ t → W v ⊆ interior (H t)) ∧
      (∀ v, ∀ t ∈ K.faces, v ∉ t → Disjoint (W v) (h '' convexHull ℝ (t : Set E3))) := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  dsimp only
  let L := restrict K (compactGraphSkeleton K)
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  obtain ⟨H, hH, hHC⟩ := exists_compactGraphCarriers M K hKM hh hε hstar
  let W (v : E3) := Metric.ball (h v) (ε / 50) ∩
    ⋂ t : K.faces, if v ∈ t.1 then interior (H t.1)
      else (h '' convexHull ℝ (t.1 : Set E3))ᶜ
  have hWopen (v : E3) : IsOpen (W v) := by
    refine Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun t => ?_)
    split_ifs
    · exact isOpen_interior
    · exact ((t.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
        (hh.mono (M.convexHull_subset_space (hKM t.2)))).isClosed.isOpen_compl
  have hCW (v : E3) (hv : v ∈ K.vertices) : h '' (graphDualCell M L v).space ⊆ W v := by
    rintro y ⟨x, hx, rfl⟩
    have hxM : x ∈ M.space :=
      derivedNeighborhood_space_subset M L (graphDualCell_space_subset M L v hx)
    refine ⟨?_, mem_iInter.mpr fun t => ?_⟩
    · have hxstar := (closedStar_subset_of_isSubdivision
        (barycentricSubdivision_isSubdivision M) v) (graphDualCell_space_subset_closedStar M L v hx)
      exact Metric.mem_ball.mpr ((hstar v hv x hxstar).trans (by linarith))
    · split_ifs with hvt
      · exact hHC t.1 t.2 v hvt (mem_image_of_mem h hx)
      · rintro ⟨z, hz, hzx⟩
        have hzx' : z = x := hinj (M.convexHull_subset_space (hKM t.2) hz) hxM hzx
        have hempty := graphDualCell_space_inter_convexHull_eq_empty L (hKM hv)
          (hKM t.2) hvt
        exact (eq_empty_iff_forall_notMem.mp hempty) x ⟨hx, hzx' ▸ hz⟩
  refine ⟨H, W, hH, hHC, hWopen, hCW, fun _ => inter_subset_left, ?_, ?_⟩
  · intro v t ht hvt x hx
    have htmem := mem_iInter.mp hx.2 ⟨t, ht⟩
    simpa only [ite_eq_left hvt] using htmem
  · intro v t ht hvt
    refine disjoint_left.mpr fun x hx hxt => ?_
    have htmem := mem_iInter.mp hx.2 ⟨t, ht⟩
    simp only [ite_eq_right hvt, mem_compl_iff] at htmem
    exact htmem hxt

end DifferentialGeometry.Topology.PiecewiseLinear

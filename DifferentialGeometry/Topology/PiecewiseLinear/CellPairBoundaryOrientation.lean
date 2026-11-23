/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ChartImagePLCell
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartTameNestedCells
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.LocalDegree.BoundaryTraceOrientationAt
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPlaneChart
public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CirclePositiveConjugation
public import DifferentialGeometry.Topology.LocalDegree.ChartParityTransport
public import DifferentialGeometry.Topology.Manifold.EmbeddingLocalHomeomorph

@[expose] public section

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLCirclePositive_iff_halfspace_orientationParity_eq_zero_at
    {P : Set Plane} (hP : IsPLBall 2 P) {f : Plane → Plane}
    (hf : ContinuousOn f P) (hfi : InjOn f P)
    (hB : MapsTo f (interior P) (interior P)) (hS : BijOn f (frontier P) (frontier P))
    {x : Plane} (hx : x ∈ interior P)
    {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContinuousOn F U) (hFi : InjOn F U) (hUx : euclideanProductPoint 1 x 0 ∈ U)
    (htrace : ∀ y ∈ U, (euclideanProductChart 1 y).2 = 0 →
      F y = euclideanProductPoint 1 (f (euclideanProductChart 1 y).1) 0)
    (hpos : ∀ y ∈ U, 0 < (euclideanProductChart 1 y).2 →
      0 < (euclideanProductChart 1 (F y)).2)
    (hneg : ∀ y ∈ U, (euclideanProductChart 1 y).2 < 0 →
      (euclideanProductChart 1 (F y)).2 < 0) :
    IsPLCirclePositive (frontier P) f ↔
      embeddingOrientationParity hU hF hFi ⟨euclideanProductPoint 1 x 0, hUx⟩ = 0 := by
  have hsign := embeddingOrientationParity_eq_of_boundary_trace_at isOpen_interior hU
    (hf.mono interior_subset) (hfi.mono interior_subset) hF hFi hx hUx htrace hpos hneg
  exact (isPLCirclePositive_frontier_iff_orientationParity_eq_zero hP hf hfi hB hS hx).trans
    (by rw [hsign])

theorem isPLCirclePositive_iff_halfspace_orientationParity_eq_zero
    {P : Set Plane} (hP : IsPLBall 2 P) {f : Plane → Plane}
    (hf : ContinuousOn f P) (hfi : InjOn f P)
    (hB : MapsTo f (interior P) (interior P)) (hS : BijOn f (frontier P) (frontier P))
    (hP0 : (0 : Plane) ∈ interior P)
    {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContinuousOn F U) (hFi : InjOn F U) (hU0 : (0 : E3) ∈ U)
    (htrace : ∀ y ∈ U, (euclideanProductChart 1 y).2 = 0 →
      F y = euclideanProductPoint 1 (f (euclideanProductChart 1 y).1) 0)
    (hpos : ∀ y ∈ U, 0 < (euclideanProductChart 1 y).2 →
      0 < (euclideanProductChart 1 (F y)).2)
    (hneg : ∀ y ∈ U, (euclideanProductChart 1 y).2 < 0 →
      (euclideanProductChart 1 (F y)).2 < 0) :
    IsPLCirclePositive (frontier P) f ↔
      embeddingOrientationParity hU hF hFi ⟨0, hU0⟩ = 0 := by
  have hzero : euclideanProductPoint 1 (0 : Plane) 0 = 0 := by simp [euclideanProductPoint]
  have hpoint : euclideanProductPoint 1 (0 : Plane) 0 ∈ U := hzero.symm ▸ hU0
  simpa only [hzero] using isPLCirclePositive_iff_halfspace_orientationParity_eq_zero_at
    hP hf hfi hB hS hP0 hU hF hFi hpoint htrace hpos hneg

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLBall.exists_boundary_disk_trace_chart
    {Y D : Set E3} (hY : IsPLBall 3 Y) (hD : IsPLBall 2 D) (hDY : D ⊆ frontier Y) :
    ∃ (A : Set Plane) (p : E3 → Plane) (c : OpenPartialHomeomorph E3 (Plane × ℝ)),
      IsPLBall 2 A ∧ IsPLHomeomorphOn p D A ∧ D ⊆ c.source ∧
      (∀ x, p x = (c x).1) ∧
      (∀ x ∈ c.source, x ∈ frontier Y ↔ (c x).2 = 0) ∧
      ∀ x ∈ c.source, x ∈ Y ↔ 0 ≤ (c x).2 := by
  obtain ⟨c, hDc, -, hc, -, hcfr, hcY⟩ :=
    hY.exists_openPartialHomeomorph_boundary_disk_plane hD hDY isOpen_univ (subset_univ D)
  let p : E3 → Plane := fun x => (c x).1
  have hcp : IsPiecewiseAffineOn c D := hc.mono_of_isPolyhedron hD.isPolyhedron hDc
  have hp : IsPiecewiseAffineOn p D := by
    have h := (isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ Plane ℝ).toAffineMap
      isOpen_univ).comp hcp
    rw [preimage_univ, inter_univ] at h
    exact h.congr fun _ _ => rfl
  have hpi : InjOn p D := by
    intro x hx y hy hxy
    apply c.injOn (hDc hx) (hDc hy)
    exact Prod.ext hxy (((hcfr x (hDc hx)).mp (hDY hx)).trans
      ((hcfr y (hDc hy)).mp (hDY hy)).symm)
  have hpl : IsPLHomeomorphOn p D (p '' D) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD.isPolyhedron hp hpi.bijOn_image
  exact ⟨p '' D, p, c, hD.of_isPLHomeomorphOn hpl, hpl, hDc, fun _ => rfl, hcfr, hcY⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isPLCirclePositive_iff_orientationParity_eq_zero_of_ball_pair
    {P Q D : Set E3} (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q)
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : P ∩ Q = D) (hDP : D ⊆ frontier P) (hDQ : D ⊆ frontier Q)
    {K : E3 → E3} (hK : IsPLHomeomorphOn K (P ∪ Q) (P ∪ Q))
    (hKP : K '' P = P) (hKQ : K '' Q = Q) {z : E3} (hz : z ∈ interior (P ∪ Q)) :
    IsPLCirclePositive (r '' stdSimplexBoundary 2) K ↔
      embeddingOrientationParity isOpen_interior
        (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
        (hK.bijOn.injOn.mono interior_subset) ⟨z, hz⟩ = 0 := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hDU : D ⊆ P ∪ Q := fun _ hx => Or.inl (hP.isPolyhedron.isClosed.frontier_subset (hDP hx))
  have hKD : K '' D = D := by
    rw [← hmeet, hK.bijOn.injOn.image_inter subset_union_left subset_union_right, hKP, hKQ]
  have hKdisk : IsPLHomeomorphOn K D D := by
    have h := hK.restrict hD.isPolyhedron hDU
    rwa [hKD] at h
  have hKball : IsPLHomeomorphOn K P P := by
    have h := hK.restrict hP.isPolyhedron subset_union_left
    rwa [hKP] at h
  have hKfr : K '' frontier P = frontier P :=
    hKball.image_frontier rfl hP.isPolyhedron.isClosed hP.isPolyhedron.isClosed
  let J := r '' stdSimplexBoundary 2
  have hJD : J ⊆ D := image_subset_iff.mpr fun _ hx => hr.bijOn.mapsTo hx.1
  have hKJ : K '' J = J := by
    simpa only [J, image_comp] using (hr.trans hKdisk).image_stdSimplexBoundary_congr hr
  have hKo : K '' (D \ J) = D \ J := by
    rw [hKdisk.bijOn.injOn.image_sdiff_subset hJD, hKD, hKJ]
  have hKmem {T : Set E3} (hTU : T ⊆ P ∪ Q) (hKT : K '' T = T)
      {x : E3} (hx : x ∈ P ∪ Q) : K x ∈ T ↔ x ∈ T := by
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := hKT.symm ▸ h
      exact hK.bijOn.injOn (hTU hy) hx he ▸ hy
    · intro h
      exact hKT ▸ mem_image_of_mem K h
  have hBo : IsPLBall 3 (P ∪ Q) := isPLBall_union_of_inter_isPLBall_two hP hQ
    (hmeet.symm ▸ hD) (hmeet.symm ▸ hDP) (hmeet.symm ▸ hDQ)
  have hDo : D \ J ⊆ interior (P ∪ Q) :=
    sdiff_subset_interior_union_of_inter_eq hP hQ hr hmeet hDP hDQ
  have hDc := hr.isConnected_sdiff_image_stdSimplexBoundary
  obtain ⟨y, hy⟩ := hDc.nonempty
  have hyO := hDo hy
  have hKy : K y ∈ D \ J := hKo ▸ mem_image_of_mem K hy
  obtain ⟨A, p, c, hA, hp, hDcsource, hpc, hcfr, hcP⟩ :=
    hP.exists_boundary_disk_trace_chart hD hDP
  let C : OpenPartialHomeomorph E3 E3 :=
    c ≫ₕ (euclideanProductChart 1).symm.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph
  have hcoord (x : E3) : euclideanProductChart 1 (C x) = c x :=
    (euclideanProductChart 1).apply_symm_apply (c x)
  have hDC : D ⊆ C.source := fun _ hx => ⟨hDcsource hx, mem_univ _⟩
  have hCval {x : E3} (hx : x ∈ D) : C x = euclideanProductPoint 1 (p x) 0 := by
    apply (euclideanProductChart 1).injective
    change euclideanProductChart 1 (C x) =
      euclideanProductChart 1 ((euclideanProductChart 1).symm (p x, 0))
    rw [hcoord, (euclideanProductChart 1).apply_symm_apply]
    exact Prod.ext (hpc x).symm ((hcfr x (hDcsource hx)).mp (hDP hx))
  have hpJ : p '' J = frontier A := by
    simpa only [J, image_comp] using (hr.trans hp).image_stdSimplexBoundary
  have hpo : p '' (D \ J) = interior A := by
    rw [hp.bijOn.injOn.image_sdiff_subset hJD, hp.image_eq, hpJ, self_sdiff_frontier]
  let f := p ∘ K ∘ Function.invFunOn p D
  have hf : IsPLHomeomorphOn f A A := (hp.symm.trans hKdisk).trans hp
  have hfB : MapsTo f (interior A) (interior A) :=
    fun _ hx => (hf.image_interior rfl) ▸ mem_image_of_mem f hx
  have hffr : f '' frontier A = frontier A :=
    hf.image_frontier rfl hA.isPolyhedron.isClosed hA.isPolyhedron.isClosed
  have hfS : BijOn f (frontier A) (frontier A) :=
    ⟨fun _ hx => hffr ▸ mem_image_of_mem f hx,
      hf.bijOn.injOn.mono hA.isPolyhedron.isClosed.frontier_subset, hffr.ge⟩
  obtain ⟨H, hHs, -, hH⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn
    (E := E3) isOpen_interior (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
      (hK.bijOn.injOn.mono interior_subset)
  let F := C.symm ≫ₕ (H ≫ₕ C)
  have hCy : C y ∈ F.source := by
    refine ⟨C.map_source (hDC hy.1), ?_⟩
    change C.symm (C y) ∈ (H ≫ₕ C).source
    rw [C.left_inv (hDC hy.1)]
    exact ⟨by change y ∈ H.source; rw [hHs]; exact hyO,
      by change H y ∈ C.source; rw [hH]; exact hDC hKy.1⟩
  have hpoint : euclideanProductPoint 1 (p y) 0 ∈ F.source := hCval hy.1 ▸ hCy
  have hnormal (v : E3) (hv : v ∈ F.source) :
      (0 ≤ (euclideanProductChart 1 (F v)).2 ↔ 0 ≤ (euclideanProductChart 1 v).2) ∧
      ((euclideanProductChart 1 (F v)).2 = 0 ↔ (euclideanProductChart 1 v).2 = 0) := by
    let x := C.symm v
    have hxc : x ∈ c.source := (C.map_target hv.1).1
    have hKxc : K x ∈ c.source := by
      have h : H x ∈ c.source := hv.2.2.1
      rwa [hH] at h
    have hxU : x ∈ P ∪ Q := interior_subset (hHs ▸ hv.2.1)
    have hin : euclideanProductChart 1 v = c x := by rw [← C.right_inv hv.1, hcoord]
    have hout : euclideanProductChart 1 (F v) = c (K x) := by
      change euclideanProductChart 1 (C (H x)) = _
      rw [hcoord, hH]
    rw [hin, hout, ← hcP _ hKxc, ← hcP _ hxc, ← hcfr _ hKxc, ← hcfr _ hxc]
    exact ⟨hKmem subset_union_left hKP hxU,
      hKmem (hP.isPolyhedron.isClosed.frontier_subset.trans subset_union_left) hKfr hxU⟩
  have htrace : ∀ v ∈ F.source, (euclideanProductChart 1 v).2 = 0 →
      F v = euclideanProductPoint 1 (f (euclideanProductChart 1 v).1) 0 := by
    intro v hv hv0
    let x := C.symm v
    have hxc : x ∈ c.source := (C.map_target hv.1).1
    have hxO : x ∈ interior (P ∪ Q) := hHs ▸ hv.2.1
    have hin : euclideanProductChart 1 v = c x := by rw [← C.right_inv hv.1, hcoord]
    have hxfr : x ∈ frontier P := (hcfr x hxc).mpr (by rwa [← hin])
    have hxQ : x ∈ Q := by
      by_contra hxQ
      apply hxfr.2
      refine interior_maximal (t := interior (P ∪ Q) ∩ Qᶜ) (fun t ht => ?_)
        (isOpen_interior.inter hQ.isPolyhedron.isClosed.isOpen_compl) ⟨hxO, hxQ⟩
      exact (interior_subset ht.1).resolve_right ht.2
    have hxD : x ∈ D := hmeet ▸ ⟨hP.isPolyhedron.isClosed.frontier_subset hxfr, hxQ⟩
    have hKxD : K x ∈ D := hKD ▸ mem_image_of_mem K hxD
    have hpx : (euclideanProductChart 1 v).1 = p x := by rw [hin, hpc]
    change C (H x) = _
    rw [hH, hCval hKxD, hpx]
    congr 1
    change p (K x) = p (K (Function.invFunOn p D (p x)))
    rw [hp.bijOn.invOn_invFunOn.1 hxD]
  have hpos : ∀ v ∈ F.source, 0 < (euclideanProductChart 1 v).2 →
      0 < (euclideanProductChart 1 (F v)).2 := by
    intro v hv hvpos
    have hn := (hnormal v hv).1.mpr (le_of_lt hvpos)
    have hne : (euclideanProductChart 1 (F v)).2 ≠ 0 :=
      fun he => (ne_of_gt hvpos) ((hnormal v hv).2.mp he)
    exact lt_of_le_of_ne hn hne.symm
  have hneg : ∀ v ∈ F.source, (euclideanProductChart 1 v).2 < 0 →
      (euclideanProductChart 1 (F v)).2 < 0 := by
    intro v hv hvneg
    exact lt_of_not_ge fun he => (not_le_of_gt hvneg) ((hnormal v hv).1.mp he)
  have hlocal := isPLCirclePositive_iff_halfspace_orientationParity_eq_zero_at hA
    hf.isPiecewiseAffineOn.continuousOn hf.bijOn.injOn hfB hfS
    (hpo ▸ mem_image_of_mem p hy) F.open_source F.continuousOn F.injOn hpoint htrace hpos hneg
  have hcircle : IsPLCirclePositive (frontier A) f ↔ IsPLCirclePositive J K := by
    rw [← hpJ]
    exact hp.isPLCirclePositive_conj_iff hJD (fun _ hx => hKJ ▸ mem_image_of_mem K hx)
  let a := OpenPartialHomeomorph.refl E3
  have hyH : y ∈ H.source := hHs ▸ hyO
  have hHy : H y ∈ D \ J := by rwa [hH]
  have hrel := chartOrientationParity_relative_eq_of_isPreconnected H a C hDc.isPreconnected
    (fun _ _ => mem_univ _) (fun _ hx => hDC hx.1) y hyH hy hHy
  have hleft : chartOrientationParity a (H ≫ₕ a) y (mem_univ _) ⟨hyH, mem_univ _⟩ =
      embeddingOrientationParity isOpen_interior
        (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
        (hK.bijOn.injOn.mono interior_subset) ⟨y, hyO⟩ := by
    unfold chartOrientationParity
    exact embeddingOrientationParity_congr _ _ _ _ _ _ _ _ (Filter.Eventually.of_forall hH)
  have hright : chartOrientationParity C (H ≫ₕ C) y (hDC hy.1)
      ⟨hyH, by change H y ∈ C.source; rw [hH]; exact hDC hKy.1⟩ =
      embeddingOrientationParity F.open_source F.continuousOn F.injOn
        ⟨euclideanProductPoint 1 (p y) 0, hpoint⟩ := by
    unfold chartOrientationParity
    congr 1
    exact Subtype.ext (hCval hy.1)
  have hsame := embeddingOrientationParity_eq_of_isPreconnected isOpen_interior
    (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
    (hK.bijOn.injOn.mono interior_subset)
    (hBo.isConnected_interior_of_finrank (by simp)).isPreconnected (Subset.refl _) hyO hz
  rw [hleft, hright] at hrel
  exact hcircle.symm.trans (hlocal.trans (by rw [← hrel, hsame]))

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

theorem IsPLHomeomorphInto.isPLHomeomorphOn_chart_conjugate
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {S : Set M} {K : M → M} (hK : IsPLHomeomorphInto n K S) (hKim : K '' S = S)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ (plGroupoid n).maximalAtlas M) (hSc : S ⊆ c.source)
    (hB : IsPolyhedron (c '' S)) :
    IsPLHomeomorphOn (c ∘ K ∘ c.symm) (c '' S) (c '' S) := by
  have hBt : c '' S ⊆ c.target := image_subset_iff.mpr fun _ hx => c.map_source (hSc hx)
  have hback := c.symm_image_image_of_subset_source hSc
  have hi := isPLHomeomorphInto_symm_of_mem_maximalAtlas hc hB hBt
  have him : MapsTo c.symm (c '' S) S := fun _ hx => hback ▸ mem_image_of_mem c.symm hx
  have hKm : MapsTo K S S := fun _ hx => hKim ▸ mem_image_of_mem K hx
  have hci : IsPLOn n n c S := by
    rw [← hback]
    exact hi.isPLOn_inverse fun _ hx => c.right_inv (hBt hx)
  have hpl : IsPiecewiseAffineOn (c ∘ K ∘ c.symm) (c '' S) :=
    isPLOn_iff_isPiecewiseAffineOn.mp
      (hci.comp_of_mapsTo (hK.isPLOn.comp_of_mapsTo hi.isPLOn him) (hKm.comp him))
  have hbi : BijOn c.symm (c '' S) S := ⟨him, c.symm.injOn.mono hBt, hback.ge⟩
  have hbK : BijOn K S S := ⟨hKm, hK.injOn, hKim.ge⟩
  have hbc : BijOn c S (c '' S) := (c.injOn.mono hSc).bijOn_image
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hB hpl (hbc.comp (hbK.comp hbi))

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

theorem isPLCirclePositive_chart_iff_chartOrientationParity_eq_zero_of_cell_pair
    {P PB Q QB D J : Set M} (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hD : IsPLCellOn 2 D J) (hmeet : P ∩ Q = D) (hDP : D ⊆ PB) (hDQ : D ⊆ QB)
    {K : M → M} (hK : IsPLHomeomorphInto 3 K (P ∪ Q)) (hKim : K '' (P ∪ Q) = P ∪ Q)
    (hKP : K '' P = P) (hKQ : K '' Q = Q)
    {c : OpenPartialHomeomorph M E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M)
    (hPc : P ⊆ c.source) (hQc : Q ⊆ c.source)
    (L : OpenPartialHomeomorph M M) (hLs : L.source = interior (P ∪ Q))
    (hL : ∀ x, L x = K x) {y : M} (hy : y ∈ L.source)
    (hyc : y ∈ c.source) (hLyc : L y ∈ c.source) :
    IsPLCirclePositive (c '' J) (c ∘ K ∘ c.symm) ↔
      chartOrientationParity c (L ≫ₕ c) y hyc ⟨hy, hLyc⟩ = 0 := by
  have hSc := union_subset hPc hQc
  have hDc : D ⊆ c.source := (hDP.trans hP.boundary_subset).trans hPc
  obtain ⟨hP₀, hPB₀⟩ := hP.isPLBall_image_chart hc hPc
  obtain ⟨hQ₀, hQB₀⟩ := hQ.isPLBall_image_chart hc hQc
  obtain ⟨r, hr, hJ₀⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hmeet₀ : c '' P ∩ c '' Q = c '' D := by
    rw [← c.injOn.image_inter hPc hQc, hmeet]
  have hDP₀ : c '' D ⊆ frontier (c '' P) := by rw [← hPB₀]; exact image_mono hDP
  have hDQ₀ : c '' D ⊆ frontier (c '' Q) := by rw [← hQB₀]; exact image_mono hDQ
  have hpoly : IsPolyhedron (c '' (P ∪ Q)) := by
    rw [image_union]
    exact hP₀.isPolyhedron.union hQ₀.isPolyhedron
  let k := c ∘ K ∘ c.symm
  have hk := hK.isPLHomeomorphOn_chart_conjugate hKim hc hSc hpoly
  rw [image_union] at hk
  have hkeq : EqOn (k ∘ c) (c ∘ K) (P ∪ Q) := by
    intro x hx
    change c (K (c.symm (c x))) = c (K x)
    rw [c.left_inv (hSc hx)]
  have hkP : k '' (c '' P) = c '' P := by
    rw [← image_comp, (hkeq.mono subset_union_left).image_eq, image_comp, hKP]
  have hkQ : k '' (c '' Q) = c '' Q := by
    rw [← image_comp, (hkeq.mono subset_union_right).image_eq, image_comp, hKQ]
  have hyO : y ∈ interior (P ∪ Q) := hLs ▸ hy
  have himage : c '' interior (P ∪ Q) ⊆ interior (c '' (P ∪ Q)) :=
    interior_maximal (image_mono interior_subset)
      (c.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hSc))
  have hcyO : c y ∈ interior (c '' P ∪ c '' Q) := by
    rw [← image_union]
    exact himage ⟨y, hyO, rfl⟩
  have hlocal := isPLCirclePositive_iff_orientationParity_eq_zero_of_ball_pair
    hP₀ hQ₀ hr hmeet₀ hDP₀ hDQ₀ hk hkP hkQ hcyO
  have hpar : chartOrientationParity c (L ≫ₕ c) y hyc ⟨hy, hLyc⟩ =
      embeddingOrientationParity isOpen_interior
        (hk.isPiecewiseAffineOn.continuousOn.mono interior_subset)
        (hk.bijOn.injOn.mono interior_subset) ⟨c y, hcyO⟩ := by
    unfold chartOrientationParity
    apply embeddingOrientationParity_congr
    exact Filter.Eventually.of_forall fun x => congrArg c (hL (c.symm x))
  rw [hJ₀]
  exact hlocal.trans (by rw [hpar])

end DifferentialGeometry.Topology.PiecewiseLinear

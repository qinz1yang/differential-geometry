/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.LocalDegree.BoundarySphereDegree
public import DifferentialGeometry.Topology.LocalDegree.CompactSupportOrientation
public import DifferentialGeometry.Topology.LocalDegree.HomeomorphConjugation
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleDegreeOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.HoledSphereExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.JordanDiskPasting

@[expose] public section

section

open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => sphere (0 : Plane) 1

theorem isPLCirclePositive_unitSphere_iff_localDegree_eq_one
    {f : Plane → Plane} (h : IsolatingRadius f 0 1) (hb : BijOn f S1 S1) :
    IsPLCirclePositive S1 f ↔ euclideanLocalDegree f 0 ⟨1, h⟩ = 1 := by
  let g : loopCircle → Plane := fun θ => planarCircleParam θ
  have hgc : Continuous g := continuous_subtype_val.comp planarCircleParam.continuous
  have hgb : BijOn g univ S1 := by
    refine ⟨fun θ _ => (planarCircleParam θ).2, ?_, ?_⟩
    · intro a _ b _ hab
      exact planarCircleParam.injective (Subtype.ext hab)
    · intro z hz
      refine ⟨planarCircleParam.symm ⟨z, hz⟩, mem_univ _, ?_⟩
      exact congrArg Subtype.val (planarCircleParam.apply_symm_apply ⟨z, hz⟩)
  have hfc : ContinuousOn f S1 := h.continuousOn.mono sphere_subset_closedBall
  have heq : (circleSphereHomeomorph hgc hgb hfc hb).toHomotopyEquiv.toFun =
      h.boundarySphereMap hb.mapsTo := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    have hval := circleConj_spec hgb hb.mapsTo (planarCircleParam.symm z)
    change (planarCircleParam (circleConj g f (planarCircleParam.symm z)) : Plane) =
      f (planarCircleParam (planarCircleParam.symm z)) at hval
    rw [planarCircleParam.apply_symm_apply] at hval
    exact hval
  rw [isPLCirclePositive_iff_euclideanSphereDegree_eq_one hgc hgb hfc hb, heq,
    euclideanLocalDegree_eq_boundarySphereDegree h hb.mapsTo]

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : Plane) 1
local notation "S1" => sphere (0 : Plane) 1

theorem isPLCirclePositive_iff_localDegree_sub_eq_one
    {f : Plane → Plane} (hf : ContinuousOn f D) (hinj : InjOn f D)
    (hB : MapsTo f B B) (hS : BijOn f S1 S1) {x : Plane} (hx : x ∈ B) :
    IsPLCirclePositive S1 f ↔
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn isOpen_ball (hf.mono ball_subset_closedBall)
          (hinj.mono ball_subset_closedBall) hx) = 1 := by
  have h0 : (0 : Plane) ∈ B := mem_ball_self (by norm_num)
  obtain ⟨H, -, hfix, hmove⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl
    isOpen_ball (convex_ball (0 : Plane) 1).isPreconnected (hB h0) h0
  let F : Plane → Plane := H ∘ f
  have hF0 : F 0 = 0 := hmove
  have hR : IsolatingRadius F 0 1 := {
    pos := by norm_num
    continuousOn := H.continuous.comp_continuousOn hf
    zero_iff := fun z hz => by
      constructor
      · intro hz0
        exact hinj hz (mem_closedBall_self (by norm_num))
          (H.injective (hz0.trans hmove.symm))
      · intro hzero
        simpa only [hzero] using hF0 }
  have hEq : EqOn F f S1 := by
    intro z hz
    change H (f z) = f z
    apply hfix
    have hs := hS.mapsTo hz
    rw [mem_sphere_zero_iff_norm] at hs
    rw [mem_compl_iff, mem_ball_zero_iff, hs]
    exact lt_irrefl 1
  have hFS : BijOn F S1 S1 := hS.congr hEq.symm
  have hFixD : EqOn H id Dᶜ :=
    hfix.mono (compl_subset_compl.mpr ball_subset_closedBall)
  have hHdeg := euclideanLocalDegree_sub_eq_one_of_eqOn_compl_isCompact
    H.continuous H.injective (isCompact_closedBall 0 1) hFixD (f 0)
  have hcomp := euclideanLocalDegree_sub_comp_of_injOn isOpen_ball isOpen_univ
    (hf.mono ball_subset_closedBall) (hinj.mono ball_subset_closedBall)
    H.continuous.continuousOn H.injective.injOn (mapsTo_univ f B) h0
  rw [hHdeg, mul_one] at hcomp
  have hFdeg : euclideanLocalDegree F 0 ⟨1, hR⟩ =
      euclideanLocalDegree (fun z => f z - f 0) 0
        (isolatedZero_sub_of_injOn isOpen_ball (hf.mono ball_subset_closedBall)
          (hinj.mono ball_subset_closedBall) h0) := by
    simpa only [F, Function.comp_def, hmove, sub_zero] using hcomp
  have hconst := euclideanLocalDegree_sub_eq_of_injOn isOpen_ball
    (convex_ball (0 : Plane) 1).isPreconnected
    (hf.mono ball_subset_closedBall) (hinj.mono ball_subset_closedBall) h0 hx
  have hpos : IsPLCirclePositive S1 f ↔ IsPLCirclePositive S1 F :=
    ⟨fun h => h.of_eqOn hEq, fun h => h.of_eqOn hEq.symm⟩
  rw [hpos, isPLCirclePositive_unitSphere_iff_localDegree_eq_one hR hFS, hFdeg, hconst]

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D1" => closedBall (0 : Plane) 1
local notation "B1" => ball (0 : Plane) 1
local notation "S1" => sphere (0 : Plane) 1

theorem isPLCirclePositive_frontier_iff_orientationParity_eq_zero
    {P : Set Plane} (hP : IsPLBall 2 P) {f : Plane → Plane}
    (hf : ContinuousOn f P) (hfi : InjOn f P)
    (hB : MapsTo f (interior P) (interior P)) (hS : BijOn f (frontier P) (frontier P))
    {x : Plane} (hx : x ∈ interior P) :
    IsPLCirclePositive (frontier P) f ↔
      embeddingOrientationParity isOpen_interior (hf.mono interior_subset)
        (hfi.mono interior_subset) ⟨x, hx⟩ = 0 := by
  obtain ⟨e, heS, heP, heB⟩ := exists_homeomorph_image_closure_inside_eq_closedBall
    (isJordanCurve_of_isPLSphere_one hP.isPLSphere_frontier)
  rw [← hP.interior_eq_inside_frontier, hP.closure_interior] at heP
  rw [← hP.interior_eq_inside_frontier] at heB
  have hback (T T' : Set Plane) (hTT' : e '' T = T') : MapsTo e.symm T' T := by
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := hTT'.symm.subset hy
    rwa [e.symm_apply_apply]
  have hPS : BijOn e (frontier P) S1 := by
    rw [← heS]
    exact e.injective.injOn.bijOn_image
  have hSP : BijOn e.symm S1 (frontier P) :=
    ⟨hback _ _ heS, e.symm.injective.injOn,
      fun z hz => ⟨e z, hPS.mapsTo hz, e.symm_apply_apply z⟩⟩
  let g : Plane → Plane := e ∘ f ∘ e.symm
  have hg : ContinuousOn g D1 := e.continuous.comp_continuousOn
    (hf.comp e.symm.continuous.continuousOn (hback _ _ heP))
  have hgi : InjOn g D1 := fun y hy z hz hyz =>
    e.symm.injective (hfi (hback _ _ heP hy) (hback _ _ heP hz) (e.injective hyz))
  have hgB : MapsTo g B1 B1 := by
    intro y hy
    rw [← heB]
    exact ⟨f (e.symm y), hB (hback _ _ heB hy), rfl⟩
  have hgS : BijOn g S1 S1 := hPS.comp (hS.comp hSP)
  have hyB : e x ∈ B1 := heB ▸ mem_image_of_mem e hx
  have hpos : IsPLCirclePositive (frontier P) f ↔ IsPLCirclePositive S1 g := by
    constructor
    · intro hp
      have hp' := hp.conj hS.mapsTo e.continuous.continuousOn hPS
      apply hp'.of_eqOn
      intro y hy
      have hi : Function.invFunOn e (frontier P) y = e.symm y :=
        e.injective ((hPS.invOn_invFunOn.2 hy).trans (e.apply_symm_apply y).symm)
      exact congrArg (fun z => e (f z)) hi.symm
    · intro hp
      have hp' := hp.conj hgS.mapsTo e.symm.continuous.continuousOn hSP
      apply hp'.of_eqOn
      intro y hy
      have hi : Function.invFunOn e.symm S1 y = e y :=
        e.symm.injective ((hSP.invOn_invFunOn.2 hy).trans (e.symm_apply_apply y).symm)
      simp only [Function.comp_apply, hi, g, e.symm_apply_apply]
  have hgV : ContinuousOn g (e.symm ⁻¹' interior P) :=
    e.continuous.comp_continuousOn
      ((hf.mono interior_subset).comp e.symm.continuous.continuousOn (fun _ hz => hz))
  have hgiV : InjOn g (e.symm ⁻¹' interior P) := fun y hy z hz hyz =>
    e.symm.injective (hfi (interior_subset hy) (interior_subset hz) (e.injective hyz))
  have hyV : e x ∈ e.symm ⁻¹' interior P := by
    simpa only [mem_preimage, e.symm_apply_apply] using hx
  have hconj : embeddingOrientationParity (isOpen_interior.preimage e.symm.continuous)
      hgV hgiV ⟨e x, hyV⟩ =
      embeddingOrientationParity isOpen_interior (hf.mono interior_subset)
        (hfi.mono interior_subset) ⟨x, hx⟩ :=
    embeddingOrientationParity_conj_homeomorph e isOpen_interior
      (hf.mono interior_subset) (hfi.mono interior_subset) ⟨x, hx⟩
  have hrestrict := embeddingOrientationParity_congr isOpen_ball
    (isOpen_interior.preimage e.symm.continuous)
    (hg.mono ball_subset_closedBall) (hgi.mono ball_subset_closedBall)
    hgV hgiV hyB hyV Filter.EventuallyEq.rfl
  have hround := (isPLCirclePositive_iff_localDegree_sub_eq_one hg hgi hgB hgS hyB).trans
    (embeddingOrientationParity_eq_zero_iff isOpen_ball
      (hg.mono ball_subset_closedBall) (hgi.mono ball_subset_closedBall) ⟨e x, hyB⟩).symm
  rw [hpos, hround, hrestrict, hconj]

end DifferentialGeometry.Topology.PiecewiseLinear

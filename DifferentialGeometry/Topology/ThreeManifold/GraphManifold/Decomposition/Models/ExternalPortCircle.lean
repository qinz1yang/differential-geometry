module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionComplexNorm
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCircleChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCusps
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance carrierChartsCircle :
    ChartedSpace (EuclideanHalfSpace 3) ExternalPortCusps.carrierW.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) (productSet.{0} 2)
  exact inferInstance

local instance carrierSmoothCircle : IsManifold (𝓡∂ 3) ∞ ExternalPortCusps.carrierW.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ (productSet.{0} 2)
  exact inferInstance

def circleBaseOpens : TopologicalSpace.Opens E2 :=
  ⟨{w | 5 / 4 < ‖w‖ ∧ ‖w‖ < 9 / 4},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

def circleDomain : TopologicalSpace.Opens ExternalPortCusps.carrierW.Carrier :=
  ⟨{x | 5 / 4 < ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x < 9 / 4},
    (isOpen_lt continuous_const ExternalPortCusps.continuous_rad).inter
      (isOpen_lt ExternalPortCusps.continuous_rad continuous_const)⟩

theorem mem_circleDomain {x : ExternalPortCusps.carrierW.Carrier} :
    x ∈ circleDomain ↔ 5 / 4 < ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x < 9 / 4 :=
  Iff.rfl

def circlePoint (w : circleBaseOpens) (θ : Circle) : ExternalPortCusps.carrierW.Carrier :=
  ⟨(ULift.up (Analysis.Elliptic.Euclidean.cplxEquiv.symm w.val), θ), by
    have hw := w.2
    change 5 / 4 < ‖w.val‖ ∧ ‖w.val‖ < 9 / 4 at hw
    apply (mem_planarSet_iff (Or.inl rfl) _).mpr
    apply (mem_planarModel_two _).mpr
    change ‖Analysis.Elliptic.Euclidean.cplxEquiv.symm w.val‖ ≤ 3 ∧ 1 / 2 ≤ ‖Analysis.Elliptic.Euclidean.cplxEquiv.symm w.val‖
    rw [DifferentialGeometry.Analysis.norm_cplxEquiv_symm]
    constructor <;> linarith [hw.1, hw.2]⟩

theorem rad_circlePoint (w : circleBaseOpens) (θ : Circle) :
    ExternalPortCusps.rad (circlePoint w θ) = ‖w.val‖ :=
  DifferentialGeometry.Analysis.norm_cplxEquiv_symm w.val

theorem circlePoint_mem (w : circleBaseOpens) (θ : Circle) :
    circlePoint w θ ∈ circleDomain := by
  rw [mem_circleDomain, rad_circlePoint]
  exact w.2

def circleTrivMap (x : circleDomain) : circleBaseOpens × Circle :=
  (⟨Analysis.Elliptic.Euclidean.cplxEquiv x.val.val.1.down, by
    have hx := x.2
    change 5 / 4 < ‖Analysis.Elliptic.Euclidean.cplxEquiv x.val.val.1.down‖ ∧ ‖Analysis.Elliptic.Euclidean.cplxEquiv x.val.val.1.down‖ < 9 / 4
    rw [Analysis.Elliptic.Euclidean.cplxEquiv.norm_map]
    exact hx⟩, x.val.val.2)

def circleTrivInv (q : circleBaseOpens × Circle) : circleDomain :=
  ⟨circlePoint q.1 q.2, circlePoint_mem q.1 q.2⟩

theorem circleTrivMap_smooth :
    ContMDiff (𝓡∂ 3) ((𝓡 2).prod (𝓡 1)) ∞ circleTrivMap := by
  have hval : ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞
      (fun x : circleDomain => x.val.val) :=
    ExternalPortBand.contMDiff_carrierVal.comp contMDiff_subtype_val
  have hz : ContMDiff (𝓡∂ 3) (𝓡 2) ∞
      (fun x : circleDomain => Analysis.Elliptic.Euclidean.cplxEquiv x.val.val.1.down) :=
    (Analysis.Elliptic.Euclidean.cplxEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
      (contMDiff_planeLift_down.comp (contMDiff_fst.comp hval)))
  refine ContMDiff.prodMk (fun x => ?_) (contMDiff_snd.comp hval)
  exact codRestr_contMDiffAt (V := circleBaseOpens)
    (f := fun x : circleDomain => Analysis.Elliptic.Euclidean.cplxEquiv x.val.val.1.down)
    (fun x => (circleTrivMap x).1.2) (hz x)

theorem circleTrivInv_smooth :
    ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡∂ 3) ∞ circleTrivInv := by
  have hp : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡∂ 3) ∞
      (fun q : circleBaseOpens × Circle => circlePoint q.1 q.2) := by
    apply ((productAtlas.{0} 2).contMDiff_iff_subtype_val _).mpr
    have hw : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (fun q : circleBaseOpens × Circle => Analysis.Elliptic.Euclidean.cplxEquiv.symm q.1.val) :=
      Analysis.Elliptic.Euclidean.cplxEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
        (contMDiff_subtype_val.comp contMDiff_fst)
    exact (contMDiff_planeLift_up.comp hw).prodMk contMDiff_snd
  intro q
  exact codRestr_contMDiffAt (V := circleDomain)
    (f := fun q : circleBaseOpens × Circle => circlePoint q.1 q.2)
    (fun q => circlePoint_mem q.1 q.2) (hp q)

def circleTriv :
    circleDomain ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡 1)⟯ (circleBaseOpens × Circle) where
  toFun := circleTrivMap
  invFun := circleTrivInv
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change ((ULift.up (Analysis.Elliptic.Euclidean.cplxEquiv.symm (Analysis.Elliptic.Euclidean.cplxEquiv x.val.val.1.down)), x.val.val.2) :
      PlaneLift.{0} × Circle) = x.val.val
    rw [LinearIsometryEquiv.symm_apply_apply]
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change Analysis.Elliptic.Euclidean.cplxEquiv (Analysis.Elliptic.Euclidean.cplxEquiv.symm q.1.val) = q.1.val
      exact LinearIsometryEquiv.apply_symm_apply _ _
    · rfl
  contMDiff_toFun := circleTrivMap_smooth
  contMDiff_invFun := circleTrivInv_smooth

def circleProj (x : circleDomain) : circleBaseOpens := (circleTriv x).1

theorem circleProj_val (x : circleDomain) :
    (circleProj x).val = Analysis.Elliptic.Euclidean.cplxEquiv x.val.val.1.down :=
  rfl

theorem contMDiff_circleProj : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ circleProj :=
  contMDiff_fst.comp circleTriv.contMDiff

theorem circleProj_submersion (x : circleDomain) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 2) circleProj x) := by
  have hΦ : MDifferentiableAt (𝓡∂ 3) ((𝓡 2).prod (𝓡 1)) circleTriv x :=
    circleTriv.contMDiff.mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) (𝓡 2)
      (Prod.fst : circleBaseOpens × Circle → circleBaseOpens) (circleTriv x) :=
    mdifferentiableAt_fst
  have h := mfderiv_comp x hfst hΦ
  change Surjective (mfderiv (𝓡∂ 3) (𝓡 2) (Prod.fst ∘ circleTriv) x)
  rw [h, mfderiv_fst]
  intro v
  obtain ⟨w, hw⟩ := (circleTriv.mfderivToContinuousLinearEquiv (by simp) x).surjective (v, 0)
  have hw' : mfderiv (𝓡∂ 3) ((𝓡 2).prod (𝓡 1)) circleTriv x w = (v, 0) := hw
  exact ⟨w, congrArg Prod.fst hw'⟩

def circleProjMap : C(circleDomain, circleBaseOpens) :=
  ⟨circleProj, contMDiff_circleProj.continuous⟩

def circleTrivTop :
    (TopologicalSpace.Opens.comap circleProjMap
        (⊤ : TopologicalSpace.Opens circleBaseOpens))
      ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡 1)⟯
        ((⊤ : TopologicalSpace.Opens circleBaseOpens) × Circle) :=
  (opensDiffeoOfForall (TopologicalSpace.Opens.comap circleProjMap ⊤)
    (fun _ => trivial)).trans (circleTriv.trans
    ((opensDiffeoOfForall ⊤ (fun _ => trivial)).symm.prodCongr
      (Diffeomorph.refl (𝓡 1) Circle ∞)))

theorem circleTrivTop_fst (x : TopologicalSpace.Opens.comap circleProjMap
    (⊤ : TopologicalSpace.Opens circleBaseOpens)) :
    ((circleTrivTop x).1).val = circleProj x.val :=
  rfl

def circleCbase : Set circleBaseOpens := {c | 3 / 2 ≤ ‖c.val‖ ∧ ‖c.val‖ ≤ 2}

theorem isCompact_circleCbase : IsCompact circleCbase := by
  have himg : Subtype.val '' circleCbase = {w : E2 | 3 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hc
    · intro hw
      exact ⟨⟨w, by
        change 5 / 4 < ‖w‖ ∧ ‖w‖ < 9 / 4
        constructor <;> linarith [hw.1, hw.2]⟩, hw, rfl⟩
  rw [Subtype.isCompact_iff, himg]
  have hset : {w : E2 | 3 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} =
      Metric.closedBall 0 2 ∩ {w | 3 / 2 ≤ ‖w‖} := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact and_comm
  rw [hset]
  exact (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const continuous_norm)

def extportCircle : CircleBundle ExternalPortCusps.carrierW where
  Base := circleBaseOpens
  domain := circleDomain
  domain_interior x hx :=
    ExternalPortCusps.mem_carrier_interior (by linarith [hx.1]) (by linarith [hx.2])
  proj := circleProjMap
  proj_smooth := contMDiff_circleProj
  proj_submersion := circleProj_submersion
  neighborhood _ := ⊤
  mem_neighborhood _ := trivial
  trivialization _ := circleTrivTop
  projection_trivialization _ x := circleTrivTop_fst x
  cbase := circleCbase
  cbase_compact := isCompact_circleCbase

theorem extportCircle_proj (x : circleDomain) :
    extportCircle.proj x = circleProj x :=
  rfl

theorem extportCircle_tube (V : Set circleBaseOpens) :
    extportCircle.tube V =
      {x : ExternalPortCusps.carrierW.Carrier | Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down ∈ Subtype.val '' V} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨circleProj y, hy, rfl⟩
  · rintro ⟨c, hc, hcx⟩
    have hx : x ∈ circleDomain := by
      rw [mem_circleDomain]
      have h := c.2
      change 5 / 4 < ‖c.val‖ ∧ ‖c.val‖ < 9 / 4 at h
      rw [hcx, Analysis.Elliptic.Euclidean.cplxEquiv.norm_map] at h
      exact h
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change circleProj ⟨x, hx⟩ ∈ V
    have he : circleProj ⟨x, hx⟩ = c := Subtype.ext hcx.symm
    rw [he]
    exact hc

theorem extportCircle_fibre (c : circleBaseOpens) :
    extportCircle.fibre c = {x : ExternalPortCusps.carrierW.Carrier | Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down = c.val} := by
  have h := extportCircle_tube {c}
  rw [image_singleton] at h
  exact h

theorem circlePoint_mem_fibre (c : circleBaseOpens) (θ : Circle) :
    circlePoint c θ ∈ extportCircle.fibre c := by
  rw [extportCircle_fibre]
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem rad_of_mem_fibre {c : circleBaseOpens} {x : ExternalPortCusps.carrierW.Carrier}
    (hx : x ∈ extportCircle.fibre c) : ExternalPortCusps.rad x = ‖c.val‖ := by
  rw [extportCircle_fibre] at hx
  change Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down = c.val at hx
  rw [← hx, Analysis.Elliptic.Euclidean.cplxEquiv.norm_map]
  rfl

theorem extportCircle_region :
    extportCircle.region = {x : ExternalPortCusps.carrierW.Carrier | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} := by
  have h := extportCircle_tube circleCbase
  refine h.trans ?_
  ext x
  constructor
  · rintro ⟨c, hc, hcx⟩
    have hr : ExternalPortCusps.rad x = ‖c.val‖ := by
      change ‖x.val.1.down‖ = _
      rw [← Analysis.Elliptic.Euclidean.cplxEquiv.norm_map, hcx]
    rw [Set.mem_ofPred_eq, hr]
    exact hc
  · intro hx
    refine ⟨⟨Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down, ?_⟩, ?_, rfl⟩
    · change 5 / 4 < ‖Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down‖ ∧ ‖Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down‖ < 9 / 4
      rw [Analysis.Elliptic.Euclidean.cplxEquiv.norm_map]
      change 5 / 4 < ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x < 9 / 4
      constructor <;> linarith [hx.1, hx.2]
    · change 3 / 2 ≤ ‖Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down‖ ∧ ‖Analysis.Elliptic.Euclidean.cplxEquiv x.val.1.down‖ ≤ 2
      rw [Analysis.Elliptic.Euclidean.cplxEquiv.norm_map]
      exact hx

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

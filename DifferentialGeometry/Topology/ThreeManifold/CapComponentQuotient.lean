module

public import Mathlib.Topology.Homeomorph.Quotient
public import DifferentialGeometry.Topology.Manifold.BallChartRestriction
public import DifferentialGeometry.Topology.Manifold.ClosedBall.BallChart
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CapAnnulusInterior
public import DifferentialGeometry.Topology.ThreeManifold.CutCapMarkedGraph
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallGluing
public import DifferentialGeometry.Topology.ThreeManifold.UncappingProjection
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem capBallChart_target_subset_componentSet (b : E.tubes.Boundary) :
    (E.capping.capBallChart b).chart.target ⊆ E.capped.componentSet (E.cutCapVertex b.1 b.2) := by
  rw [E.capping.capBallChart_target]
  rintro y ⟨x, _, rfl⟩
  exact E.capRange_subset_componentSet b.1 b.2 ⟨x, rfl⟩

def capComponentBallChart (b : E.tubes.Boundary) :
    OrientedBallChart (E.capped.component (E.cutCapVertex b.1 b.2)).toClosedOrientedManifold :=
  (E.capping.capBallChart b).component (E.cutCapVertex b.1 b.2)
    (E.capBallChart_target_subset_componentSet b)

@[simp] theorem capComponentBallChart_source (b : E.tubes.Boundary) :
    (E.capComponentBallChart b).chart.source = Metric.ball (0 : E3) 4 := by
  rw [capComponentBallChart, OrientedBallChart.component_source, E.capping.capBallChart_source]

@[simp] theorem capComponentBallChart_target (b : E.tubes.Boundary) :
    (E.capComponentBallChart b).chart.target =
      (Subtype.val : (E.capped.component (E.cutCapVertex b.1 b.2)).Carrier → E.capped.Carrier) ⁻¹'
        (E.capping.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1}) := by
  rw [capComponentBallChart, OrientedBallChart.component_target, E.capping.capBallChart_target]

theorem capComponentBallChart_apply (b : E.tubes.Boundary) {x : E3}
    (hx : x ∈ Metric.ball (0 : E3) 4) :
    ((E.capComponentBallChart b).chart x).val = (E.capping.capBallChart b).chart x := by
  apply OrientedBallChart.component_apply
  rwa [E.capping.capBallChart_source]

theorem capComponentBallChart_apply_closedBall (b : E.tubes.Boundary) {x : E3}
    (hx : x ∈ Metric.closedBall (0 : E3) 2) :
    ((E.capComponentBallChart b).chart x).val = (E.capping.capBallChart b).chart x :=
  E.capComponentBallChart_apply b (Metric.closedBall_subset_ball (by norm_num) hx)

theorem capComponentBallChart_image_closedBall (b : E.tubes.Boundary) :
    (Subtype.val : (E.capped.component (E.cutCapVertex b.1 b.2)).Carrier → E.capped.Carrier) ''
        ((E.capComponentBallChart b).chart '' Metric.closedBall (0 : E3) 2) =
      (E.capping.capBallChart b).chart '' Metric.closedBall (0 : E3) 2 := by
  erw [Set.image_image]
  apply Set.image_congr
  intro x hx
  exact E.capComponentBallChart_apply_closedBall b hx

theorem capComponentBallChart_signed_apply (b : E.tubes.Boundary) (x : E3)
    (hx : ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1) :
    ((E.capComponentBallChart b).chart x).val =
      E.capping.cap b ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x, hx.le⟩ := by
  have hx4 : x ∈ Metric.ball (0 : E3) 4 := by
    rw [mem_ball_zero_iff]
    rw [norm_smul, Real.norm_eq_abs] at hx
    have habs : |if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| = 1 / 4 := by
      cases b.2 <;> norm_num
    rw [habs] at hx
    linarith
  rw [E.capComponentBallChart_apply b hx4]
  exact E.capping.capBallChart_apply b x hx

end DifferentialGeometry.Topology.SphericalCutCapTransition
end

set_option autoImplicit false
noncomputable section
open Set Metric

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
abbrev CapComponentQuotient.E3 := EuclideanSpace ℝ (Fin 3)
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def capFlagMap (p : E.tubes.Index × Bool) (x : CapComponentQuotient.E3) :
    Σ K, (E.capped.component K).Carrier :=
  ThreeManifold.PairedBallGluing.flagMap E.capped.component E.cutCapVertex
    (fun e t => E.capComponentBallChart (e, t)) p x

private theorem capFlagMap_val (p : E.tubes.Index × Bool) (x : CapComponentQuotient.E3)
    (hx : x ∈ closedBall (0 : CapComponentQuotient.E3) 2) :
    E.capped.componentUnionHomeomorph (capFlagMap E p x) = (E.capping.capBallChart p).chart x :=
  E.capComponentBallChart_apply_closedBall p hx

theorem pairwise_disjoint_capComponentBallChart_image :
    Pairwise fun p q : E.tubes.Index × Bool =>
      Disjoint (ThreeManifold.PairedBallGluing.flagMap E.capped.component E.cutCapVertex
        (fun e t => E.capComponentBallChart (e, t)) p '' closedBall (0 : CapComponentQuotient.E3) 2)
      (ThreeManifold.PairedBallGluing.flagMap E.capped.component E.cutCapVertex
        (fun e t => E.capComponentBallChart (e, t)) q '' closedBall (0 : CapComponentQuotient.E3) 2) := by
  intro p q hpq
  rw [disjoint_left]
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  have h := congrArg E.capped.componentUnionHomeomorph (hyx.trans hzx.symm)
  change E.capped.componentUnionHomeomorph (capFlagMap E p y) =
    E.capped.componentUnionHomeomorph (capFlagMap E q z) at h
  rw [capFlagMap_val E p y hy, capFlagMap_val E q z hz] at h
  exact disjoint_left.mp (E.capping.pairwise_disjoint_capBallChart_closedBall hpq)
    ⟨y, hy, h⟩ ⟨z, hz, rfl⟩

theorem capFlagMap_holes (x : Σ K, (E.capped.component K).Carrier) :
    x ∈ ⋃ p, capFlagMap E p '' ball (0 : CapComponentQuotient.E3) 1 ↔
      E.capped.componentUnionHomeomorph x ∈
        ⋃ p, (E.capping.capBallChart p).chart '' ball (0 : CapComponentQuotient.E3) 1 := by
  have hball : ball (0 : CapComponentQuotient.E3) 1 ⊆ closedBall (0 : CapComponentQuotient.E3) 2 :=
    ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))
  constructor
  · intro hx
    obtain ⟨p, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨p, y, hy, (capFlagMap_val E p y (hball hy)).symm⟩
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨p, y, hy, E.capped.componentUnionHomeomorph.injective
      ((capFlagMap_val E p y (hball hy)).trans hyx)⟩

def puncturedCapComponentHomeomorph :
    (Σ K, ThreeManifold.PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun e t => E.capComponentBallChart (e, t)) K) ≃ₜ
    {x : E.capped.Carrier // x ∉ ⋃ p, (E.capping.capBallChart p).chart '' ball (0 : CapComponentQuotient.E3) 1} := by
  let X := fun K => ThreeManifold.PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
    (fun e t => E.capComponentBallChart (e, t)) K
  let Y := {x : E.capped.Carrier // x ∉
    ⋃ p, (E.capping.capBallChart p).chart '' ball (0 : CapComponentQuotient.E3) 1}
  letI : ∀ K, TopologicalSpace (X K) := fun K => inferInstanceAs
    (TopologicalSpace (ThreeManifold.PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun e t => E.capComponentBallChart (e, t)) K))
  let f : (Σ K, X K) → Y := fun x =>
    ⟨x.snd.val.val, fun h => x.snd.property ((capFlagMap_holes E ⟨x.fst, x.snd.val⟩).mpr h)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_sigma
    intro K
    have hinner : Continuous (fun x : X K => x.val) := continuous_subtype_val
    have houter : Continuous (fun x : (E.capped.component K).Carrier => x.val) :=
      continuous_subtype_val
    exact houter.comp hinner
  have hi : Function.Injective f := by
    rintro ⟨K, x⟩ ⟨L,y⟩ h
    have hval : x.val.val = y.val.val := congrArg Subtype.val h
    have hK : K = L := x.val.property.symm.trans
      ((congrArg ConnectedComponents.mk hval).trans y.val.property)
    subst L
    have hxy : x = y := Subtype.ext (Subtype.ext hval)
    subst y
    rfl
  have hs : Function.Surjective f := by
    intro y
    let K := ConnectedComponents.mk y.val
    let x : (E.capped.component K).Carrier := ⟨y.val, rfl⟩
    have hx : (⟨K, x⟩ : Σ K, (E.capped.component K).Carrier) ∉
        ⋃ p, capFlagMap E p '' ball (0 : CapComponentQuotient.E3) 1 := fun h => y.property
          ((capFlagMap_holes E ⟨K, x⟩).mp h)
    exact ⟨⟨K, ⟨x, hx⟩⟩, rfl⟩
  letI : ∀ K, CompactSpace (X K) := fun K => by
    apply (isCompact_iff_compactSpace (s := {x : (E.capped.component K).Carrier |
        (⟨K, x⟩ : Σ K, (E.capped.component K).Carrier) ∈
          ⋃ p, capFlagMap E p '' ball (0 : CapComponentQuotient.E3) 1}ᶜ)).mp
    apply IsClosed.isCompact
    have hopen : IsOpen {x : (E.capped.component K).Carrier |
        (⟨K, x⟩ : Σ K, (E.capped.component K).Carrier) ∈
          ⋃ p, capFlagMap E p '' ball (0 : CapComponentQuotient.E3) 1} := by
      have heq : {x : (E.capped.component K).Carrier |
          (⟨K, x⟩ : Σ K, (E.capped.component K).Carrier) ∈
            ⋃ p, capFlagMap E p '' ball (0 : CapComponentQuotient.E3) 1} =
          (Subtype.val : (E.capped.component K).Carrier → E.capped.Carrier) ⁻¹'
            (⋃ p, (E.capping.capBallChart p).chart '' ball (0 : CapComponentQuotient.E3) 1) := by
        ext x
        exact capFlagMap_holes E ⟨K, x⟩
      rw [heq]
      exact (isOpen_iUnion fun p => (E.capping.capBallChart
          p).toBallChart.isOpen_chart_image_ball).preimage
        continuous_subtype_val
    exact hopen.isClosed_compl
  let := E.capped.finite_components
  let := Fintype.ofFinite (ConnectedComponents E.capped.Carrier)
  exact IsHomeomorph.homeomorph f (isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hi, hs⟩)

@[simp] theorem puncturedCapComponentHomeomorph_val
    (x : Σ K, ThreeManifold.PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun e t => E.capComponentBallChart (e, t)) K) :
    (E.puncturedCapComponentHomeomorph x).val = x.snd.val.val := rfl

abbrev S2 := sphere (0 : CapComponentQuotient.E3) 1

abbrev CapComponentQuotient.hd := E.pairwise_disjoint_capComponentBallChart_image

theorem puncturedCapComponentHomeomorph_boundary (a : E.tubes.Index) (t : Bool) (z : S2) :
    E.puncturedCapComponentHomeomorph
      ⟨E.cutCapVertex a t, ThreeManifold.boundaryPoint E.capped.component E.cutCapVertex
        (fun a t => E.capComponentBallChart (a, t)) (CapComponentQuotient.hd E) a t z⟩ =
      E.capping.puncturedCapBoundary (a, t) z := by
  apply Subtype.ext
  exact (E.capComponentBallChart_apply_closedBall (a, t)
    (sphere_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num)) z.property)).trans
    (E.capping.puncturedCapBoundary_val (a, t) z).symm

theorem puncturedCapping_symm_boundary (a : E.tubes.Index) (t : Bool) (z : S2) :
    E.capping.puncturedCappingHomeomorph.symm (E.capping.puncturedCapBoundary (a, t) z) =
      E.capping.innerCapBoundary a t (if t then z else -z) :=
  E.capping.puncturedCappingHomeomorph.symm_apply_apply _

private theorem boundaryAttachment_apply (z : S2) : boundaryAttachment.val z = -z := rfl

def pairedBallUncappingHomeomorph :
    Quot (fun x y => ∃ a, ThreeManifold.seamRel E.capped.component E.cutCapVertex
      (fun a t => E.capComponentBallChart (a, t)) (CapComponentQuotient.hd E) a boundaryAttachment x y) ≃ₜ
      E.capping.UncappingQuotient := by
  let J := E.puncturedCapComponentHomeomorph.trans E.capping.puncturedCappingHomeomorph.symm
  have hB (a : E.tubes.Index) (t : Bool) (z : S2) :
      J ⟨E.cutCapVertex a t, ThreeManifold.boundaryPoint E.capped.component E.cutCapVertex
        (fun a t => E.capComponentBallChart (a, t)) (CapComponentQuotient.hd E) a t z⟩ =
      E.capping.innerCapBoundary a t (if t then z else -z) := by
    change E.capping.puncturedCappingHomeomorph.symm (E.puncturedCapComponentHomeomorph _) = _
    rw [puncturedCapComponentHomeomorph_boundary, puncturedCapping_symm_boundary]
  apply Homeomorph.Quot.congr J
  intro x y
  constructor
  · rintro ⟨a, z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a, -z, Or.inl ⟨hB a false z, by
        simpa only [ite_true, boundaryAttachment_apply] using
          hB a true (boundaryAttachment.val z)⟩⟩
    · exact ⟨a, -z, Or.inr ⟨hB a false z, by
        simpa only [ite_true, boundaryAttachment_apply] using
          hB a true (boundaryAttachment.val z)⟩⟩
  · rintro ⟨a, z, h | h⟩
    · refine ⟨a, -z, Or.inl ⟨J.injective ?_, J.injective ?_⟩⟩
      · exact h.1.trans (by simpa using (hB a false (-z)).symm)
      · exact h.2.trans (by simpa only [boundaryAttachment_apply, neg_neg, ite_true] using
          (hB a true (boundaryAttachment.val (-z))).symm)
    · refine ⟨a, -z, Or.inr ⟨J.injective ?_, J.injective ?_⟩⟩
      · exact h.1.trans (by simpa using (hB a false (-z)).symm)
      · exact h.2.trans (by simpa only [boundaryAttachment_apply, neg_neg, ite_true] using
          (hB a true (boundaryAttachment.val (-z))).symm)

@[simp] theorem pairedBallUncappingHomeomorph_mk
    (x : Σ K, ThreeManifold.PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun a t => E.capComponentBallChart (a, t)) K) :
    E.pairedBallUncappingHomeomorph (Quot.mk _ x) =
      E.capping.uncappingProjection (E.puncturedCapComponentHomeomorph x) := rfl

end DifferentialGeometry.Topology.SphericalCutCapTransition

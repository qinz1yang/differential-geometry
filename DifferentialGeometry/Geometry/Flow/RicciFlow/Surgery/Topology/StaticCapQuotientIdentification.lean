module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalCapChart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Analysis.Normed.Smul
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Defs.Prop
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def quotientEqvGenHomeomorph {α : Type*} [TopologicalSpace α] (r : α → α → Prop) :
    Quot r ≃ₜ Quot (Relation.EqvGen r) where
  toFun := Quot.lift (fun a => Quot.mk (Relation.EqvGen r) a)
    (fun a b h => Quot.sound (Relation.EqvGen.rel a b h))
  invFun := Quot.lift (fun a => Quot.mk r a) (fun a b h => Quot.eq.mpr h)
  left_inv := by rintro q; induction q using Quot.induction_on with | _ a => rfl
  right_inv := by rintro q; induction q using Quot.induction_on with | _ a => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

def capOneHomeomorphThreeBall :
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1} ≃ₜ Manifold.ThreeBall where
  toFun := fun x => ⟨x.1, by rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]; exact x.2⟩
  invFun := fun y => ⟨y.1, by
    have h := y.2
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val
    (fun x => by rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]; exact x.2)
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val
    (fun y => by
      have h := y.2
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
      exact h)

def staticCapGluingEquiv (δ : ℝ) :
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1} ⊕ (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)) ≃ₜ
      DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ ⊕ Manifold.ThreeBall :=
  (Homeomorph.sumComm _ _).trans
    (Homeomorph.sumCongr (StandardCap.neckRetainedCollarHomeomorph δ).symm capOneHomeomorphThreeBall)

@[simp] private theorem staticCapGluingEquiv_inl (δ : ℝ)
    (b : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1}) :
    staticCapGluingEquiv δ (Sum.inl b) = Sum.inr (capOneHomeomorphThreeBall b) := rfl

@[simp] private theorem staticCapGluingEquiv_inr (δ : ℝ)
    (r : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)) :
    staticCapGluingEquiv δ (Sum.inr r) = Sum.inl ((StandardCap.neckRetainedCollarHomeomorph δ).symm r) := rfl

private theorem capOneHomeomorphThreeBall_radialCapBoundary (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    capOneHomeomorphThreeBall (radialCapBoundary (L := 1) one_pos z) =
      Manifold.sphereToThreeBall z := by
  apply Subtype.ext
  simp [capOneHomeomorphThreeBall, radialCapBoundary, Manifold.sphereToThreeBall, one_smul]

private theorem neckRetainedCollarHomeomorph_symm_retainedBoundary (δ : ℝ) (hδ : 0 < δ)
    (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    (StandardCap.neckRetainedCollarHomeomorph δ).symm
      (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ) z) =
      (⟨(z, 0), le_rfl, inv_pos.mpr hδ⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ) := by
  apply Subtype.ext
  rfl

private theorem eqvGen_comp_of_eqvGen {α β : Type*} {r : β → β → Prop} (f : α → β)
    {x y : α}
    (h : Relation.EqvGen (fun a b => Relation.EqvGen r (f a) (f b)) x y) :
    Relation.EqvGen r (f x) (f y) := by
  induction h with
  | rel a b hab => exact hab
  | refl a => exact Relation.EqvGen.refl (f a)
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem eqvGen_adjunction_iff_staticCapGluing (δ : ℝ) (hδ : 0 < δ) :
    ∀ u v : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1} ⊕ (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)),
      Relation.EqvGen (adjunctionRel (radialCapBoundary (L := 1) one_pos)
          (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ))) u v ↔
        Relation.EqvGen (DifferentialGeometry.Geometry.Neck.StaticCap.staticCapGluingRel δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)))
          (staticCapGluingEquiv δ u) (staticCapGluingEquiv δ v) := by
  set i := radialCapBoundary (L := 1) one_pos with hi
  set φ := retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ) with hφ
  set sc := DifferentialGeometry.Geometry.Neck.StaticCap.staticCapGluingRel δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) with hsc
  set e := staticCapGluingEquiv δ with he
  have hz : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hinl : ∀ b : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1},
      e (Sum.inl b) = Sum.inr (capOneHomeomorphThreeBall b) := fun b => rfl
  have hinr : ∀ r : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹),
      e (Sum.inr r) = Sum.inl ((StandardCap.neckRetainedCollarHomeomorph δ).symm r) := fun r => rfl
  have hball : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, capOneHomeomorphThreeBall (i z) = Manifold.sphereToThreeBall z :=
    fun z => capOneHomeomorphThreeBall_radialCapBoundary z
  have hret : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (StandardCap.neckRetainedCollarHomeomorph δ).symm (φ z) =
      (⟨(z, 0), le_rfl, hz⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ) :=
    fun z => neckRetainedCollarHomeomorph_symm_retainedBoundary δ hδ z
  have hrefl : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) z = z := fun _ => rfl
  have step_fwd : ∀ u v, adjunctionRel i φ u v → Relation.EqvGen sc (e u) (e v) := by
    rintro u v ⟨z, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      refine Relation.EqvGen.rel _ _ ⟨z, hz, ?_, ?_⟩
      · rw [hinl, hball]
      · rw [hinr, hret, hrefl]
    · obtain ⟨rfl, rfl⟩ := h
      refine Relation.EqvGen.symm _ _ ?_
      refine Relation.EqvGen.rel _ _ ⟨z, hz, ?_, ?_⟩
      · rw [hinl, hball]
      · rw [hinr, hret, hrefl]
  have step_bwd : ∀ u v, sc (e u) (e v) → Relation.EqvGen (adjunctionRel i φ) u v := by
    rintro u v ⟨z, hz', h1, h2⟩
    rcases u with b | r
    · rw [hinl] at h1
      have hb : capOneHomeomorphThreeBall b = Manifold.sphereToThreeBall z := Sum.inr.inj h1
      have hbz : b = i z := by
        have hb' : b = capOneHomeomorphThreeBall.symm (Manifold.sphereToThreeBall z) := by
          rw [← hb, Homeomorph.symm_apply_apply]
        rw [hb', ← hball z, Homeomorph.symm_apply_apply]
      rcases v with b' | r
      · rw [hinl] at h2
        exact absurd h2.symm (by simp)
      · rw [hinr] at h2
        have hr : (StandardCap.neckRetainedCollarHomeomorph δ).symm r =
            (⟨(z, 0), le_rfl, hz'⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ) := Sum.inl.inj h2
        have hrz : r = φ z := by
          have h1' : r =
              StandardCap.neckRetainedCollarHomeomorph δ (⟨(z, 0), le_rfl, hz'⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ) := by
            rw [← hr, Homeomorph.apply_symm_apply]
          have h2' : φ z =
              StandardCap.neckRetainedCollarHomeomorph δ (⟨(z, 0), le_rfl, hz'⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ) := by
            rw [← Homeomorph.apply_symm_apply (StandardCap.neckRetainedCollarHomeomorph δ) (φ z), hret z]
          rw [h1', h2']
        rw [hbz, hrz]
        exact Relation.EqvGen.rel _ _ ⟨z, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hinr] at h1
      exact absurd h1 (by simp)
  have step_bwd_symm : ∀ a b, sc a b →
      Relation.EqvGen (adjunctionRel i φ) (e.symm a) (e.symm b) := by
    intro a b hab
    refine step_bwd (e.symm a) (e.symm b) ?_
    simpa using hab
  intro u v
  constructor
  · intro h
    have hrp : adjunctionRel i φ ≤ fun a b => Relation.EqvGen sc (e a) (e b) :=
      fun a b hab => step_fwd a b hab
    exact eqvGen_comp_of_eqvGen e (Relation.EqvGen.mono hrp u v h)
  · intro h
    have hrp : sc ≤ fun a b => Relation.EqvGen (adjunctionRel i φ) (e.symm a) (e.symm b) :=
      fun a b hab => step_bwd_symm a b hab
    have := eqvGen_comp_of_eqvGen e.symm (Relation.EqvGen.mono hrp (e u) (e v) h)
    simpa using this

def staticCapQuotientHomeomorphAdjunction (δ : ℝ) (hδ : 0 < δ) :
    DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ≃ₜ
      DifferentialGeometry.Topology.AdjunctionSpace (radialCapBoundary (L := 1) one_pos)
        (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ)) :=
  (Homeomorph.Quot.congr (staticCapGluingEquiv δ)
      (eqvGen_adjunction_iff_staticCapGluing δ hδ)).symm.trans
    (quotientEqvGenHomeomorph
      (adjunctionRel (radialCapBoundary (L := 1) one_pos)
        (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ)))).symm

@[instance_reducible] def staticCapQuotientChartedSpace (δ : ℝ) (hδ : 0 < δ) :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) :=
  @DifferentialGeometry.Topology.Handle.chartedSpaceOfHomeomorph DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace _
    (DifferentialGeometry.Topology.AdjunctionSpace (radialCapBoundary (L := 1) one_pos)
      (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ))) _
    (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) _
    (staticCapQuotientHomeomorphAdjunction δ hδ)
    (radialCapAttachmentChartedSpace (L := 1) (B := δ⁻¹) one_pos (inv_pos.mpr hδ))

theorem staticCapQuotient_isManifold (δ : ℝ) (hδ : 0 < δ) :
    @IsManifold ℝ _ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace _ _ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace _ DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) _
      (staticCapQuotientChartedSpace δ hδ) :=
  @DifferentialGeometry.Topology.Handle.isManifoldOfHomeomorph ℝ _ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace _ _ _
    DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (DifferentialGeometry.Topology.AdjunctionSpace (radialCapBoundary (L := 1) one_pos)
      (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ))) _
    (radialCapAttachmentChartedSpace (L := 1) (B := δ⁻¹) one_pos (inv_pos.mpr hδ))
    ∞ (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) _
    (staticCapQuotientHomeomorphAdjunction δ hδ)
    (radialCapAttachment_isManifold (L := 1) (B := δ⁻¹) one_pos (inv_pos.mpr hδ))

theorem staticCapQuotient_t2Space (δ : ℝ) (hδ : 0 < δ) :
    T2Space (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) := by
  have hunit : T2Space
      (DifferentialGeometry.Topology.AdjunctionSpace (radialCapBoundary (L := 1) one_pos)
        (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ))) :=
    radialCapAttachment_t2Space (L := 1) (B := δ⁻¹) one_pos (inv_pos.mpr hδ)
  exact (staticCapQuotientHomeomorphAdjunction δ hδ).symm.t2Space

theorem staticCapQuotient_secondCountableTopology (δ : ℝ) (hδ : 0 < δ) :
    SecondCountableTopology (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) := by
  have hunit : SecondCountableTopology
      (DifferentialGeometry.Topology.AdjunctionSpace (radialCapBoundary (L := 1) one_pos)
        (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ))) :=
    radialCapAttachment_secondCountableTopology (L := 1) (B := δ⁻¹) one_pos
      (inv_pos.mpr hδ)
  exact (staticCapQuotientHomeomorphAdjunction δ hδ).secondCountableTopology

def capOneHomeomorphCapTransitionEnd :
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1} ≃ₜ
      {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} where
  toFun := fun x => ⟨DifferentialGeometry.Geometry.Neck.transitionEnd • x.1, DifferentialGeometry.Analysis.norm_smul_le_of_norm_le_one DifferentialGeometry.Geometry.Neck.transitionEnd_pos.le x.2⟩
  invFun := fun y => ⟨DifferentialGeometry.Geometry.Neck.transitionEnd⁻¹ • y.1, DifferentialGeometry.Analysis.norm_smul_inv_le_one_of_norm_le DifferentialGeometry.Geometry.Neck.transitionEnd_pos y.2⟩
  left_inv := fun x => Subtype.ext (by
    change DifferentialGeometry.Geometry.Neck.transitionEnd⁻¹ • (DifferentialGeometry.Geometry.Neck.transitionEnd • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
      = x.1
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt DifferentialGeometry.Geometry.Neck.transitionEnd_pos), one_smul])
  right_inv := fun y => Subtype.ext (by
    change DifferentialGeometry.Geometry.Neck.transitionEnd • (DifferentialGeometry.Geometry.Neck.transitionEnd⁻¹ • (y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
      = y.1
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt DifferentialGeometry.Geometry.Neck.transitionEnd_pos), one_smul])
  continuous_toFun := by
    have hc : Continuous (fun _ : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1} => DifferentialGeometry.Geometry.Neck.transitionEnd) :=
      continuous_const
    have hcont : Continuous (fun x : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1} =>
        DifferentialGeometry.Geometry.Neck.transitionEnd • (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) := hc.smul continuous_subtype_val
    exact Continuous.subtype_mk hcont (fun x => DifferentialGeometry.Analysis.norm_smul_le_of_norm_le_one DifferentialGeometry.Geometry.Neck.transitionEnd_pos.le x.2)
  continuous_invFun := by
    have hc : Continuous (fun _ : {y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖y‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} =>
        DifferentialGeometry.Geometry.Neck.transitionEnd⁻¹) := continuous_const
    have hcont : Continuous (fun y : {y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖y‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} =>
        DifferentialGeometry.Geometry.Neck.transitionEnd⁻¹ • (y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) := hc.smul continuous_subtype_val
    exact Continuous.subtype_mk hcont (fun y => DifferentialGeometry.Analysis.norm_smul_inv_le_one_of_norm_le DifferentialGeometry.Geometry.Neck.transitionEnd_pos y.2)

@[simp] private theorem sumHomeomorphCongr_inl {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') (b : X) :
    Homeomorph.sumCongr e₁ e₂ (Sum.inl b) = Sum.inl (e₁ b) := rfl

@[simp] private theorem sumHomeomorphCongr_inr {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') (r : Y) :
    Homeomorph.sumCongr e₁ e₂ (Sum.inr r) = Sum.inr (e₂ r) := rfl

@[simp] private theorem sumHomeomorphCongr_symm_inl {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') (b : X') :
    (Homeomorph.sumCongr e₁ e₂).symm (Sum.inl b) = Sum.inl (e₁.symm b) := rfl

@[simp] private theorem sumHomeomorphCongr_symm_inr {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') (r : Y') :
    (Homeomorph.sumCongr e₁ e₂).symm (Sum.inr r) = Sum.inr (e₂.symm r) := rfl

private theorem capOneHomeomorphCapTransitionEnd_radialCapBoundary (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    capOneHomeomorphCapTransitionEnd (radialCapBoundary (L := 1) one_pos z) =
      radialCapBoundary (L := DifferentialGeometry.Geometry.Neck.transitionEnd) DifferentialGeometry.Geometry.Neck.transitionEnd_pos z := by
  apply Subtype.ext
  simp [capOneHomeomorphCapTransitionEnd, radialCapBoundary, one_smul]

theorem adjunctionRel_capOne_iff (δ : ℝ) (hδ : 0 < δ) :
    ∀ u v : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ 1} ⊕ (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)),
      adjunctionRel (radialCapBoundary (L := 1) one_pos)
          (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ)) u v ↔
        adjunctionRel (radialCapBoundary (L := DifferentialGeometry.Geometry.Neck.transitionEnd)
            DifferentialGeometry.Geometry.Neck.transitionEnd_pos) (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ))
          (Homeomorph.sumCongr capOneHomeomorphCapTransitionEnd (Homeomorph.refl _) u)
          (Homeomorph.sumCongr capOneHomeomorphCapTransitionEnd (Homeomorph.refl _) v) := by
  intro u v
  constructor
  · rintro ⟨z, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨z, Or.inl ⟨?_, ?_⟩⟩
      · rw [sumHomeomorphCongr_inl, capOneHomeomorphCapTransitionEnd_radialCapBoundary]
      · rfl
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨z, Or.inr ⟨?_, ?_⟩⟩
      · rw [sumHomeomorphCongr_inl, capOneHomeomorphCapTransitionEnd_radialCapBoundary]
      · rfl
  · rintro ⟨z, h | h⟩
    · obtain ⟨h1, h2⟩ := h
      have hb : capOneHomeomorphCapTransitionEnd.symm
          (radialCapBoundary (L := DifferentialGeometry.Geometry.Neck.transitionEnd) DifferentialGeometry.Geometry.Neck.transitionEnd_pos z) =
          radialCapBoundary (L := 1) one_pos z := by
        rw [← capOneHomeomorphCapTransitionEnd_radialCapBoundary z, Homeomorph.symm_apply_apply]
      have h2' : v = Sum.inr (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ) z) := by
        have h := Homeomorph.symm_apply_apply (Homeomorph.sumCongr capOneHomeomorphCapTransitionEnd
          (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)))) v
        rw [← h, h2, sumHomeomorphCongr_symm_inr, Homeomorph.refl_symm,
          Homeomorph.refl_apply, id_eq]
      have h1' : u = Sum.inl (radialCapBoundary (L := 1) one_pos z) := by
        have h := Homeomorph.symm_apply_apply (Homeomorph.sumCongr capOneHomeomorphCapTransitionEnd
          (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)))) u
        rw [← h, h1, sumHomeomorphCongr_symm_inl, hb]
      rw [h1', h2']
      exact ⟨z, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := h
      have hb : capOneHomeomorphCapTransitionEnd.symm
          (radialCapBoundary (L := DifferentialGeometry.Geometry.Neck.transitionEnd) DifferentialGeometry.Geometry.Neck.transitionEnd_pos z) =
          radialCapBoundary (L := 1) one_pos z := by
        rw [← capOneHomeomorphCapTransitionEnd_radialCapBoundary z, Homeomorph.symm_apply_apply]
      have h2' : u = Sum.inr (retainedBoundary (B := δ⁻¹) (inv_pos.mpr hδ) z) := by
        have h := Homeomorph.symm_apply_apply (Homeomorph.sumCongr capOneHomeomorphCapTransitionEnd
          (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)))) u
        rw [← h, h2, sumHomeomorphCongr_symm_inr, Homeomorph.refl_symm,
          Homeomorph.refl_apply, id_eq]
      have h1' : v = Sum.inl (radialCapBoundary (L := 1) one_pos z) := by
        have h := Homeomorph.symm_apply_apply (Homeomorph.sumCongr capOneHomeomorphCapTransitionEnd
          (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↥(Set.Ico (0 : ℝ) δ⁻¹)))) v
        rw [← h, h1, sumHomeomorphCongr_symm_inl, hb]
      rw [h1', h2']
      exact ⟨z, Or.inr ⟨rfl, rfl⟩⟩

def staticCapQuotientHomeomorphInsertionQuotient (δ : ℝ) (hδ : 0 < δ) :
    DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ≃ₜ
      StandardCap.InsertionQuotient (inv_pos.mpr hδ) :=
  (staticCapQuotientHomeomorphAdjunction δ hδ).trans
    (Homeomorph.Quot.congr (Homeomorph.sumCongr capOneHomeomorphCapTransitionEnd
        (Homeomorph.refl _)) (adjunctionRel_capOne_iff δ hδ))

theorem PresentedStaticCap.exists_attaching_diffeomorph {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D : ℝ} {m : ℕ} {η : ℝ}
    {b : (H.event i).RetainedBoundaryIndex} (S : PresentedStaticCap H i fixed D m η b) :
    ∃ γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) = (H.event i).transition.trace.capping.attaching b.1 :=
  ⟨S.witness.attaching, S.attaching_eq⟩

theorem not_nonempty_presentedStaticCap_of_attaching_not_diffeomorph {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D : ℝ} {m : ℕ} {η : ℝ}
    {b : (H.event i).RetainedBoundaryIndex}
    (h : ∀ γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ≠ (H.event i).transition.trace.capping.attaching b.1) :
    IsEmpty (PresentedStaticCap H i fixed D m η b) :=
  ⟨fun S => (PresentedStaticCap.exists_attaching_diffeomorph S).elim fun γ hγ => h γ hγ⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.Handle

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

local instance quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace DifferentialGeometry.Geometry.Neck.transitionEnd_pos hB
local instance quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold DifferentialGeometry.Geometry.Neck.transitionEnd_pos hB

@[instance_reducible] def staticCapInsertionQuotientChartedSpace {δ : ℝ} (hδ : 0 < δ) :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) :=
  chartedSpaceOfHomeomorph (staticCapQuotientHomeomorphInsertionQuotient δ hδ)

theorem staticCapInsertionQuotient_isManifold {δ : ℝ} (hδ : 0 < δ) :
    letI := staticCapInsertionQuotientChartedSpace hδ
    IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) :=
  isManifoldOfHomeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel (staticCapQuotientHomeomorphInsertionQuotient δ hδ)

def staticCapQuotientDiffeomorphInsertionQuotient {δ : ℝ} (hδ : 0 < δ) :
    letI := staticCapInsertionQuotientChartedSpace hδ
    DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapQuotient δ (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯
      StandardCap.InsertionQuotient (inv_pos.mpr hδ) := by
  letI := staticCapInsertionQuotientChartedSpace hδ
  exact
    { toEquiv := (staticCapQuotientHomeomorphInsertionQuotient δ hδ).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (staticCapQuotientHomeomorphInsertionQuotient δ hδ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (staticCapQuotientHomeomorphInsertionQuotient δ hδ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ }

theorem staticCapQuotientDiffeomorphInsertionQuotient_retained {δ : ℝ} (hδ : 0 < δ)
    (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ) :
    letI := staticCapInsertionQuotientChartedSpace hδ
    staticCapQuotientDiffeomorphInsertionQuotient hδ (Quotient.mk _ (Sum.inl x)) =
      adjunctionLower (i := radialCapBoundary DifferentialGeometry.Geometry.Neck.transitionEnd_pos)
        (retainedBoundary (inv_pos.mpr hδ)) (StandardCap.neckRetainedCollarHomeomorph δ x) := by
  rfl

theorem staticCapQuotientDiffeomorphInsertionQuotient_cap {δ : ℝ} (hδ : 0 < δ)
    (x : Manifold.ThreeBall) :
    letI := staticCapInsertionQuotientChartedSpace hδ
    staticCapQuotientDiffeomorphInsertionQuotient hδ (Quotient.mk _ (Sum.inr x)) =
      adjunctionCell (radialCapBoundary DifferentialGeometry.Geometry.Neck.transitionEnd_pos)
        (retainedBoundary (inv_pos.mpr hδ))
        ⟨DifferentialGeometry.Geometry.Neck.transitionEnd • x.val, by
          have hx : ‖x.val‖ ≤ 1 := by
            simpa only [Manifold.ThreeBall, Metric.mem_closedBall, dist_zero_right] using x.property
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
          nlinarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos]⟩ := by
  rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology

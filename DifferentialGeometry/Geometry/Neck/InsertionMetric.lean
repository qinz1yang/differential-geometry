module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Neck.StandardCap.ConformalChart
public import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff
public import DifferentialGeometry.Geometry.Metric.Construction.ConvexCombination
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Geometry.Neck.PointwiseChart
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Bundle TopologicalSpace Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck (transitionEnd transitionEnd_pos)

abbrev InsertionMetric.E3 := EuclideanSpace ℝ (Fin 3)
abbrev InsertionMetric.S2 := Metric.sphere (0 : InsertionMetric.E3) 1
abbrev InsertionMetric.CylinderModel := (𝓡 2).prod 𝓘(ℝ)

def insertionCylinder (A B : ℝ) : Opens (InsertionMetric.S2 × ℝ) :=
  ⟨{q | q.2 ∈ Ioo (-2 * A) B}, isOpen_Ioo.preimage continuous_snd⟩

def insertionAnnulus (A B : ℝ) : Opens InsertionMetric.E3 :=
  ⟨{x | conformalRadius (-2 * A) < ‖x‖ ∧ ‖x‖ < conformalRadius B},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

def insertionInner (A : ℝ) : Opens InsertionMetric.E3 :=
  ⟨{x | ‖x‖ < conformalRadius (-7 * A / 4)}, isOpen_lt continuous_norm continuous_const⟩

def insertionBall (B : ℝ) : Opens InsertionMetric.E3 :=
  ⟨{x | ‖x‖ < transitionEnd + B}, isOpen_lt continuous_norm continuous_const⟩

theorem insertionCylinder_le_original {A B : ℝ} (hAB : 2 * A < B) :
    insertionCylinder A B ≤ DifferentialGeometry.Geometry.Neck.openCylinder B := by
  intro q hq
  change -2 * A < q.2 ∧ q.2 < B at hq
  change -B < q.2 ∧ q.2 < B
  exact ⟨by linarith [hq.1], hq.2⟩

theorem insertionAnnulus_le_punctured (A B : ℝ) :
    insertionAnnulus A B ≤ Neck.StandardCap.puncturedSpace := by
  intro x hx
  apply norm_pos_iff.mp
  exact (conformalRadius_pos (-2 * A)).trans hx.1

theorem insertionChart_forward_mem (A B : ℝ) (q : insertionCylinder A B) :
    Neck.StandardCap.conformalMap q.val ∈ insertionAnnulus A B := by
  change conformalRadius (-2 * A) < ‖Neck.StandardCap.conformalMap q.val‖ ∧
    ‖Neck.StandardCap.conformalMap q.val‖ < conformalRadius B
  rw [Neck.StandardCap.conformalMap_norm]
  exact ⟨strictMono_conformalRadius q.property.1, strictMono_conformalRadius q.property.2⟩

theorem insertionChart_inverse_mem (A B : ℝ) (x : insertionAnnulus A B) :
    Neck.StandardCap.conformalChart.symm (Opens.inclusion (insertionAnnulus_le_punctured A B) x) ∈
      insertionCylinder A B := by
  have hn := Neck.StandardCap.conformalChart_norm
    (Neck.StandardCap.conformalChart.symm (Opens.inclusion (insertionAnnulus_le_punctured A B) x))
  rw [Neck.StandardCap.conformalChart.apply_symm_apply] at hn
  change -2 * A < (Neck.StandardCap.conformalChart.symm _).2 ∧ (Neck.StandardCap.conformalChart.symm _).2 < B
  constructor
  · apply strictMono_conformalRadius.lt_iff_lt.mp
    rw [← hn]
    exact x.property.1
  · apply strictMono_conformalRadius.lt_iff_lt.mp
    rw [← hn]
    exact x.property.2

def insertionChart (A B : ℝ) :
    insertionCylinder A B ≃ₘ⟮InsertionMetric.CylinderModel, 𝓡 3⟯ insertionAnnulus A B where
  toFun q := ⟨Neck.StandardCap.conformalMap q.val, insertionChart_forward_mem A B q⟩
  invFun x := ⟨Neck.StandardCap.conformalChart.symm (Opens.inclusion (insertionAnnulus_le_punctured A B) x),
    insertionChart_inverse_mem A B x⟩
  left_inv q := by
    apply Subtype.ext
    exact Neck.StandardCap.conformalChart.symm_apply_apply q.val
  right_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : Neck.StandardCap.puncturedSpace => (y : InsertionMetric.E3))
      (Neck.StandardCap.conformalChart.apply_symm_apply (Opens.inclusion (insertionAnnulus_le_punctured A B) x))
  contMDiff_toFun _ := codRestr_contMDiffAt
    (insertionChart_forward_mem A B)
    (Neck.StandardCap.conformalMap_smooth.comp (contMDiff_subtype_val (U := insertionCylinder A B))).contMDiffAt
  contMDiff_invFun _ := codRestr_contMDiffAt
    (insertionChart_inverse_mem A B)
    (Neck.StandardCap.conformalChart.symm.contMDiff.comp
      (contMDiff_inclusion (insertionAnnulus_le_punctured A B))).contMDiffAt

theorem insertionChart_apply (A B : ℝ) (q : insertionCylinder A B) :
    (insertionChart A B q : InsertionMetric.E3) = Neck.StandardCap.conformalMap q.val := rfl

theorem image_conformalMap_insertionCylinder (A B : ℝ) :
    Neck.StandardCap.conformalMap '' (insertionCylinder A B : Set (InsertionMetric.S2 × ℝ)) = (insertionAnnulus A B : Set InsertionMetric.E3) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact insertionChart_forward_mem A B ⟨q, hq⟩
  · intro hx
    obtain ⟨q, hq⟩ := (insertionChart A B).surjective ⟨x, hx⟩
    exact ⟨q.val, q.property, congrArg Subtype.val hq⟩

theorem insertionChart_mfderiv (A B : ℝ) (q : insertionCylinder A B)
    (v : TangentSpace InsertionMetric.CylinderModel q) :
    mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q v =
      mfderiv InsertionMetric.CylinderModel (𝓡 3) Neck.StandardCap.conformalMap q.val v := by
  have hleft := mfderiv_comp q
    ((contMDiff_subtype_val (I := 𝓡 3) (U := insertionAnnulus A B)).mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0))
    ((insertionChart A B).contMDiff.mdifferentiableAt (by decide))
  have hright := mfderiv_comp q
    (Neck.StandardCap.conformalMap_smooth.mdifferentiableAt (by decide))
    ((contMDiff_subtype_val (I := InsertionMetric.CylinderModel) (U := insertionCylinder A B)).mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0))
  have h := hleft.symm.trans hright
  rw [mfderiv_subtype_val, mfderiv_subtype_val] at h
  exact congrArg (fun D => D v) h

theorem insertionInner_sup_annulus {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    insertionInner A ⊔ insertionAnnulus A B = insertionBall B := by
  have hB : 0 < B := by linarith
  have hlow : conformalRadius (-2 * A) < conformalRadius (-7 * A / 4) :=
    strictMono_conformalRadius (by linarith)
  have hhigh : conformalRadius (-7 * A / 4) < conformalRadius B :=
    strictMono_conformalRadius (by linarith)
  ext x
  change (‖x‖ < conformalRadius (-7 * A / 4) ∨
    conformalRadius (-2 * A) < ‖x‖ ∧ ‖x‖ < conformalRadius B) ↔
      ‖x‖ < transitionEnd + B
  rw [← conformalRadius_cylindrical hB.le]
  constructor
  · rintro (hx | hx)
    · exact hx.trans hhigh
    · exact hx.2
  · intro hx
    by_cases hi : ‖x‖ < conformalRadius (-7 * A / 4)
    · exact Or.inl hi
    · exact Or.inr ⟨hlow.trans_le (not_lt.mp hi), hx⟩

def insertionCutoff (A z : ℝ) : ℝ := Real.smoothTransition (2 * (z + 7 * A / 4) / A)

private theorem contDiff_insertionCutoff (A : ℝ) : ContDiff ℝ ∞ (insertionCutoff A) := by
  unfold insertionCutoff
  fun_prop

private theorem insertionCutoff_zero {A z : ℝ} (hA : 0 < A) (hz : z ≤ -7 * A / 4) :
    insertionCutoff A z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le

private theorem insertionCutoff_one {A z : ℝ} (hA : 0 < A) (hz : -5 * A / 4 ≤ z) :
    insertionCutoff A z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hA).mpr
  linarith

theorem insertionCutoff_mem (A z : ℝ) : insertionCutoff A z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem smooth_cutoff_collar (A B : ℝ) :
    ContMDiff InsertionMetric.CylinderModel 𝓘(ℝ) ∞ (fun q : insertionCylinder A B => insertionCutoff A q.val.2) :=
  (contDiff_insertionCutoff A).contMDiff.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := insertionCylinder A B)))

theorem smooth_factor_collar (A B : ℝ) :
    ContMDiff InsertionMetric.CylinderModel 𝓘(ℝ) ∞ (fun q : insertionCylinder A B => Neck.StandardCap.conformalFactor q.val.2) :=
  Neck.StandardCap.contDiff_conformalFactor.contMDiff.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := insertionCylinder A B)))

def insertionCollarMetric {A B η : ℝ} (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    SmoothRiemannianMetric InsertionMetric.CylinderModel (insertionCylinder A B) :=
  conformalMetricOfContDiff
    ((h.restrictOpenOfSubset (insertionCylinder_le_original hAB)).convexComb
      (scaleMetric η hη ((roundCylinderMetric (E := InsertionMetric.E3) (n := 2)).restrictOpen (insertionCylinder A B)))
      (fun q => insertionCutoff A q.val.2) (smooth_cutoff_collar A B)
      (fun q => insertionCutoff_mem A q.val.2))
    (fun q => Neck.StandardCap.conformalFactor q.val.2) (smooth_factor_collar A B)

private theorem insertionCollarMetric_inner {A B η : ℝ} (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : insertionCylinder A B) (v w : TangentSpace InsertionMetric.CylinderModel q) :
    (insertionCollarMetric hAB hη h).inner q v w =
      Real.exp (2 * Neck.StandardCap.conformalFactor q.val.2) *
        (insertionCutoff A q.val.2 *
          h.inner (Opens.inclusion (insertionCylinder_le_original hAB) q) v w +
        (1 - insertionCutoff A q.val.2) * η *
          (roundCylinderMetric (E := InsertionMetric.E3) (n := 2)).inner q.val v w) := by
  unfold insertionCollarMetric
  rw [conformalMetricOfContDiff_inner, convexComb_inner, scaleMetric_inner,
    SmoothRiemannianMetric.restrictSubset_inner, SmoothRiemannianMetric.restrictOpen_inner]
  simp only [smul_eq_mul, mul_assoc]

def insertionAnnulusMetric {A B η : ℝ} (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    SmoothRiemannianMetric (𝓡 3) (insertionAnnulus A B) :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (insertionCollarMetric hAB hη h) (insertionChart A B).symm

private theorem insertionChart_inverse_deriv (A B : ℝ) (q : insertionCylinder A B)
    (v : TangentSpace InsertionMetric.CylinderModel q) :
    mfderiv (𝓡 3) InsertionMetric.CylinderModel (insertionChart A B).symm (insertionChart A B q)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q v) = v := by
  have hchain := mfderiv_comp q
    ((insertionChart A B).symm.contMDiff.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
    ((insertionChart A B).contMDiff.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
  have hid : (insertionChart A B).symm ∘ (insertionChart A B) = id :=
    funext (insertionChart A B).symm_apply_apply
  rw [hid, mfderiv_id] at hchain
  exact (congrArg (fun D => D v) hchain).symm

private theorem insertionChart_deriv_surjective (A B : ℝ) (q : insertionCylinder A B) :
    Function.Surjective (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q) := by
  exact ((insertionChart A B).mfderivToContinuousLinearEquiv (by decide) q).surjective

private theorem insertionAnnulusMetric_chart_inner {A B η : ℝ}
    (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : insertionCylinder A B) (v w : TangentSpace InsertionMetric.CylinderModel q) :
    (insertionAnnulusMetric hAB hη h).inner (insertionChart A B q)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q v)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q w) =
      (insertionCollarMetric hAB hη h).inner q v w := by
  rw [insertionAnnulusMetric, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    insertionChart_inverse_deriv, insertionChart_inverse_deriv]
  rw [(insertionChart A B).symm_apply_apply]

private theorem insertionAnnulusMetric_inner_of_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (x : insertionAnnulus A B) (hx : ‖(x : InsertionMetric.E3)‖ < conformalRadius (-7 * A / 4))
    (v w : TangentSpace (𝓡 3) x) :
    (insertionAnnulusMetric hAB hη h).inner x v w = η * DifferentialGeometry.Geometry.Neck.metric.inner (x : InsertionMetric.E3) v w := by
  obtain ⟨q, hq⟩ := (insertionChart A B).surjective x
  change insertionChart A B q = x at hq
  obtain ⟨a, ha⟩ := insertionChart_deriv_surjective A B q v
  obtain ⟨b, hb⟩ := insertionChart_deriv_surjective A B q w
  have hxq : ‖Neck.StandardCap.conformalMap q.val‖ < conformalRadius (-7 * A / 4) := by
    rw [← insertionChart_apply A B q, hq]
    exact hx
  rw [Neck.StandardCap.conformalMap_norm] at hxq
  have hz : q.val.2 < -7 * A / 4 := strictMono_conformalRadius.lt_iff_lt.mp hxq
  have hcap : DifferentialGeometry.Geometry.Neck.metric.inner (insertionChart A B q : InsertionMetric.E3)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q a)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q b) =
      Real.exp (2 * Neck.StandardCap.conformalFactor q.val.2) *
        (roundCylinderMetric (E := InsertionMetric.E3) (n := 2)).inner q.val a b := by
    rw [insertionChart_apply, insertionChart_mfderiv, insertionChart_mfderiv,
      ← Neck.StandardCap.conformalChart_mfderiv_eq_ambient q.val a,
      ← Neck.StandardCap.conformalChart_mfderiv_eq_ambient q.val b]
    exact Neck.StandardCap.conformalChart_metric_inner_exp q.val a b
  rw [← hq, ← ha, ← hb]
  calc
    _ = (insertionCollarMetric hAB hη h).inner q a b :=
      insertionAnnulusMetric_chart_inner hAB hη h q a b
    _ = η * (Real.exp (2 * Neck.StandardCap.conformalFactor q.val.2) *
        (roundCylinderMetric (E := InsertionMetric.E3) (n := 2)).inner q.val a b) := by
      rw [insertionCollarMetric_inner, insertionCutoff_zero hA hz.le]
      simp only [zero_mul, zero_add, sub_zero, one_mul]
      exact mul_left_comm _ _ _
    _ = _ := congrArg (fun t : ℝ => η * t) hcap.symm

def insertionInnerMetric (A : ℝ) {η : ℝ} (hη : 0 < η) :
    SmoothRiemannianMetric (𝓡 3) (insertionInner A) :=
  (scaleMetric η hη DifferentialGeometry.Geometry.Neck.metric).restrictOpen (insertionInner A)

theorem insertionMetric_overlap {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (x : InsertionMetric.E3) (hi : x ∈ insertionInner A) (ha : x ∈ insertionAnnulus A B)
    (v w : TangentSpace (𝓡 3) x) :
    (insertionInnerMetric A hη).inner ⟨x, hi⟩ v w =
      (insertionAnnulusMetric hAB hη h).inner ⟨x, ha⟩ v w := by
  exact (insertionAnnulusMetric_inner_of_inner hA hAB hη h ⟨x, ha⟩ hi v w).symm

def insertionUnionMetric {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    SmoothRiemannianMetric (𝓡 3) ↥(insertionInner A ⊔ insertionAnnulus A B) :=
  glueMetric (insertionInner A) (insertionAnnulus A B)
    (insertionInnerMetric A hη) (insertionAnnulusMetric hAB hη h)
    (insertionMetric_overlap hA hAB hη h)

def insertedMetric {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    SmoothRiemannianMetric (𝓡 3) (insertionBall B) :=
  (insertionUnionMetric hA hAB hη h).restrictOpenOfSubset
    (le_of_eq (insertionInner_sup_annulus hA hAB).symm)

def insertionMap {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    insertionCylinder A B → insertionBall B :=
  Opens.inclusion (le_trans le_sup_right (le_of_eq (insertionInner_sup_annulus hA hAB))) ∘
    insertionChart A B

theorem insertionMap_apply {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : insertionCylinder A B) :
    (insertionMap hA hAB q : InsertionMetric.E3) = Neck.StandardCap.conformalMap q.val := rfl

theorem contMDiff_insertionMap {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    ContMDiff InsertionMetric.CylinderModel (𝓡 3) ∞ (insertionMap hA hAB) :=
  (contMDiff_inclusion
    (le_trans le_sup_right (le_of_eq (insertionInner_sup_annulus hA hAB)))).comp
      (insertionChart A B).contMDiff

theorem injective_insertionMap {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    Function.Injective (insertionMap hA hAB) := by
  intro x y hxy
  apply (insertionChart A B).injective
  apply Subtype.ext
  exact congrArg (fun z : insertionBall B => z.val) hxy

theorem range_insertionMap {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    range (insertionMap hA hAB) =
      {x : insertionBall B | x.val ∈ insertionAnnulus A B} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact (insertionChart A B q).property
  · intro hx
    refine ⟨(insertionChart A B).symm ⟨x.val, hx⟩, ?_⟩
    apply Subtype.ext
    change ((insertionChart A B) ((insertionChart A B).symm ⟨x.val, hx⟩)).val = x.val
    rw [(insertionChart A B).apply_symm_apply]

private theorem insertionMap_mfderiv_chart {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : insertionCylinder A B) (v : TangentSpace InsertionMetric.CylinderModel q) :
    mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionMap hA hAB) q v =
      mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q v := by
  rw [insertionMap, mfderiv_comp q
    ((contMDiff_inclusion _).mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
    ((insertionChart A B).contMDiff.mdifferentiableAt (by decide)), mfderiv_opens_incl]
  rfl

theorem insertionMap_mfderiv {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : insertionCylinder A B) (v : TangentSpace InsertionMetric.CylinderModel q) :
    mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionMap hA hAB) q v =
      mfderiv InsertionMetric.CylinderModel (𝓡 3) Neck.StandardCap.conformalMap q.val v :=
  (insertionMap_mfderiv_chart hA hAB q v).trans (insertionChart_mfderiv A B q v)

theorem insertionMap_mfderiv_injective {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : insertionCylinder A B) :
    Function.Injective (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionMap hA hAB) q) := by
  intro v w hvw
  apply ((insertionChart A B).mfderivToContinuousLinearEquiv (by decide) q).injective
  exact (insertionMap_mfderiv_chart hA hAB q v).symm.trans
    (hvw.trans (insertionMap_mfderiv_chart hA hAB q w))

theorem insertedMetric_inner_of_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (x : insertionBall B) (hx : ‖(x : InsertionMetric.E3)‖ < conformalRadius (-7 * A / 4))
    (v w : TangentSpace (𝓡 3) x) :
    (insertedMetric hA hAB hη h).inner x v w = η * DifferentialGeometry.Geometry.Neck.metric.inner (x : InsertionMetric.E3) v w := by
  change (insertionUnionMetric hA hAB hη h).inner
    (Opens.inclusion (le_of_eq (insertionInner_sup_annulus hA hAB).symm) x) v w = _
  have heq : Opens.inclusion (le_of_eq (insertionInner_sup_annulus hA hAB).symm) x =
      Opens.inclusion le_sup_left (⟨x.val, hx⟩ : insertionInner A) := Subtype.ext rfl
  rw [heq]
  exact glueMetric_inner_left (insertionInner A) (insertionAnnulus A B)
    (insertionInnerMetric A hη) (insertionAnnulusMetric hAB hη h)
    (insertionMetric_overlap hA hAB hη h) ⟨x.val, hx⟩ v w

theorem insertedMetric_interpolation {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : insertionCylinder A B) (v w : TangentSpace InsertionMetric.CylinderModel q) :
    (insertedMetric hA hAB hη h).inner (insertionMap hA hAB q)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionMap hA hAB) q v)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionMap hA hAB) q w) =
      Real.exp (2 * Neck.StandardCap.conformalFactor q.val.2) *
        (insertionCutoff A q.val.2 *
          h.inner (Opens.inclusion (insertionCylinder_le_original hAB) q) v w +
        (1 - insertionCutoff A q.val.2) * η *
          (roundCylinderMetric (E := InsertionMetric.E3) (n := 2)).inner q.val v w) := by
  rw [insertionMap_mfderiv_chart, insertionMap_mfderiv_chart]
  change (glueMetric (insertionInner A) (insertionAnnulus A B)
    (insertionInnerMetric A hη) (insertionAnnulusMetric hAB hη h)
    (insertionMetric_overlap hA hAB hη h)).inner
      (Opens.inclusion le_sup_right (insertionChart A B q))
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q v)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionChart A B) q w) = _
  rw [glueMetric_inner_right, insertionAnnulusMetric_chart_inner]
  exact insertionCollarMetric_inner hAB hη h q v w

theorem insertedMetric_retained {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : insertionCylinder A B) (hq : 0 ≤ q.val.2) (v w : TangentSpace InsertionMetric.CylinderModel q) :
    (insertedMetric hA hAB hη h).inner (insertionMap hA hAB q)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionMap hA hAB) q v)
      (mfderiv InsertionMetric.CylinderModel (𝓡 3) (insertionMap hA hAB) q w) =
      h.inner (Opens.inclusion (insertionCylinder_le_original hAB) q) v w := by
  rw [insertedMetric_interpolation, insertionCutoff_one hA (by linarith),
    Neck.StandardCap.conformalFactor_eq_zero_of_nonneg hq]
  ring_nf
  simp only [Real.exp_zero, one_mul]

theorem zero_mem_insertionBall {B : ℝ} (hB : 0 ≤ B) : (0 : InsertionMetric.E3) ∈ insertionBall B := by
  change ‖(0 : InsertionMetric.E3)‖ < transitionEnd + B
  rw [norm_zero]
  linarith [transitionEnd_pos]

theorem insertedMetric_smooth_at_tip {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, InsertionMetric.E3 →L[ℝ] InsertionMetric.E3 →L[ℝ] ℝ)) ∞
      (fun x : insertionBall B => TotalSpace.mk' (InsertionMetric.E3 →L[ℝ] InsertionMetric.E3 →L[ℝ] ℝ)
        (E := fun y : insertionBall B => TangentSpace (𝓡 3) y →L[ℝ]
          TangentSpace (𝓡 3) y →L[ℝ] ℝ) x ((insertedMetric hA hAB hη h).inner x))
      ⟨0, zero_mem_insertionBall (by linarith)⟩ :=
  (insertedMetric hA hAB hη h).contMDiff.contMDiffAt

end DifferentialGeometry.Geometry.Neck

module

public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary

public import DifferentialGeometry.Geometry.Neck.InsertionMetric
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialManifold
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Neck.InsertionInput

@[expose] public section

noncomputable section

section
open Set Bundle TopologicalSpace Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
abbrev InsertionQuotient.E3 := EuclideanSpace ℝ (Fin 3)
abbrev InsertionQuotient.S2 := Metric.sphere (0 : InsertionQuotient.E3) 1
abbrev InsertionQuotient.Retained (B : ℝ) := InsertionQuotient.S2 × Ico (0 : ℝ) B
abbrev InsertionQuotient.Cap := {x : InsertionQuotient.E3 // ‖x‖ ≤ Neck.transitionEnd}

theorem insertionBuffer_pos {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    0 < B := (mul_pos (by norm_num : (0 : ℝ) < 2) hA).trans hAB

abbrev InsertionQuotient {B : ℝ} (hB : 0 < B) :=
  AdjunctionSpace (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)

local instance InsertionQuotient.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace InsertionQuotient.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace Neck.transitionEnd_pos hB
local instance InsertionQuotient.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold Neck.transitionEnd_pos hB
instance InsertionQuotient.quotientT2Space {B : ℝ} {hB : 0 < B} :
    T2Space (InsertionQuotient hB) := radialCapAttachment_t2Space Neck.transitionEnd_pos hB
instance InsertionQuotient.quotientLocallyCompact {B : ℝ} {hB : 0 < B} :
    LocallyCompactSpace (InsertionQuotient hB) := by
  let : LocallyCompactSpace {x : InsertionQuotient.E3 // ‖x‖ < Neck.transitionEnd + B} :=
    (isOpen_lt continuous_norm continuous_const).locallyCompactSpace
  exact (radialCapAttachmentHomeomorph Neck.transitionEnd_pos hB :
    InsertionQuotient hB ≃ₜ Neck.insertionBall B).isClosedEmbedding.locallyCompactSpace

instance InsertionQuotient.quotientSecondCountable {B : ℝ} {hB : 0 < B} :
    SecondCountableTopology (InsertionQuotient hB) :=
  radialCapAttachment_secondCountableTopology Neck.transitionEnd_pos hB

namespace InsertionQuotient

instance quotientSigmaCompact {B : Real} {hB : 0 < B} :
    SigmaCompactSpace (InsertionQuotient hB) := by
  let : SecondCountableTopology (InsertionQuotient hB) :=
    radialCapAttachment_secondCountableTopology Neck.transitionEnd_pos hB
  let : LocallyCompactSpace (InsertionQuotient hB) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace Real (Fin 3)) (InsertionQuotient hB)
  infer_instance

end InsertionQuotient

def insertedQuotientMetric {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    let hB : 0 < B := insertionBuffer_pos hA hAB
    letI := radialCapAttachmentChartedSpace Neck.transitionEnd_pos hB
    SmoothRiemannianMetric (𝓡 3) (InsertionQuotient hB) := by
  let hB : 0 < B := insertionBuffer_pos hA hAB
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (Neck.insertedMetric hA hAB hη h)
    (radialCapAttachmentDiffeomorph Neck.transitionEnd_pos hB)

theorem insertedQuotientMetric_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (x : InsertionQuotient (insertionBuffer_pos hA hAB)) (v w : TangentSpace (𝓡 3) x) :
    (insertedQuotientMetric hA hAB hη h).inner x v w =
      (Neck.insertedMetric hA hAB hη h).inner
        (radialCapAttachmentDiffeomorph Neck.transitionEnd_pos (insertionBuffer_pos hA hAB) x)
        (mfderiv (𝓡 3) (𝓡 3)
          (radialCapAttachmentDiffeomorph Neck.transitionEnd_pos (insertionBuffer_pos hA hAB)) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (radialCapAttachmentDiffeomorph Neck.transitionEnd_pos (insertionBuffer_pos hA hAB)) x w) :=
  DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner _ _ _ _ _

private def retainedInterpolation {A B : ℝ} (hA : 0 < A) : InsertionQuotient.Retained B → Neck.insertionCylinder A B :=
  fun q => ⟨(q.1, q.2.val), ⟨by linarith [q.2.property.1], q.2.property.2⟩⟩
private theorem retainedInterpolation_smooth {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    ContMDiff ProductHalfSpaceBoundary.SphereHalfSpaceModel Neck.CylinderModel ∞ (retainedInterpolation (B := B) hA) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  intro q
  exact codRestr_contMDiffAt (I := ProductHalfSpaceBoundary.SphereHalfSpaceModel) (J := Neck.CylinderModel) (V := Neck.insertionCylinder A B)
    (fun p => (retainedInterpolation (B := B) hA p).property)
    (contMDiff_fst.prodMk
      ((isSmoothEmbedding_halfClosedInterval_inclusion hB).contMDiff.comp contMDiff_snd)).contMDiffAt

theorem insertedQuotientMetric_retained {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    let hB : 0 < B := insertionBuffer_pos hA hAB
    letI := halfClosedIntervalChartedSpace hB
    ∀ (q : InsertionQuotient.Retained B) (v w : TangentSpace ProductHalfSpaceBoundary.SphereHalfSpaceModel q),
      (insertedQuotientMetric hA hAB hη h).inner
        (adjunctionLower (i := radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB) q)
        (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3)
          (adjunctionLower (i := radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)) q v)
        (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3)
          (adjunctionLower (i := radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)) q w) =
      h.inner ⟨(q.1, q.2.val), ⟨by linarith [q.2.property.1], q.2.property.2⟩⟩
        (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel Neck.CylinderModel (fun p : InsertionQuotient.Retained B => (p.1, p.2.val)) q v)
        (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel Neck.CylinderModel (fun p : InsertionQuotient.Retained B => (p.1, p.2.val)) q w) := by
  let hB : 0 < B := insertionBuffer_pos hA hAB
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  dsimp only
  intro q v w
  let d := radialCapAttachmentDiffeomorph Neck.transitionEnd_pos hB
  let j := adjunctionLower (i := radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)
  let ρ := retainedInterpolation (B := B) hA
  have hj : ContMDiff ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) ∞ j :=
    (isSmoothEmbedding_radialCapAttachment_retained Neck.transitionEnd_pos hB).contMDiff
  have hρ : ContMDiff ProductHalfSpaceBoundary.SphereHalfSpaceModel Neck.CylinderModel ∞ ρ := retainedInterpolation_smooth hA hB
  have heq : (d ∘ j : InsertionQuotient.Retained B → Neck.insertionBall B) = Neck.insertionMap hA hAB ∘ ρ := by
    funext p
    apply Subtype.ext
    change (Neck.transitionEnd + p.2.val) • p.1.val = Neck.conformalRadius p.2.val • p.1.val
    rw [Neck.conformalRadius_cylindrical p.2.property.1]
  have hpoint : d (j q) = Neck.insertionMap hA hAB (ρ q) := congrFun heq q
  have hdiff (u : TangentSpace ProductHalfSpaceBoundary.SphereHalfSpaceModel q) :
      mfderiv (𝓡 3) (𝓡 3) d (j q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) j q u) =
        mfderiv Neck.CylinderModel (𝓡 3) (Neck.insertionMap hA hAB) (ρ q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel Neck.CylinderModel ρ q u) := by
    have hh := congrArg (β := TangentSpace ProductHalfSpaceBoundary.SphereHalfSpaceModel q →L[ℝ] InsertionQuotient.E3)
      (fun f : InsertionQuotient.Retained B → Neck.insertionBall B => mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) f q) heq
    erw [mfderiv_comp q (d.contMDiff.mdifferentiableAt (by decide))
        (hj.mdifferentiableAt (by decide)),
      mfderiv_comp q ((Neck.contMDiff_insertionMap hA hAB).mdifferentiableAt (by decide))
        (hρ.mdifferentiableAt (by decide))] at hh
    exact congrArg (fun D => D u) hh
  have hcoord (u : TangentSpace ProductHalfSpaceBoundary.SphereHalfSpaceModel q) :
      mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel Neck.CylinderModel ρ q u =
        mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel Neck.CylinderModel (fun p : InsertionQuotient.Retained B => (p.1, p.2.val)) q u := by
    have hh := mfderiv_comp q
      ((contMDiff_subtype_val (I := Neck.CylinderModel) (U := Neck.insertionCylinder A B) (n := ∞)).mdifferentiableAt (by decide))
      (hρ.mdifferentiableAt (by decide))
    rw [mfderiv_subtype_val] at hh
    exact (congrArg (fun D => D u) hh).symm
  rw [insertedQuotientMetric_inner]
  change (Neck.insertedMetric hA hAB hη h).inner (d (j q))
    (mfderiv (𝓡 3) (𝓡 3) d (j q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) j q v))
    (mfderiv (𝓡 3) (𝓡 3) d (j q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) j q w)) = _
  rw [hdiff, hdiff]
  erw [hpoint]
  rw [Neck.insertedMetric_retained hA hAB hη h (ρ q) q.2.property.1, hcoord, hcoord]
  rfl

theorem insertedQuotientMetric_cap {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    let hB : 0 < B := insertionBuffer_pos hA hAB
    letI := closedBallChartedSpace Neck.transitionEnd_pos
    ∀ (x : InsertionQuotient.Cap) (v w : TangentSpace (𝓡∂ 3) x),
      (insertedQuotientMetric hA hAB hη h).inner
        (adjunctionCell (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB) x)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)) x w) =
      (Neck.insertedMetric hA hAB hη h).inner
        ⟨x.val, by change ‖x.val‖ < Neck.transitionEnd + B; linarith [x.property]⟩
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x w) := by
  let hB : 0 < B := insertionBuffer_pos hA hAB
  let := closedBallChartedSpace Neck.transitionEnd_pos
  let := closedBall_isManifold Neck.transitionEnd_pos
  dsimp only
  intro x v w
  let d := radialCapAttachmentDiffeomorph Neck.transitionEnd_pos hB
  let j := adjunctionCell (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)
  have hj : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j :=
    (isSmoothEmbedding_radialCapAttachment_cap Neck.transitionEnd_pos hB).contMDiff
  have hdj : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (d ∘ j : InsertionQuotient.Cap → Neck.insertionBall B) :=
    d.contMDiff.comp hj
  have hdiff (u : TangentSpace (𝓡∂ 3) x) :
      mfderiv (𝓡 3) (𝓡 3) d (j x) (mfderiv (𝓡∂ 3) (𝓡 3) j x u) =
        mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x u := by
    have h1 := mfderiv_comp x
      ((contMDiff_subtype_val (I := 𝓡 3) (U := Neck.insertionBall B) (n := ∞)).mdifferentiableAt (by decide))
      (hdj.mdifferentiableAt (by decide))
    have h2 := mfderiv_comp x (d.contMDiff.mdifferentiableAt (by decide))
      (hj.mdifferentiableAt (by decide))
    rw [mfderiv_subtype_val] at h1
    have h1u := congrArg (fun D => D u) h1
    have h2u := congrArg (fun D => D u) h2
    exact h2u.symm.trans h1u.symm
  rw [insertedQuotientMetric_inner]
  change (Neck.insertedMetric hA hAB hη h).inner (d (j x))
    (mfderiv (𝓡 3) (𝓡 3) d (j x) (mfderiv (𝓡∂ 3) (𝓡 3) j x v))
    (mfderiv (𝓡 3) (𝓡 3) d (j x) (mfderiv (𝓡∂ 3) (𝓡 3) j x w)) = _
  rw [hdiff, hdiff]
  rfl

theorem insertedQuotientMetric_cap_of_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    let hB : 0 < B := insertionBuffer_pos hA hAB
    letI := closedBallChartedSpace Neck.transitionEnd_pos
    ∀ (x : InsertionQuotient.Cap), ‖x.val‖ < Neck.conformalRadius (-7 * A / 4) →
      ∀ (v w : TangentSpace (𝓡∂ 3) x),
      (insertedQuotientMetric hA hAB hη h).inner
        (adjunctionCell (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB) x)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary Neck.transitionEnd_pos) (retainedBoundary hB)) x w) =
      η * DifferentialGeometry.Geometry.Neck.metric.inner x.val
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x w) := by
  let := closedBallChartedSpace Neck.transitionEnd_pos
  dsimp only
  intro x hx v w
  let p : Neck.insertionBall B := ⟨x.val, by
    change ‖x.val‖ < Neck.transitionEnd + B
    have hB := insertionBuffer_pos hA hAB
    linarith [x.property]⟩
  have hcap := insertedQuotientMetric_cap hA hAB hη h x v w
  have hinner := Neck.insertedMetric_inner_of_inner hA hAB hη h p hx
    (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v)
    (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x w)
  exact hcap.trans hinner

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end

section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
abbrev NormalizedInsertion.Retained (δ : ℝ) := RicciFlow.Surgery.StandardCap.InsertionQuotient.S2 × Ico (0 : ℝ) δ⁻¹

attribute [local instance] RicciFlow.Surgery.StandardCap.InsertionQuotient.quotientChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.quotientIsManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

def positiveRetainedMap (d : normalizedDatum g x₀ δ k) : NormalizedInsertion.Retained δ → M :=
  fun q => d.controlledMap ⟨(q.1, q.2.val),
    ⟨by linarith [inv_pos.mpr d.precision_pos, q.2.property.1], q.2.property.2⟩⟩

def positiveSideInsertionMetric (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    SmoothRiemannianMetric (𝓡 3) (RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
  scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos)
    (RicciFlow.Surgery.StandardCap.insertedQuotientMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)

theorem positiveSideInsertionMetric_normalization (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.positiveSideInsertionMetric hA hAB) =
      RicciFlow.Surgery.StandardCap.insertedQuotientMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [positiveSideInsertionMetric, scaleMetric_inner]
  rw [← mul_assoc, mul_inv_cancel₀ d.scalar_pos.ne', one_mul]

theorem positiveRetainedMap_apply (d : normalizedDatum g x₀ δ k) (q : NormalizedInsertion.Retained δ) :
    d.positiveRetainedMap q = d.map ⟨(q.1, q.2.val), ⟨by
      change -δ⁻¹ - 1 < q.2.val
      linarith [inv_pos.mpr d.precision_pos, q.2.property.1], by
      change q.2.val < δ⁻¹ + 1
      linarith [q.2.property.2]⟩⟩ := rfl

private def retainedIntoControlled (d : normalizedDatum g x₀ δ k) :
    NormalizedInsertion.Retained δ → openCylinder δ⁻¹ :=
  fun q => ⟨(q.1, q.2.val),
    ⟨by linarith [inv_pos.mpr d.precision_pos, q.2.property.1], q.2.property.2⟩⟩

private theorem retainedIntoControlled_smooth (d : normalizedDatum g x₀ δ k) :
    letI := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
    ContMDiff DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel IC ∞ d.retainedIntoControlled := by
  let hB := inv_pos.mpr d.precision_pos
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  intro q
  exact codRestr_contMDiffAt (I := DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel) (J := IC) (V := openCylinder δ⁻¹)
    (fun p => (d.retainedIntoControlled p).property)
    (contMDiff_fst.prodMk
      ((isSmoothEmbedding_halfClosedInterval_inclusion hB).contMDiff.comp contMDiff_snd)).contMDiffAt

theorem positiveRetainedMap_smooth (d : normalizedDatum g x₀ δ k) :
    letI := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
    ContMDiff DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel I ∞ d.positiveRetainedMap := by
  let := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
  let := halfClosedInterval_isManifold (inv_pos.mpr d.precision_pos)
  exact d.controlledMap_smooth.comp d.retainedIntoControlled_smooth

theorem positiveSideInsertionMetric_retained (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    let hB := inv_pos.mpr d.precision_pos
    letI := halfClosedIntervalChartedSpace hB
    ∀ (q : NormalizedInsertion.Retained δ) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel q),
      (d.positiveSideInsertionMetric hA hAB).inner
        (adjunctionLower (i := radialCapBoundary transitionEnd_pos) (retainedBoundary hB) q)
        (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3)
          (adjunctionLower (i := radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) q v)
        (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3)
          (adjunctionLower (i := radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) q w) =
      g.inner (d.positiveRetainedMap q)
        (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel I d.positiveRetainedMap q v)
        (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel I d.positiveRetainedMap q w) := by
  let hB := inv_pos.mpr d.precision_pos
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  dsimp only
  intro q v w
  let ρ := d.retainedIntoControlled
  have hρ : ContMDiff DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel IC ∞ ρ := d.retainedIntoControlled_smooth
  have hcoord (u : TangentSpace DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel q) :
      mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel IC ρ q u =
        mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel IC (fun p : NormalizedInsertion.Retained δ => (p.1, p.2.val)) q u := by
    have hh := mfderiv_comp q
      ((contMDiff_subtype_val (I := IC) (U := openCylinder δ⁻¹) (n := ∞)).mdifferentiableAt (by decide))
      (hρ.mdifferentiableAt (by decide))
    rw [mfderiv_subtype_val] at hh
    exact (congrArg (fun D => D u) hh).symm
  have htotal (u : TangentSpace DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel q) :
      mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel I d.positiveRetainedMap q u =
        mfderiv IC I d.controlledMap (ρ q)
          (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel IC (fun p : NormalizedInsertion.Retained δ => (p.1, p.2.val)) q u) := by
    have hh := mfderiv_comp q (d.controlledMap_smooth.mdifferentiableAt (by decide))
      (hρ.mdifferentiableAt (by decide))
    have hu := congrArg (fun D => D u) hh
    rw [ContinuousLinearMap.comp_apply, hcoord] at hu
    exact hu
  simp only [positiveSideInsertionMetric, scaleMetric_inner]
  erw [RicciFlow.Surgery.StandardCap.insertedQuotientMetric_retained, controlledMetric_inner, htotal, htotal]
  rw [← mul_assoc, inv_mul_cancel₀ d.scalar_pos.ne', one_mul]
  rfl

theorem positiveSideInsertionMetric_cap_of_inner (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    let hB := inv_pos.mpr d.precision_pos
    letI := closedBallChartedSpace transitionEnd_pos
    ∀ (x : {x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 // ‖x‖ ≤ transitionEnd}), ‖x.val‖ < conformalRadius (-7 * A / 4) →
      ∀ (v w : TangentSpace (𝓡∂ 3) x),
      (d.positiveSideInsertionMetric hA hAB).inner
        (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) x w) =
      ((1 - Real.sqrt δ) / metricScalarAt g x₀) * Neck.metric.inner x.val
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : {x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 // ‖x‖ ≤ transitionEnd} → RicciFlow.Surgery.StandardCap.InsertionQuotient.E3) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : {x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 // ‖x‖ ≤ transitionEnd} → RicciFlow.Surgery.StandardCap.InsertionQuotient.E3) x w) := by
  let := closedBallChartedSpace transitionEnd_pos
  dsimp only
  intro x hx v w
  simp only [positiveSideInsertionMetric, scaleMetric_inner]
  rw [RicciFlow.Surgery.StandardCap.insertedQuotientMetric_cap_of_inner _ _ _ _ x hx]
  ring

end DifferentialGeometry.Geometry.Neck.normalizedDatum
end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InsertionQuotient
public import DifferentialGeometry.Geometry.Neck.InsertionInput
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary

@[expose] public section

open DifferentialGeometry.Geometry.Coordinates

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum
abbrev NormalizedInsertion.E3 := EuclideanSpace ℝ (Fin 3)
abbrev NormalizedInsertion.S2 := Metric.sphere (0 : NormalizedInsertion.E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
abbrev NormalizedInsertion.Retained (δ : ℝ) := NormalizedInsertion.S2 × Ico (0 : ℝ) δ⁻¹

local instance NormalizedInsertion.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace NormalizedInsertion.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance NormalizedInsertion.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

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
    SmoothRiemannianMetric (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
  scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos)
    (insertedQuotientMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)

theorem positiveSideInsertionMetric_normalization (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.positiveSideInsertionMetric hA hAB) =
      insertedQuotientMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric := by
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
  erw [insertedQuotientMetric_retained, controlledMetric_inner, htotal, htotal]
  rw [← mul_assoc, inv_mul_cancel₀ d.scalar_pos.ne', one_mul]
  rfl

theorem positiveSideInsertionMetric_cap_of_inner (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    let hB := inv_pos.mpr d.precision_pos
    letI := closedBallChartedSpace transitionEnd_pos
    ∀ (x : {x : NormalizedInsertion.E3 // ‖x‖ ≤ transitionEnd}), ‖x.val‖ < conformalRadius (-7 * A / 4) →
      ∀ (v w : TangentSpace (𝓡∂ 3) x),
      (d.positiveSideInsertionMetric hA hAB).inner
        (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3)
          (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) x w) =
      ((1 - Real.sqrt δ) / metricScalarAt g x₀) * StandardCap.metric.inner x.val
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : {x : NormalizedInsertion.E3 // ‖x‖ ≤ transitionEnd} → NormalizedInsertion.E3) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : {x : NormalizedInsertion.E3 // ‖x‖ ≤ transitionEnd} → NormalizedInsertion.E3) x w) := by
  let := closedBallChartedSpace transitionEnd_pos
  dsimp only
  intro x hx v w
  simp only [positiveSideInsertionMetric, scaleMetric_inner]
  rw [insertedQuotientMetric_cap_of_inner _ _ _ _ x hx]
  ring

end DifferentialGeometry.Geometry.Neck.normalizedDatum

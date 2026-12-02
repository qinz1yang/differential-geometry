module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.QuotientCollapse
public import DifferentialGeometry.Geometry.Neck.StandardCap.CollapseDomination
public import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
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
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

noncomputable section

section
open Bundle Set Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.StandardCap


theorem collapseMap_riemannianCurveLength_le_of_cylinder_lower {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (g : SmoothRiemannianMetric Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (hlower : ∀ q : DifferentialGeometry.Geometry.Neck.openCylinder B, ∀ v : TangentSpace Neck.CylinderModel q,
      η * (roundCylinderMetric (E := InsertionQuotient.E3) (n := 2)).inner q.val v v ≤ g.inner q v v)
    (γ : ℝ → DifferentialGeometry.Geometry.Neck.openCylinder B) (a b : ℝ)
    (hγ : ContinuousOn γ (Icc a b)) :
    CurveVariation.riemannianCurveLength
        (Neck.insertedMetric hA hAB hη g) (collapseMap hA hAB ∘ γ) a b ≤
      CurveVariation.riemannianCurveLength g γ a b := by
  have h := collapseMap_eVariationOn_le_of_cylinder_lower hA hAB hη g hlower γ a b hγ
  rw [CurveVariation.riemannianCurveLength_eq_eVariationOn
      (Neck.insertedMetric hA hAB hη g) (collapseMap hA hAB ∘ γ) a b,
    CurveVariation.riemannianCurveLength_eq_eVariationOn
      g γ a b]
  exact h

theorem collapseMap_riemannianEDistOf_le_of_cylinder_lower {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (g : SmoothRiemannianMetric Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (hlower : ∀ q : DifferentialGeometry.Geometry.Neck.openCylinder B, ∀ v : TangentSpace Neck.CylinderModel q,
      η * (roundCylinderMetric (E := InsertionQuotient.E3) (n := 2)).inner q.val v v ≤ g.inner q v v) :
    ∀ x y : DifferentialGeometry.Geometry.Neck.openCylinder B,
      riemannianEDistOf (Neck.insertedMetric hA hAB hη g) (collapseMap hA hAB x)
          (collapseMap hA hAB y) ≤
        riemannianEDistOf g x y := by
  let F : C(DifferentialGeometry.Geometry.Neck.openCylinder B, Neck.insertionBall B) :=
    ⟨collapseMap hA hAB, continuous_collapseMap hA hAB⟩
  have hF : ⇑F = collapseMap hA hAB := rfl
  have hloc : ∀ x : DifferentialGeometry.Geometry.Neck.openCylinder B,
      ∃ U ∈ 𝓝 x, ∀ (a b : ℝ)
        (γ : ℝ → DifferentialGeometry.Geometry.Neck.openCylinder B),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        CurveVariation.riemannianCurveLength g γ a b ≠ ⊤ →
        CurveVariation.riemannianCurveLength
            (Neck.insertedMetric hA hAB hη g) (⇑F ∘ γ) a b ≤
          1 * CurveVariation.riemannianCurveLength
            g γ a b := by
    intro x
    exact ⟨univ, Filter.univ_mem, fun a b γ _ hγ _ _ => by
      rw [one_mul]
      simpa only [← hF] using
        collapseMap_riemannianCurveLength_le_of_cylinder_lower hA hAB hη g hlower γ a b hγ⟩
  have hmain := CurveVariation.rfs_local_to_global_length_of_ne_zero
    g (Neck.insertedMetric hA hAB hη g) F 1 (by norm_num) hloc
  intro x y
  simpa [hF, one_mul] using hmain x y

end DifferentialGeometry.RicciFlow.StandardCap
end

section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.RicciFlow.StandardCap DifferentialGeometry.Geometry.Neck.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

attribute [local instance] InsertionQuotient.quotientChartedSpace InsertionQuotient.quotientIsManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem positiveSideCollapseMap_riemannianEDistOf_le (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p q : d.controlledImage) :
    riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (d.positiveSideCollapseMap hA hAB p) (d.positiveSideCollapseMap hA hAB q) ≤
      riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
  have hmodel :=
    DifferentialGeometry.RicciFlow.StandardCap.collapseMap_riemannianEDistOf_le_of_cylinder_lower
      hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
      d.controlledMetric_cylinder_lower.2 (d.controlledChart.symm p) (d.controlledChart.symm q)
  have hscale : ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
      ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (inv_nonneg.mpr d.scalar_pos.le), inv_mul_cancel₀ d.scalar_pos.ne',
      Real.sqrt_one, _root_.ENNReal.ofReal_one]
  calc riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (d.positiveSideCollapseMap hA hAB p) (d.positiveSideCollapseMap hA hAB q)
      = ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
          riemannianEDistOf
            (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
            (collapseMap hA hAB (d.controlledChart.symm p))
            (collapseMap hA hAB (d.controlledChart.symm q)) := by
        rw [positiveSideCollapseMap, positiveSideCollapseMetric, Function.comp_apply]
        exact DifferentialGeometry.edistOf_scale (metricScalarAt g x₀)⁻¹
          (inv_pos.mpr d.scalar_pos)
          (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
          (collapseMap hA hAB (d.controlledChart.symm p))
          (collapseMap hA hAB (d.controlledChart.symm q))
    _ ≤ ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
          riemannianEDistOf d.controlledMetric
            (d.controlledChart.symm p) (d.controlledChart.symm q) :=
        mul_le_mul_right hmodel _
    _ = ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
          (ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)) *
            riemannianEDistOf (g.restrictOpen d.controlledImage) p q) := by
        rw [controlledChart_symm_edist]
    _ = riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
        rw [← mul_assoc, hscale, one_mul]

theorem positiveSideQuotientCollapseMap_riemannianEDistOf_le (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p q : d.controlledImage) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    riemannianEDistOf (d.positiveSideInsertionMetric hA hAB)
        (d.positiveSideQuotientCollapseMap hA hAB p)
        (d.positiveSideQuotientCollapseMap hA hAB q) ≤
      riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
  rw [d.positiveSideQuotientCollapseMap_edist hA hAB p q]
  exact d.positiveSideCollapseMap_riemannianEDistOf_le hA hAB p q

end DifferentialGeometry.Geometry.Neck.normalizedDatum
end

section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.StandardCap

attribute [local instance] InsertionQuotient.quotientChartedSpace InsertionQuotient.quotientIsManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem canonicalStaticInsertionWitness_collapse_riemannianEDistOf_le
    {d : DifferentialGeometry.Geometry.Neck.normalizedDatum g x₀ δ k}
    {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}
    (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (p q : d.oriented.controlledImage) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    riemannianEDistOf w.data.outMetric (w.data.collapse p) (w.data.collapse q) ≤
      riemannianEDistOf (g.restrictOpen d.oriented.controlledImage) p q := by
  rw [w.properties.collapse_eq, w.properties.outMetric_eq]
  exact DifferentialGeometry.Geometry.Neck.normalizedDatum.positiveSideQuotientCollapseMap_riemannianEDistOf_le
    d.oriented hA w.properties.cut_fit p q

end DifferentialGeometry.RicciFlow.StandardCap
end

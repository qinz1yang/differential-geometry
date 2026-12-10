module

public import DifferentialGeometry.Geometry.Neck.InsertionInput
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Metric.DistancePullback

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck

private abbrev InsertionChart.E3 := EuclideanSpace ℝ (Fin 3)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace normalizedDatum

variable {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem controlledMap_isLocalDiffeomorph (d : normalizedDatum g x₀ δ k) :
    IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.CylinderModel I ∞ d.controlledMap := by
  apply isLocalDiffeomorph_of_injective_mfderiv d.controlledMap d.controlledMap_smooth
  · intro q v w hvw
    rw [controlledMap_mfderiv, controlledMap_mfderiv] at hvw
    exact d.immersion _ hvw
  · rw [show Module.finrank ℝ E = 3 from Fact.out]
    simp

def controlledImage (d : normalizedDatum g x₀ δ k) : Opens M :=
  d.controlledMap_isLocalDiffeomorph.image

theorem controlledImage_coe (d : normalizedDatum g x₀ δ k) :
    (d.controlledImage : Set M) = range d.controlledMap := rfl

theorem controlledMap_mem_controlledImage (d : normalizedDatum g x₀ δ k)
    (q : openCylinder δ⁻¹) : d.controlledMap q ∈ d.controlledImage :=
  ⟨q, rfl⟩

theorem center_mem_controlledImage (d : normalizedDatum g x₀ δ k) :
    x₀ ∈ d.controlledImage := by
  have hδ : 0 < δ⁻¹ := inv_pos.mpr d.precision_pos
  let q : openCylinder δ⁻¹ := ⟨(spherePoint, 0), by
    change -δ⁻¹ < 0 ∧ (0 : ℝ) < δ⁻¹
    exact ⟨neg_neg_of_pos hδ, hδ⟩⟩
  refine ⟨q, ?_⟩
  change d.map (cylinderCenter δ d.precision_pos) = x₀
  exact d.center_eq

def controlledChart (d : normalizedDatum g x₀ δ k) :
    openCylinder δ⁻¹ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.CylinderModel, I⟯ d.controlledImage :=
  diffeomorphOntoImage d.controlledMap d.controlledMap_isLocalDiffeomorph
    d.controlledMap_isOpenEmbedding.injective

theorem controlledChart_apply (d : normalizedDatum g x₀ δ k) (q : openCylinder δ⁻¹) :
    (d.controlledChart q : M) = d.controlledMap q := rfl

theorem controlledChart_symm_apply (d : normalizedDatum g x₀ δ k)
    (p : d.controlledImage) :
    d.controlledMap (d.controlledChart.symm p) = p.val :=
  Equiv.apply_ofInjective_symm d.controlledMap_isOpenEmbedding.injective p

theorem controlledChart_symm_controlledMap (d : normalizedDatum g x₀ δ k)
    (q : openCylinder δ⁻¹) :
    d.controlledChart.symm ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ = q :=
  d.controlledChart.symm_apply_apply q

theorem controlledChart_mfderiv (d : normalizedDatum g x₀ δ k) (q : openCylinder δ⁻¹)
    (v : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q) :
    mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.controlledChart q v = mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.controlledMap q v := by
  have he : (Subtype.val : d.controlledImage → M) ∘ d.controlledChart = d.controlledMap := rfl
  rw [← he, mfderiv_comp q
    (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
    (d.controlledChart.contMDiff.mdifferentiableAt (by decide)), mfderiv_subtype_val]
  rfl

theorem controlledMetric_eq_pullback_controlledChart (d : normalizedDatum g x₀ δ k) :
    d.controlledMetric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (scaleMetric (metricScalarAt g x₀) d.scalar_pos (g.restrictOpen d.controlledImage))
      d.controlledChart := by
  have he : d.controlledMetric = pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric (metricScalarAt g x₀) d.scalar_pos g) d.controlledMap
      d.controlledMap_isLocalDiffeomorph d.controlledMap_isOpenEmbedding.injective := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [controlledMetric_inner, pullbackMetricOfInjectiveLocalDiffeomorph_inner,
      scaleMetric_inner]
  exact he.trans (pullbackMetricOfInjectiveLocalDiffeomorph_scale_eq_chart
    g d.controlledMap d.controlledMap_isLocalDiffeomorph d.controlledMap_isOpenEmbedding.injective
    (metricScalarAt g x₀) d.scalar_pos d.controlledImage d.controlledChart d.controlledChart_apply)

theorem controlledChart_symm_edist (d : normalizedDatum g x₀ δ k)
    (p q : d.controlledImage) :
    riemannianEDistOf d.controlledMetric (d.controlledChart.symm p) (d.controlledChart.symm q) =
      ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)) *
        riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
  rw [controlledMetric_eq_pullback_controlledChart, edistOf_pullbackMetricCross,
    d.controlledChart.apply_symm_apply, d.controlledChart.apply_symm_apply, edistOf_scale]

private theorem controlledChart_mfderiv_symm (d : normalizedDatum g x₀ δ k)
    (p : d.controlledImage) (v : TangentSpace I p) :
    mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.controlledChart (d.controlledChart.symm p)
      (mfderiv I DifferentialGeometry.Geometry.Neck.CylinderModel d.controlledChart.symm p v) = v := by
  have hc := mfderiv_comp p
    (d.controlledChart.contMDiff.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
    (d.controlledChart.symm.contMDiff.mdifferentiableAt (by decide))
  have he : d.controlledChart ∘ d.controlledChart.symm = id :=
    funext d.controlledChart.apply_symm_apply
  rw [he, mfderiv_id] at hc
  exact (congrArg (fun f => f v) hc).symm

theorem pullback_controlledMetric_controlledChart_symm (d : normalizedDatum g x₀ δ k) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross d.controlledMetric d.controlledChart.symm =
      scaleMetric (metricScalarAt g x₀) d.scalar_pos (g.restrictOpen d.controlledImage) := by
  rw [controlledMetric_eq_pullback_controlledChart]
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    controlledChart_mfderiv_symm, controlledChart_mfderiv_symm,
    d.controlledChart.apply_symm_apply]

end normalizedDatum
end DifferentialGeometry.Geometry.Neck

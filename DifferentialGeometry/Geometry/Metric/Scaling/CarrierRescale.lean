module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.ScaledMinimizingDirections
public import DifferentialGeometry.Geometry.Curvature.Riemann.Scaling
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleGeometry
import all DifferentialGeometry.Geometry.Curvature.Riemann.FiniteMetric

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal


namespace DifferentialGeometry.Geometry.Metric

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace


section Directions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem mem_finiteMinimizingDirectionsTo_finiteScaleMetric_iff {n : ℕ∞ω}
    {G : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)} {R : ℝ} (hR : 0 < R)
    {Y : Set M} {q : M} {v : TangentSpace I q} :
    R⁻¹ • v ∈ G.finiteMinimizingDirectionsTo Y q ↔
      (letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      v ∈ (finiteScaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) G).finiteMinimizingDirectionsTo
        Y q) := by
  have hinf : @Metric.infDist M (m.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace q Y =
      R⁻¹ * Metric.infDist q Y := by
    rw [@infDist_eq_iInf M (m.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace,
      infDist_eq_iInf, Real.mul_iInf_of_nonneg (inv_pos.mpr hR).le]
    rfl
  have hinner : G.inner q (R⁻¹ • v) (R⁻¹ • v) = R⁻¹ ^ 2 * G.inner q v v := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hexp : (finiteScaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) G).expMap = G.expMap :=
    Bundle.ContMDiffRiemannianMetric.expMap_finiteScaleMetric _ _ G
  change (G.inner q (R⁻¹ • v) (R⁻¹ • v) = 1 ∧
      G.expMap (⟨q, Metric.infDist q Y • R⁻¹ • v⟩ : TangentBundle I M) ∈ Y) ↔
    (R⁻¹ ^ 2 * G.inner q v v = 1 ∧
      (finiteScaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) G).expMap
        (⟨q, @Metric.infDist M (m.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace q Y • v⟩ :
          TangentBundle I M) ∈ Y)
  rw [hexp, hinf, hinner, smul_smul, mul_comm (Metric.infDist q Y) R⁻¹]

end Directions

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_rescaled_carrier_metric {S : Type} [mS : MetricSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [hcS : CompleteSpace S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    {r : ℕ∞} (κ : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _))
    (hκnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)))
    (hκsec : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ κΔ : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2
        (TangentSpace (𝓡 2) : S → Type _),
      (∀ (x : S) (v w : TangentSpace (𝓡 2) x), κΔ.inner x v w = Δ⁻¹ ^ 2 * κ.inner x v w) ∧
      (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κΔ.sectionalCurvature x v w) ∧
      (∀ (Y : Set S) (s : S) (u : TangentSpace (𝓡 2) s),
        u ∈ κ.finiteMinimizingDirectionsTo Y s →
          letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
          Δ • u ∈ κΔ.finiteMinimizingDirectionsTo Y s) ∧
      (∀ (Y : Set S) (s : S) (u : TangentSpace (𝓡 2) s),
        (letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
         u ∈ κΔ.finiteMinimizingDirectionsTo Y s) →
          Δ⁻¹ • u ∈ κ.finiteMinimizingDirectionsTo Y s) ∧
      (letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
       letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κΔ.toRiemannianMetric⟩
       IsRiemannianManifold (𝓡 2) S ∧ CompleteSpace S ∧
         ∀ (x : S) (w : TangentSpace (𝓡 2) x),
           ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κΔ.inner x w w))) := by
  have hΔi : 0 < Δ⁻¹ := inv_pos.mpr hΔ
  have hc : 0 < Δ⁻¹ ^ 2 := pow_pos hΔi 2
  set κΔ := finiteScaleMetric (Δ⁻¹ ^ 2) hc κ with hκΔ
  refine ⟨κΔ, fun x v w => rfl, fun x v w => ?_, fun Y s u hu => ?_, fun Y s u hu => ?_, ?_⟩
  · rw [hκΔ, Bundle.ContMDiffRiemannianMetric.sectionalCurvature_finiteScaleMetric]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hκsec x v w)
  · refine (mem_finiteMinimizingDirectionsTo_finiteScaleMetric_iff (G := κ) (Y := Y) hΔ).mp ?_
    rwa [smul_smul, inv_mul_cancel₀ hΔ.ne', one_smul]
  · exact (mem_finiteMinimizingDirectionsTo_finiteScaleMetric_iff (G := κ) (Y := Y) hΔ).mpr hu
  · exact isRiemannianManifold_rescale_finiteScaleMetric inferInstance κ hκnorm inferInstance hΔi |>.imp_right
      fun h => ⟨(MetricSpace.rescale_completeSpace_iff mS Δ⁻¹ hΔi).mpr hcS, h⟩

end DifferentialGeometry.Geometry.Metric

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Scaling

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem rescaledCarrier_minimizingDirections {S : Type} [mS : MetricSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [CompleteSpace S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    {r : ℕ∞} (κ : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _)) (hr : 2 ≤ r)
    (hκnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)))
    (hκsec : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w)
    {Δ : ℝ} (hΔ : 0 < Δ) {Y : Set S} (hY : IsClosed Y) (hYne : Y.Nonempty) (s : S) :
    ∃ κΔ : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2
        (TangentSpace (𝓡 2) : S → Type _),
      (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κΔ.sectionalCurvature x v w) ∧
      (letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
       (κΔ.finiteMinimizingDirectionsTo Y s).Nonempty ∧
         IsCompact (κΔ.finiteMinimizingDirectionsTo Y s)) ∧
      ∀ u : TangentSpace (𝓡 2) s,
        (letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
         u ∈ κΔ.finiteMinimizingDirectionsTo Y s) →
          Δ⁻¹ • u ∈ κ.finiteMinimizingDirectionsTo Y s := by
  obtain ⟨κΔ, -, hsec, -, hback, hpack⟩ :=
    Geometry.Metric.exists_rescaled_carrier_metric κ hκnorm hκsec hΔ
  refine ⟨κΔ, hsec, ?_, fun u hu => hback Y s u hu⟩
  have neZero_LFR28R12 : NeZero (Module.finrank ℝ E2) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let metric_LFR28R12 := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
  let bundle_LFR28R12 : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) :=
    ⟨κΔ.toRiemannianMetric⟩
  obtain ⟨hRiem, hcomp, hnorm⟩ := hpack
  have hYc : IsClosed Y := hY
  exact κΔ.finiteMinimizingDirectionsTo_nonempty_isCompact hr hnorm hYc hYne s

end DifferentialGeometry.Geometry.Metric.Scaling

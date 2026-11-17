module

public import DifferentialGeometry.Geometry.Metric.Scaling.CarrierRescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Metric Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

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

end DifferentialGeometry.Geometry.Collapse

import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.ReducedVolumeBounds

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

variable {H : ObservedHistory.{u}}

theorem regularizedStage_scalar_ge_of_stageMetric_scalar_ge {b B : ℝ}
    (hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ t ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -b ≤ metricScalarAt (H.stageMetric j t) x)
    (hB : b ≤ B) (first last : Fin (H.eventCount + 1)) (T u v : ℝ) :
    ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x :=
  fun j _ ht x => (neg_le_neg hB).trans
    (hfloor j.val _ (H.mapsTo_regularizedStage_Ioo T u v j.val ht) x)

theorem regularizedData_eq_of_scalar_lower_bound_le {b : ℝ} (H : ObservedHistory.{u})
    (hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ t ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -b ≤ metricScalarAt (H.stageMetric j t) x)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (T : ℝ) {B C : ℝ}
    (hB : b ≤ B) (hC : b ≤ C) (u v : ℝ) (p : (H.stage last).Carrier) :
    (∀ q : (H.stage first).Carrier,
      H.regularizedCost first last hle T B u v p q =
        H.regularizedCost first last hle T C u v p q) ∧
    (∀ q : (H.stage first).Carrier,
      H.regularizedDensity first last hle T B v p q =
        H.regularizedDensity first last hle T C v p q) ∧
    H.regularMinimizerEndpoints first last hle T B v p =
      H.regularMinimizerEndpoints first last hle T C v p := by
  have hcost : ∀ (u₀ D : ℝ), b ≤ D → ∀ q : (H.stage first).Carrier,
      H.regularizedCost first last hle T B u₀ v p q =
        H.regularizedCost first last hle T D u₀ v p q := by
    intro u₀ D hD q
    exact H.regularizedCost_congr_scalar_lower_bound first last hle T B D u₀ v
      (regularizedStage_scalar_ge_of_stageMetric_scalar_ge hfloor hB first last T u₀ v)
      (regularizedStage_scalar_ge_of_stageMetric_scalar_ge hfloor hD first last T u₀ v) p q
  have hdensity : ∀ q : (H.stage first).Carrier,
      H.regularizedDensity first last hle T B v p q =
        H.regularizedDensity first last hle T C v p q := by
    intro q
    unfold regularizedDensity
    rw [H.regularizedActionValues_congr_scalar_lower_bound first last hle T B C 0 v
      (regularizedStage_scalar_ge_of_stageMetric_scalar_ge hfloor hB first last T 0 v)
      (regularizedStage_scalar_ge_of_stageMetric_scalar_ge hfloor hC first last T 0 v) p q]
  have hscalar {D : ℝ} (hD : b ≤ D)
      (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier) (j) :
      ∀ᵐ t ∂volume.restrict
        (Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)),
        -D ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact regularizedStage_scalar_ge_of_stageMetric_scalar_ge hfloor hD first last T 0 v j t ht _
  have hcost0 := hcost 0 C hC
  have hendpoints :
      H.regularMinimizerEndpoints first last hle T B v p =
        H.regularMinimizerEndpoints first last hle T C v p := by
    ext q
    constructor
    · rintro ⟨α, hα, hp, hq, hcross, hact⟩
      refine ⟨α, hα, hp, hq, hcross, ?_⟩
      rw [← H.regularizedExtendedAction_congr_scalar_lower_bound first last T B C 0 v α hα
        (hscalar hB α) (hscalar hC α), hact, hcost0 q]
    · rintro ⟨α, hα, hp, hq, hcross, hact⟩
      refine ⟨α, hα, hp, hq, hcross, ?_⟩
      rw [H.regularizedExtendedAction_congr_scalar_lower_bound first last T B C 0 v α hα
        (hscalar hB α) (hscalar hC α), hact, hcost0 q]
  exact ⟨hcost u C hC, hdensity, hendpoints⟩

end ObservedHistory

namespace RetainedCoreHistory

theorem reducedVolume_eq_lintegral_of_scalar_lower_bound_le (H : RetainedCoreHistory.{u})
    {b : ℝ}
    (hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ t ∈ H.toHistory.stageDomain j,
      ∀ x : (H.stage j).Carrier, -b ≤ metricScalarAt (H.toHistory.stageMetric j t) x)
    (k : Fin (H.eventCount + 1)) (p : (H.stage k).Carrier) (T v : ℝ) {B₀ : ℝ}
    (hB₀ : b ≤ B₀)
    (hle : H.toHistory.activeStage (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2)) ≤ k) :
    H.reducedVolume k p T v =
      ∫⁻ q in H.toHistory.regularMinimizerEndpoints _ k hle T B₀ v p,
        H.toHistory.regularizedDensity _ k hle T B₀ v p q
        ∂riemannianVolumeMeasure ThreeModel
          (H.stage (H.toHistory.activeStage
            (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2)))).Carrier
          (H.toHistory.stageMetric _ (T - v ^ 2)) := by
  simp only [reducedVolume, dite_eq_left hle]
  refine (Filter.limsup_congr (Filter.eventually_atTop.2 ⟨B₀, fun B hB => ?_⟩)).trans
    (Filter.limsup_const _)
  have hdata := ObservedHistory.regularizedData_eq_of_scalar_lower_bound_le
    (H := H.toHistory) hfloor _ k hle T (hB₀.trans hB) hB₀ 0 v p
  rw [hdata.2.2]
  simp_rw [hdata.2.1]

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

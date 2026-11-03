module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalWeightedSemicontinuityPort
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalWeightedSemicontinuityPort

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (physicalWeightedCost_lsc_nonnegative_and_isCompact_sublevel)

private theorem physicalWeightedCost_lsc_nonnegative_and_minima_on_stage
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B Bsharp r A a b : ℝ) (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b)
    (hBsharp : 0 ≤ Bsharp) (hroom : (2 * Bsharp / 3) * b ^ 3 < r)
    (hupper : T ∈ H.stageDomain last)
    (hclock : ∀ w ∈ Icc a b,
      T - w ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      ∀ y : (H.stage j.val).Carrier,
        -B ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) y)
    (hsharp : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      ∀ y : (H.stage j.val).Carrier,
        -Bsharp ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) y)
    (x : (H.stage last).Carrier) (O : (H.stage first).Carrier) :
    let M : ℝ → WithTop ℝ := fun w => sInf (Set.range
      (H.physicalWeightedCost first last hle T B r A w x O))
    LowerSemicontinuousOn M (Icc a b) ∧ (∀ w ∈ Icc a b, 0 ≤ M w) ∧
    ∀ w ∈ Icc a b, ∃ q : (H.stage first).Carrier,
      M w = H.physicalWeightedCost first last hle T B r A w x O q ∧
      ∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle T B r A w x O q ≤
          H.physicalWeightedCost first last hle T B r A w x O y := by
  classical
  intro M
  let W : Icc a b × (H.stage first).Carrier → WithTop ℝ := fun z =>
    H.physicalWeightedCost first last hle T B r A z.1.val x O z.2
  have hW := ObservedHistory.physicalWeightedCost_lsc_nonnegative_and_isCompact_sublevel
    H first last hle T B Bsharp r A a b hr ha hab hBsharp hroom hupper hclock hscalar hsharp x O
  have hbdd (w : Icc a b) : BddBelow (Set.range fun y => W (w, y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hW.2.1 (w, y)⟩
  have hgen := LowerSemicontinuous.lowerSemicontinuous_sInf_of_isCompact_sublevel
    W hW.1 ⟨O⟩ hbdd hW.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact lowerSemicontinuous_restrict_iff.mp (by
      simpa only [M, W, Set.domRestrict_eq, Function.comp_def] using hgen.1)
  · intro w hw
    apply le_csInf ⟨_, Set.mem_range_self O⟩
    rintro _ ⟨y, rfl⟩
    exact hW.2.1 (⟨w, hw⟩, y)
  · intro w hw
    obtain ⟨q, hq⟩ := hgen.2 ⟨w, hw⟩
    refine ⟨q, by simpa only [M, W] using hq, ?_⟩
    intro y
    have hle := csInf_le (hbdd ⟨w, hw⟩) (Set.mem_range_self y)
    rw [hq] at hle
    simpa only [W] using hle

theorem physicalWeightedCost_minima_on_half_clock_of_cutoff_records
    (H : ObservedHistory.{u}) (parameters : CutoffParameters)
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T r A a b : ℝ) (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ^ 2 ≤ r ^ 2 / 2) (hT : 2 * r ^ 2 < T)
    (hupper : T ∈ H.stageDomain last)
    (hclock : ∀ w ∈ Icc a b,
      T - w ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (x : (H.stage last).Carrier) (O : (H.stage first).Carrier) :
    let M : ℝ → WithTop ℝ := fun w => sInf (Set.range
      (H.physicalWeightedCost first last hle T (3 / a₀) r A w x O))
    ∀ w ∈ Icc a b, ∃ q : (H.stage first).Carrier,
      M w = H.physicalWeightedCost first last hle T (3 / a₀) r A w x O q ∧
      ∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle T (3 / a₀) r A w x O q ≤
          H.physicalWeightedCost first last hle T (3 / a₀) r A w x O y := by
  have hb0 : 0 < b := ha.trans_le hab
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hT0 : 0 < T := by nlinarith
  let Bsharp : ℝ := 3 / (a₀ + T / 2)
  have hden : 0 < a₀ + T / 2 := by positivity
  have hBsharp : 0 < Bsharp := by dsimp only [Bsharp]; positivity
  have hBr : Bsharp * r ^ 2 < 3 := by
    dsimp only [Bsharp]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hblt : b < r := by nlinarith
  have hroom : (2 * Bsharp / 3) * b ^ 3 < r := by
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Bsharp / 3)
    have hcoef : (2 * Bsharp / 3) * b ^ 2 < 1 := by nlinarith
    have hm := mul_lt_mul_of_pos_right hcoef hb0
    nlinarith
  have hHI := (H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hscalar).1
  have hfloors (j : H.StageInterval first last) (s : ℝ)
      (hs : s ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val))
      (y : (H.stage j.val).Carrier) :
      -(3 / a₀) ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) y ∧
        -Bsharp ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) y := by
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs.1.le
    have hend : H.regularizedStageEnd T b j.val ≤ b := by
      have hh : T - max (T - b ^ 2) (H.time j.val) ≤ b ^ 2 := by
        have hm := le_max_left (T - b ^ 2) (H.time j.val)
        linarith
      exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq hb0.le)
    have hsb : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs0 (hs.2.le.trans hend) 2
    have hrecent : T / 2 ≤ T - s ^ 2 := by nlinarith
    have htime0 : 0 ≤ T - s ^ 2 := by linarith
    have htimeDen : 0 < a₀ + (T - s ^ 2) := by linarith
    have hR := (hHI j.val (T - s ^ 2) (H.mapsTo_regularizedStage_Ioo T 0 b j.val hs) y).2
    have hglobal : 3 / (a₀ + (T - s ^ 2)) ≤ 3 / a₀ := by
      apply (div_le_div_iff₀ htimeDen ha₀).mpr
      linarith
    have hnear : 3 / (a₀ + (T - s ^ 2)) ≤ Bsharp := by
      change 3 / (a₀ + (T - s ^ 2)) ≤ 3 / (a₀ + T / 2)
      apply (div_le_div_iff₀ htimeDen hden).mpr
      linarith
    constructor
    · exact (show -(3 / a₀) ≤ -3 / (a₀ + (T - s ^ 2)) by
        simpa only [neg_div] using neg_le_neg hglobal).trans hR
    · exact (show -Bsharp ≤ -3 / (a₀ + (T - s ^ 2)) by
        simpa only [neg_div] using neg_le_neg hnear).trans hR
  exact (H.physicalWeightedCost_lsc_nonnegative_and_minima_on_stage first last hle
    T (3 / a₀) Bsharp r A a b hr ha hab hBsharp.le hroom hupper hclock
    (fun j s hs y => (hfloors j s hs y).1)
    (fun j s hs y => (hfloors j s hs y).2) x O).2.2

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

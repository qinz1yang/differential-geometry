module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarNonnegativeHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridge

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def EventuallyNonnegativeScalar {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) : Prop :=
  ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ x : s.stage.Carrier, 0 ≤ metricScalarAt s.metric x

def NormalizedVolumeVanishes {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ T : ℝ,
    ∀ s : RegularSlice F.observation, T ≤ s.time →
      normalizedTotalVolume s < ENNReal.ofReal η

def NoFixedNormalizedSeedSequence {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) : Prop :=
  ∀ (S : LatePointSequence F) (a v : ℝ), 0 < a → 0 < v →
    ¬ (∀ j, HasNormalizedSeed (S.slices j) (S.point j) a v)

variable {P : OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem exists_nonnegative_slice_after
    (hn : ¬ EventuallyNegativeScalar F) (B : ℝ) :
    ∃ s : RegularSlice F.observation, B < s.time ∧ Nonempty s.stage.Carrier ∧
      ∀ x, 0 ≤ metricScalarAt s.metric x := by
  classical
  simp only [EventuallyNegativeScalar, not_exists, not_forall, not_lt] at hn
  obtain ⟨s, hs, hne, hR⟩ := hn B
  exact ⟨s, hs, hne, hR⟩

theorem eventuallyNonnegativeScalar_of_not_eventuallyNegative
    (H : AnalyticSurgeryProfile F δ) (hn : ¬ EventuallyNegativeScalar F) :
    EventuallyNonnegativeScalar F := by
  obtain ⟨s₀, _, _, h₀⟩ := exists_nonnegative_slice_after hn 0
  exact ⟨s₀.time, fun s hs => (regularSlice_nonnegative_volume H s₀ s hs h₀).1⟩

theorem normalizedVolumeVanishes_of_physical_bound
    (s₀ : RegularSlice F.observation)
    (hbound : ∀ s : RegularSlice F.observation, s₀.time ≤ s.time →
      sliceTotalVolume s ≤ sliceTotalVolume s₀) :
    NormalizedVolumeVanishes F := by
  let V := (sliceTotalVolume s₀).toReal
  have hfin : sliceTotalVolume s₀ ≠ ⊤ :=
    (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := ThreeModel) (M := s₀.stage.Carrier) s₀.metric).measure_univ_lt_top.ne
  have hlimit : Tendsto (fun t : ℝ => (Real.sqrt t⁻¹) ^ 3 * V) atTop (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hi
    simpa only [Function.comp_def, Real.sqrt_zero, zero_pow (by decide : 3 ≠ 0), zero_mul] using
      (hs.pow 3).mul_const V
  intro η hη
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlimit.eventually (gt_mem_nhds hη))
  refine ⟨max s₀.time T, fun s hs => ?_⟩
  have htime : s₀.time ≤ s.time := (le_max_left _ _).trans hs
  have hsmall := hT s.time ((le_max_right _ _).trans hs)
  change normalizedTotalVolume s < ENNReal.ofReal η
  rw [normalizedTotalVolume_eq]
  calc ENNReal.ofReal (Real.sqrt s.time⁻¹) ^ 3 * sliceTotalVolume s
      ≤ ENNReal.ofReal (Real.sqrt s.time⁻¹) ^ 3 * sliceTotalVolume s₀ := by
        gcongr
        exact hbound s htime
    _ = ENNReal.ofReal ((Real.sqrt s.time⁻¹) ^ 3 * V) := by
      rw [ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _),
        ENNReal.ofReal_pow (Real.sqrt_nonneg _), ENNReal.ofReal_toReal hfin]
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr hsmall

theorem normalizedVolumeVanishes_of_not_eventuallyNegative
    (H : AnalyticSurgeryProfile F δ) (hn : ¬ EventuallyNegativeScalar F) :
    NormalizedVolumeVanishes F := by
  obtain ⟨s₀, _, _, h₀⟩ := exists_nonnegative_slice_after hn 0
  exact normalizedVolumeVanishes_of_physical_bound s₀
    (fun s hs => (regularSlice_nonnegative_volume H s₀ s hs h₀).2)

theorem noFixedNormalizedSeedSequence_of_normalizedVolumeVanishes
    (hvol : NormalizedVolumeVanishes F) : NoFixedNormalizedSeedSequence F := by
  intro S a v ha hv hseed
  obtain ⟨T, hT⟩ := hvol (v * a ^ 3) (mul_pos hv (pow_pos ha _))
  obtain ⟨j, hj⟩ := ((tendsto_atTop.mp S.times_tendsto) T).exists
  have hball : ballVolume (S.slices j).normalizedMetric (S.point j) a ≤
      normalizedTotalVolume (S.slices j) := measure_mono (subset_univ _)
  exact (not_lt_of_ge ((hseed j).2.trans hball)) (hT (S.slices j) hj)

end DifferentialGeometry.RicciFlow.LongTime

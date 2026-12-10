module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InitialScalarFromSlabBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroWholeBallShi

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem exists_slab_scalar_le_add_near_end (s : RegularSlice F.observation)
    (y : ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount)).Carrier)
    {M : ℝ} (hM : metricScalarAt ((sliceSlab F s).flow.metric s.time) y ≤ M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t₁ : ℝ, (sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount) ≤ t₁ ∧
      t₁ < s.time ∧ metricScalarAt ((sliceSlab F s).flow.metric t₁) y ≤ M + ε := by
  have hlt := (sliceSlab F s).lt
  have hcont : ContinuousWithinAt
      (fun v => metricScalarAt ((sliceSlab F s).flow.metric v) y)
      (Icc ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) s.time) s.time :=
    ((sliceSlab F s).equation.scalarTime (K := Icc _ s.time)
      ⟨hlt.le, le_rfl⟩ (fun _ hv => hv) y).continuousWithinAt
  have hnear : ∀ᶠ v in 𝓝[Icc ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount))
      s.time] s.time, metricScalarAt ((sliceSlab F s).flow.metric v) y < M + ε :=
    hcont.eventually (Iio_mem_nhds (by linarith))
  have hI : Icc ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) s.time ∈
      𝓝[<] s.time := mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self
  have hnear' := hnear.filter_mono (nhdsWithin_le_of_mem hI)
  obtain ⟨t₁, h1, h2⟩ := (hnear'.and (Ioo_mem_nhdsLT hlt)).exists
  exact ⟨t₁, h2.1.le, h2.2, h1.le⟩

theorem initial_scalar_le_of_recent_neck_scalar_bound (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0)
    (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ T : ℝ, 0 < T ∧ ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ ρ : ℝ, 0 < ρ →
      (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
        (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
        ρ < Λ * (Hp.records n i).nominalRadius h) →
      ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ t₁ : ℝ,
      (sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount) ≤ t₁ → t₁ < s.time →
      ∀ (first : Fin ((sliceHistory F s).eventCount + 1))
        (hle : first ≤ Fin.last (sliceHistory F s).eventCount)
        (y : ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount)).Carrier)
        (A : BackwardPointTrace (sliceHistory F s).toHistory first
          (Fin.last (sliceHistory F s).eventCount) hle y),
      metricScalarAt ((sliceSlab F s).flow.metric t₁) y ≤ C₀ / ρ ^ 2 →
      4 * Ctime * (C₀ / ρ ^ 2) * (t₁ - (sliceHistory F s).time first) ≤ 1 →
      metricScalarAt ((sliceHistory F s).initialMetric first) (A.point first le_rfl hle) ≤
        4 * (C₀ / ρ ^ 2) := by
  obtain ⟨T, hT, hmic⟩ := micro_scale_le_neckRadius Hp Λ 1 hΛ one_pos
  refine ⟨T, hT, fun s hs ρ hρ hmicro C₀ hC₀ t₁ hlt ht₁ first hle y A hy htime => ?_⟩
  have hρn : ρ ≤ Hp.parameters.neckRadius s.time := by
    simpa using hmic s hs ρ hmicro
  have hrad := Hp.parameters.neckRadius_pos s.time s.positive.le
  have hq : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ C₀ / ρ ^ 2 := by
    calc (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hρn 2)
      _ = 1 / ρ ^ 2 := one_div _ |>.symm
      _ ≤ C₀ / ρ ^ 2 := by gcongr
  exact initial_scalar_le_of_slab_scalar_bound Hp s Ctime hP2 (by positivity) hq hlt ht₁ first hle y A hy htime

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.GlobalDepthTower
public import DifferentialGeometry.Geometry.Hyperbolic.TruncationVolume

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory Filter DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem exists_truncation_tail_volume_eq (H : FiniteVolumeHyperbolicModel.{u}) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ S : ℝ, 0 ≤ S → ∃ Tr : HyperbolicTruncation H,
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric (range Tr.inclusion)ᶜ =
        A * ENNReal.ofReal (Real.exp (-S)) := by
  obtain ⟨Tr₀, hT⟩ := exists_depth_tower H
  refine ⟨∑ i, Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus
    (Tr₀.cusp i).torusMetric univ, ?_, fun S hS => ?_⟩
  · rw [← Tr₀.volume_compl_range_inclusion]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) H.finite_volume
  · obtain ⟨Tr, hTr⟩ := hT S hS
    refine ⟨Tr, ?_⟩
    rw [hTr, Tr₀.volume_iUnion_cusp_tail (fun _ => S) (fun _ => hS), Finset.sum_mul]

theorem exists_truncation_tail_volume_lt (H : FiniteVolumeHyperbolicModel.{u})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Tr : HyperbolicTruncation H,
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric (range Tr.inclusion)ᶜ <
        ε := by
  obtain ⟨A, hA, hS⟩ := exists_truncation_tail_volume_eq H
  have h1 : Tendsto (fun S : ℝ => ENNReal.ofReal (Real.exp (-S))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun S : ℝ => A * ENNReal.ofReal (Real.exp (-S))) atTop (𝓝 (A * 0)) :=
    ENNReal.Tendsto.const_mul h1 (Or.inr hA.ne)
  rw [mul_zero] at h2
  obtain ⟨S, hlt, hS0⟩ := ((h2.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  obtain ⟨Tr, hTr⟩ := hS S hS0
  exact ⟨Tr, hTr ▸ hlt⟩

theorem exists_core_volume_ge (H : FiniteVolumeHyperbolicModel.{u}) {v : ℝ} (hv : 0 < v)
    (hvol : ENNReal.ofReal v ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ) :
    ∃ Tr : HyperbolicTruncation H, ENNReal.ofReal (3 * v / 4) ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric (range Tr.inclusion) := by
  obtain ⟨Tr, hTr⟩ := exists_truncation_tail_volume_lt H
    (ε := ENNReal.ofReal (v / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨Tr, ?_⟩
  let μ := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric
  have hsplit : μ univ ≤ μ (range Tr.inclusion) + μ (range Tr.inclusion)ᶜ := by
    calc μ univ = μ (range Tr.inclusion ∪ (range Tr.inclusion)ᶜ) := by rw [union_compl_self]
      _ ≤ _ := measure_union_le _ _
  have hle : ENNReal.ofReal v ≤ μ (range Tr.inclusion) + ENNReal.ofReal (v / 4) :=
    hvol.trans (hsplit.trans (add_le_add le_rfl hTr.le))
  have h34 : ENNReal.ofReal (3 * v / 4) = ENNReal.ofReal v - ENNReal.ofReal (v / 4) := by
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  rw [h34, tsub_le_iff_right]
  exact hle

end DifferentialGeometry.Geometry.Hyperbolic

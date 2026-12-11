module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureBounds
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Metric.PathLength
public import DifferentialGeometry.Analysis.Order.FirstExit

public section

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.RicciFlow DifferentialGeometry.Topology.Manifold.Background
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem smooth_path_first_exit (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    {a b K ℓ R : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hℓ : 0 ≤ ℓ)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (γ : ℝ → P.Carrier) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 γ (Icc (0 : ℝ) 1))
    (hlen : metricPathELength (S.metric b) γ 0 1 ≤ ENNReal.ofReal ℓ)
    (hroom : Real.exp (9 * K * (b - a)) * ℓ < R)
    (hRm : ∀ t ∈ Icc a b, ∀ x ∈ riemannianBallOf (S.metric t) (γ 0) R,
      Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤ K) :
    ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1,
      γ s ∈ riemannianBallOf (S.metric t) (γ 0) R := by
  let B := Real.exp (9 * K * (b - a))
  have hB : 0 < B := Real.exp_pos _
  have hB1 : 1 ≤ B := Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
  have hℓR : ℓ < R := (le_mul_of_one_le_left hℓ hB1).trans_lt hroom
  have hR : 0 < R := hℓ.trans_lt hℓR
  obtain ⟨C, _, hC⟩ := exists_curvature_bound_on_carrier_interval_of_isSolutionOn S hS hcarrier
  have hric : ∀ t ∈ Icc a b, ∀ x : P.Carrier, ∀ v : TangentSpace ThreeModel x,
      |ricciTensor (S.metric t) x v v| ≤
        ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt C) * (S.metric t).inner x v v := by
    intro t ht x v
    exact DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound S x v (hC t ht x)
  have hdist := edistCont_Icc S hS hcarrier hregular hric (γ 0)
  let J := Icc (0 : ℝ) 1
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : ℝ × J → ℝ≥0∞ := fun q => riemannianEDistOf (S.metric q.1) (γ 0) (γ q.2)
  have hfc : ContinuousOn f (Icc a b ×ˢ (univ : Set J)) := by
    have hγc : Continuous (fun s : J => γ s) := hγ.continuousOn.domRestrict
    exact hdist.comp (continuous_fst.prodMk (hγc.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hfinal : ∀ s : J, f (b, s) < ENNReal.ofReal R := by
    intro s
    have hp := edistOf_le_metricPathELength (S.metric b) s.property.1
      (hγ.mono (Icc_subset_Icc le_rfl s.property.2))
    exact (hp.trans ((metricPathELength_mono _ γ le_rfl s.property.2).trans hlen)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hℓR)
  suffices h : ∀ t ∈ Icc a b, ∀ s : J, f (t, s) < ENNReal.ofReal R by
    intro t ht s hs
    exact h t ht ⟨s, hs⟩
  apply DifferentialGeometry.Analysis.Order.compact_backward_first_exit hfc
    ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hroom) hfinal
  intro v hv hstay s
  have hquad : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ V : TangentSpace ThreeModel (γ z),
      (S.metric v).inner (γ z) V V ≤ B ^ 2 * (S.metric b).inner (γ z) V V := by
    intro z hz V
    have hzJ : z ∈ J := ⟨hz.1.le, hz.2.le⟩
    have hcurv : ∀ w ∈ Icc v b,
        normSq0S (S.metric w) (γ z) 4 (S.rm04 w (γ z)) ≤ K ^ 2 := by
      intro w hw
      exact (Real.sqrt_le_iff.mp (hRm w ⟨hv.1.trans hw.1, hw.2⟩ (γ z)
        (hstay w hw ⟨z, hzJ⟩))).2
    have hm := (metric_inner_exp_bounds_of_curvature_bound S hS
      (fun w hw => hcarrier ⟨hv.1.trans hw.1, hw.2⟩)
      (fun w hw => hregular ⟨hv.1.trans_lt hw.1, hw.2⟩)
      (γ z) hcurv ⟨le_rfl, hv.2⟩ ⟨hv.2, le_rfl⟩ V).2
    have hexp : Real.exp (2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt (K ^ 2) * |v - b|) ≤ B ^ 2 := by
      rw [Real.sqrt_sq hK, abs_of_nonpos (sub_nonpos.mpr hv.2)]
      change Real.exp (2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * K * -(v - b)) ≤
        Real.exp (9 * K * (b - a)) ^ 2
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hv.1)]
    exact hm.trans (mul_le_mul_of_nonneg_right hexp (metric_inner_self_nonneg _ _ _))
  have hlength := DifferentialGeometry.metricPathELength_le_of_inner_le (I := ThreeModel)
    (S.metric v) (S.metric b) γ hB.le hquad
  have hp := edistOf_le_metricPathELength (S.metric v) s.property.1
    (hγ.mono (Icc_subset_Icc le_rfl s.property.2))
  have hb := hp.trans ((metricPathELength_mono _ γ le_rfl s.property.2).trans
    (hlength.trans (mul_le_mul' le_rfl hlen)))
  simpa only [← ENNReal.ofReal_mul hB.le] using hb

end DifferentialGeometry.RicciFlow.LongTime

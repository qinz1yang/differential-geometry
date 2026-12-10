module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornSeparationSliceTransfer
public import DifferentialGeometry.Analysis.Calculus.SqrtPerturbation
public import DifferentialGeometry.Topology.Filter.AtTop

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem eventually_seedDist_le (E : MetricCutCapEvent P Q a s) {o p' : P.Carrier}
    {o' y : Q.Carrier} (hco : E.RegularCrossing o o') (hcp : E.RegularCrossing p' y) {r d : ℝ}
    (hd0 : 0 ≤ d) (hd : riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.outputMetric o' y = ENNReal.ofReal d)
    (hr : 17 * (d + 1) < 16 * r)
    (hK : IsCompact (riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.terminal.metric
      ⟨o, hco.mem_terminalRegularRegion E⟩ r))
    (hKold : Subtype.val '' riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.terminal.metric
      ⟨o, hco.mem_terminalRegularRegion E⟩ r ⊆ interior (Subtype.val '' E.old))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[<] s, riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (E.incoming.flow.metric t) o p' ≤
      riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.outputMetric o' y + ENNReal.ofReal η := by
  have : SigmaCompactSpace E.incoming.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        E.incoming.terminalRegularOpen.isOpen)
  have ho : o ∈ E.incoming.terminalRegularOpen := hco.mem_terminalRegularRegion E
  obtain ⟨F, hFsrc, -, hFo, -, hcrossF, hmetric⟩ :=
    RegularCrossing.exists_survivor_partialDiffeomorph E (p := ⟨o, ho⟩) hco
  set K := riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.terminal.metric ⟨o, ho⟩ r with hKdef
  have hKF : K ⊆ F.source := by
    intro z hz
    rw [hFsrc]
    exact hKold ⟨z, hz, rfl⟩
  have hr0 : 0 < r := by linarith
  set η' := min η (1 / 2) with hη'def
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  set ε := min (1 / 2) (η' / (2 * (d + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  set L := Real.sqrt ((1 - ε)⁻¹) with hLdef
  have hL0 : 0 < L := Real.sqrt_pos.mpr (inv_pos.mpr (by linarith))
  have hL2 : L ^ 2 = (1 - ε)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (by linarith))
  have hLd : L * d < d + η' :=
    DifferentialGeometry.Analysis.sqrt_inv_sub_mul_lt_add_of_le hd0 hη'0 hε0 hε1 (min_le_right _ _)
  obtain ⟨t0, ht0, hq⟩ := E.terminal.exists_compact_relative_quad_bound hK hε0
  filter_upwards [Ioo_mem_nhdsLT ht0.2,
    E.terminal.eventually_riemannianBallOf_subset_image_closedBall ⟨o, ho⟩ hr0 hK] with t ht hsub
  set R2 := d + η' with hR2def
  have hR2 : 0 < R2 := by positivity
  have hR2r : R2 < 16 * r / 17 := by
    have : η' ≤ 1 / 2 := min_le_right _ _
    linarith
  have hballK : riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      ((E.incoming.flow.metric t).restrictOpen E.incoming.terminalRegularOpen)
      ⟨o, ho⟩ R2 ⊆ K := by
    intro z hz
    have h1 := riemannianEDistOf_le_restrictOpen (E.incoming.flow.metric t)
      E.incoming.terminalRegularOpen ⟨o, ho⟩ z
    have hzb : z.val ∈ riemannianBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (E.incoming.flow.metric t) o
        (16 * r / 17) := by
      change riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (E.incoming.flow.metric t) o z.val < _
      exact lt_of_le_of_lt (h1.trans hz) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hR2r)
    obtain ⟨w, hw, hwz⟩ := hsub hzb
    have hwz' : w = z := Subtype.ext hwz
    exact hwz' ▸ hw
  have hcpt : IsCompact (riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      ((E.incoming.flow.metric t).restrictOpen E.incoming.terminalRegularOpen)
      ⟨o, ho⟩ R2) :=
    hK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hballK
  have hlower : ∀ z ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      ((E.incoming.flow.metric t).restrictOpen E.incoming.terminalRegularOpen) ⟨o, ho⟩ R2,
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        ((E.incoming.flow.metric t).restrictOpen E.incoming.terminalRegularOpen).inner z v v ≤
          L ^ 2 * E.outputMetric.inner (F z) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) z v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) z v) := by
    intro z hz v
    have hzK := hballK hz
    rw [hmetric z (hKF hzK) v v, hL2]
    have hb := (abs_le.mp (hq t ht z hzK v)).2
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    linarith
  have hcap := DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
    ((E.incoming.flow.metric t).restrictOpen E.incoming.terminalRegularOpen)
    E.outputMetric F ⟨o, ho⟩ hR2 hL0 hcpt (hballK.trans hKF) hlower
  have hy : y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.outputMetric (F ⟨o, ho⟩) (R2 / L) := by
    change riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.outputMetric (F ⟨o, ho⟩) y <
      ENNReal.ofReal (R2 / L)
    rw [hFo, hd, ENNReal.ofReal_lt_ofReal_iff (by positivity), lt_div_iff₀ hL0]
    linarith
  obtain ⟨z, hz, hzy⟩ := hcap hy
  have hzc : E.RegularCrossing z.val y := hzy ▸ hcrossF z (hKF (hballK hz))
  have hzp : z.val = p' := E.regularCrossing_left_unique hzc hcp
  have h1 := riemannianEDistOf_le_restrictOpen (E.incoming.flow.metric t)
    E.incoming.terminalRegularOpen ⟨o, ho⟩ z
  rw [hzp] at h1
  refine (h1.trans hz).trans ?_
  rw [hd, ENNReal.ofReal_add hd0 hη'0.le]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _))

theorem seedDist_seq_le (E : MetricCutCapEvent P Q a s) {o p' : P.Carrier}
    {o' y : Q.Carrier} (hco : E.RegularCrossing o o') (hcp : E.RegularCrossing p' y) {r d : ℝ}
    (hd0 : 0 ≤ d) (hd : riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.outputMetric o' y = ENNReal.ofReal d)
    (hr : 17 * (d + 1) < 16 * r)
    (hK : IsCompact (riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.terminal.metric
      ⟨o, hco.mem_terminalRegularRegion E⟩ r))
    (hKold : Subtype.val '' riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.terminal.metric
      ⟨o, hco.mem_terminalRegularRegion E⟩ r ⊆ interior (Subtype.val '' E.old))
    {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (E.incoming.flow.metric (v n)) o p' ≤
      riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) E.outputMetric o' y + ENNReal.ofReal η :=
  (tendsto_nhdsLT_of_mem_Ioo hv hvt).eventually
    (E.eventually_seedDist_le hco hcp hd0 hd hr hK hKold hη)



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

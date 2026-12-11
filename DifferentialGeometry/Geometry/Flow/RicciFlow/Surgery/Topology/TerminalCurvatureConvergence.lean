module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Convergence
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Curvature.OperatorNaturality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section


open Bundle Manifold Filter Set
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.tendsto_inner (L : G.TerminalLimitMetric)
    (x : G.terminalRegularOpen) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    Tendsto (fun t => ((G.flow.metric t).restrictOpen G.terminalRegularOpen).inner x v w)
      (𝓝[<] s) (𝓝 (L.metric.inner x v w)) := by
  let A := Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x w w)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hbound⟩ := L.converges {x} isCompact_singleton 0 (ε / (A + 1))
    (div_pos hε (by linarith))
  filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht
  have hdiff := metricDifference_abs_le
    ((G.flow.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x v w
  have hb := (hbound t ht x (mem_singleton x)).le
  have hmul := mul_le_mul_of_nonneg_right hb hA
  have hh : ε / (A + 1) * A < ε := by
    have h := (div_mul_cancel₀ ε (by linarith : A + 1 ≠ 0))
    have hp : 0 < ε / (A + 1) := div_pos hε (by linarith)
    nlinarith
  rw [Real.dist_eq]
  exact hdiff.trans_lt (by simpa only [mul_assoc, A] using hmul.trans_lt hh)

private theorem terminalCurvature_delta_bounds {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    let δ := min (1 / 6) (ε / (A + 1))
    0 < δ ∧ δ ≤ 1 / 6 ∧ δ * A < ε := by
  dsimp only
  have hpos : 0 < A + 1 := lt_add_of_le_of_pos hA zero_lt_one
  have hδ : 0 < min (1 / 6) (ε / (A + 1)) :=
    lt_min (by norm_num) (div_pos hε hpos)
  refine ⟨hδ, min_le_left _ _, ?_⟩
  have hm := (le_div_iff₀ hpos).mp (min_le_right (1 / 6) (ε / (A + 1)))
  exact (mul_lt_mul_of_pos_left (lt_add_one A) hδ).trans_le hm

theorem TerminalLimitMetric.tendsto_metricRm04StandardAt (L : G.TerminalLimitMetric)
    (x : G.terminalRegularOpen) (v w u z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    Tendsto (fun t => metricRm04StandardAt
      ((G.flow.metric t).restrictOpen G.terminalRegularOpen) x v w u z)
      (𝓝[<] s) (𝓝 (metricRm04StandardAt L.metric x v w u z)) := by
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.metric)) ∞ := by
    exact
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.metric))
  let A := Real.sqrt (L.metric.inner x z z) *
      Real.sqrt (L.metric.inner x (riemannOp (cov := leviCivitaConnection L.metric) x v w u)
        (riemannOp (cov := leviCivitaConnection L.metric) x v w u)) +
      864 * Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x w w) *
        Real.sqrt (L.metric.inner x u u) * Real.sqrt (L.metric.inner x z z)
  have hA : 0 ≤ A :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (1 / 6) (ε / (A + 1))
  obtain ⟨hδ, hδ6, hδA⟩ := terminalCurvature_delta_bounds hA hε
  obtain ⟨d0, hd0, hb0⟩ := L.converges {x} isCompact_singleton 0 δ hδ
  obtain ⟨d1, hd1, hb1⟩ := L.converges {x} isCompact_singleton 1 δ hδ
  obtain ⟨d2, hd2, hb2⟩ := L.converges {x} isCompact_singleton 2 δ hδ
  filter_upwards [Ioo_mem_nhdsLT (max_lt hd0.2 (max_lt hd1.2 hd2.2))] with t ht
  have hjet : ∀ k ≤ 2, metricDerivNorm k
      ((G.flow.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x ≤ δ := by
    intro k hk
    cases k with
    | zero =>
      exact (hb0 t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
    | succ k =>
      cases k with
      | zero =>
        exact (hb1 t ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
      | succ k =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk))
        subst k
        exact (hb2 t ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
  have hn : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) * δ ≤ 1 / 2 := by
    simp only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    linarith only [hδ6]
  have hb := metricRm04_difference_le_of_metricDerivNorm_le L.metric
    ((G.flow.metric t).restrictOpen G.terminalRegularOpen) x hδ.le
    (by linarith only [hδ6]) hn hjet v w u z
  rw [Real.dist_eq]
  exact hb.trans_lt hδA

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.tendsto_leastCurvatureOperatorEigenvalueAt
    (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen) :
    Tendsto (fun t => leastCurvatureOperatorEigenvalueAt (G.flow.metric t) x.1
      (metricAlgebraicCurvatureTensorAt (G.flow.metric t) x.1)) (𝓝[<] s)
      (𝓝 (leastCurvatureOperatorEigenvalueAt L.metric x (metricAlgebraicCurvatureTensorAt L.metric x))) := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let : SigmaCompactSpace G.terminalRegularOpen := inferInstance
  let g (t : ℝ) := (G.flow.metric t).restrictOpen G.terminalRegularOpen
  have hg : ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      Tendsto (fun t => (g t).inner x v w) (𝓝[<] s) (𝓝 (L.metric.inner x v w)) :=
    L.tendsto_inner x
  have hA : ∀ v w u z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      Tendsto (fun t => tensor04StandardAt (metricAlgebraicCurvatureTensorAt (g t) x).1 v w u z)
        (𝓝[<] s) (𝓝 (tensor04StandardAt (metricAlgebraicCurvatureTensorAt L.metric x).1 v w u z)) :=
    L.tendsto_metricRm04StandardAt x
  have h := leastCurvatureOperatorEigenvalueAt_tendsto_of_components
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g := g) (A := fun t => metricAlgebraicCurvatureTensorAt (g t) x)
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) L.metric x (metricAlgebraicCurvatureTensorAt L.metric x) hg hA
  simpa only [g, leastCurvatureOperatorEigenvalueAt_restrictOpen] using h

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

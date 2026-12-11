module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedTransfer.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessUniformTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Perelman.CanonicalNeighborhood

universe u

section Margins

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {eps eps' C1 C2 m : ℝ} {x : M}

theorem hasMargins_monoEps {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x} (h : W.HasMargins m)
    (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) : (W.monoEps heps hsmall).HasMargins m := by
  obtain ⟨hshape, hrad, hin, hout, hdeep⟩ := h
  have halt : (W.monoEps heps hsmall).alternative =
      W.alternative.monoEps W.eps_pos heps hsmall := rfl
  refine ⟨?_, hrad, hin, hout, ?_⟩
  · rw [halt]
    rcases hshape with ⟨n, hn⟩ | ⟨c, d, hcd⟩
    · exact Or.inl ⟨_, by rw [hn]; rfl⟩
    · exact Or.inr ⟨_, d, by rw [hcd]; rfl⟩
  · intro c d heq
    rw [halt] at heq
    cases hW : W.alternative with
    | neck data =>
      rw [hW] at heq
      cases heq
    | cap data deep =>
      rw [hW] at heq
      change DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap (data.monoEps heps hsmall) deep =
        DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d at heq
      cases heq
      exact hdeep _ _ hW
    | positive whole data sec =>
      rw [hW] at heq
      cases heq
    | round whole data =>
      rw [hW] at heq
      cases heq

end Margins

namespace MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

variable {E : EventData.MetricCutCapEvent P Q a s} {p : P.Carrier} {q : Q.Carrier}
  {ηfine ηout C1 C2 m : ℝ} {k : ℕ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.BufferedFootprintData.ratio_tendsto_one
    (D : E.BufferedFootprintData p q ηout C1 C2 m k) :
    Tendsto (fun n => metricScalarAt (E.incoming.flow.metric (D.v n)) p /
      metricScalarAt E.outputMetric q) atTop (𝓝 1) := by
  have h := D.scalar_tendsto.div_const (metricScalarAt E.outputMetric q)
  rwa [div_self D.Q_pos.ne'] at h

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.BufferedTransferData.ηfine_lt_ηout
    (D : E.BufferedTransferData p q ηfine ηout C1 C2 m k) :
    0 < ηfine ∧ ηfine < ηout ∧ ηout < 1 / 11 := by
  obtain ⟨n, W, -, -⟩ := D.fine.exists
  have h0 : 0 < ηfine := W.eps_pos
  have h1 : ηfine ≤ ηout / 2 := D.ηfine_le.trans (Geometry.Neck.neckModelTolerance_le _)
  exact ⟨h0, by linarith, D.ηout_lt⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.BufferedTransferData.gradient_bound
    (D : E.BufferedTransferData p q ηfine ηout C1 C2 m k) {C2' : ℝ} (hC : C2 ≤ C2')
    (w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel q) :
    |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) q w)| ≤
      C2' * metricScalarAt E.outputMetric q * Real.sqrt (metricScalarAt E.outputMetric q) *
        Real.sqrt (E.outputMetric.inner q w w) := by
  obtain ⟨u, hu1, hu2⟩ := D.gradient_tendsto w
  have hev : ∀ᶠ n in atTop,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ)
          (metricScalarAt (E.incoming.flow.metric (D.v n))) p u)| ≤
        C2 * metricScalarAt (E.incoming.flow.metric (D.v n)) p *
          Real.sqrt (metricScalarAt (E.incoming.flow.metric (D.v n)) p) *
          Real.sqrt ((E.incoming.flow.metric (D.v n)).inner p u u) := by
    filter_upwards [D.fine] with n hn
    obtain ⟨W, -, -⟩ := hn
    exact W.gradient u
  have hR := ((tendsto_const_nhds (x := C2)).mul D.scalar_tendsto).mul
    D.scalar_tendsto.sqrt
  have hlim := le_of_tendsto_of_tendsto hu1.abs (hR.mul hu2.sqrt) hev
  have hQ := D.Q_pos
  exact hlim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hQ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.spatialWitness_of_bufferedTransfer
    (D : E.BufferedTransferData p q ηfine ηout C1 C2 m k) {C1out C2out : ℝ}
    (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ηout C1out C2out q,
      W.capTubeHasNeckChart ηout := by
  obtain ⟨hf0, hf1, hf2⟩ := D.ηfine_lt_ηout
  have hα : 0 < ηout / 2 := by linarith
  have hsmall : 2 * (ηout / 2) < 1 / 11 := by linarith
  have hQ := D.Q_pos
  obtain ⟨δ, hδ, hT⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.exists_uniform_comparison_transport_tolerance (P := P.Carrier) hα
      hsmall D.m_pos D.m_le D.one_le_C1 D.one_le_C2 (half_pos hQ)
  have hlow : ∀ᶠ n in atTop, metricScalarAt E.outputMetric q / 2 ≤
      metricScalarAt (E.incoming.flow.metric (D.v n)) p :=
    D.scalar_tendsto.eventually (eventually_ge_nhds (half_lt_self hQ))
  obtain ⟨n, ⟨W, hWc, hWm⟩, hfoot, ⟨Cmp⟩, hQn⟩ :=
    (D.fine.and (D.footprint.and ((D.comparison δ hδ).and hlow))).exists
  have hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2) := D.ηfine_le
  have hnt : Geometry.Neck.neckModelTolerance (ηout / 2) < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le _).trans_lt (by linarith)
  have hW'c := hWc.mono_eps hle hnt hle hnt
  have hW'm := hasMargins_monoEps hWm hle hnt
  have h2α : 2 * (ηout / 2) = ηout := by ring
  have hord : max 2 ⌈(2 * (ηout / 2))⁻¹⌉₊ ≤ k := by
    rw [h2α]
    exact D.order_le
  have hcpt := (Geometry.Metric.isClosed_riemannianClosedBallOf
    (E.incoming.flow.metric (D.v n)) p
    ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
      Real.sqrt (metricScalarAt (E.incoming.flow.metric (D.v n)) p))).isCompact
  have hC2 : C2 ≤ C2out := by linarith [D.one_le_C2]
  have hgrad : ∀ w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (D.J p),
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) (D.J p) w)| ≤
        C2out * metricScalarAt E.outputMetric (D.J p) *
          Real.sqrt (metricScalarAt E.outputMetric (D.J p)) *
          Real.sqrt (E.outputMetric.inner (D.J p) w w) := by
    rw [D.J_apply]
    exact D.gradient_bound hC2
  obtain ⟨Wo, hWo, -⟩ := hT (E.incoming.flow.metric (D.v n)) p (W.monoEps hle hnt) hW'c
    hW'm hQn D.U hcpt hfoot Q.Carrier E.outputMetric D.J D.U_sub
    (Cmp.mono (subset_refl _) hord le_rfl) C2out h2 hgrad
  rw [← h2α, ← D.J_apply]
  exact ⟨Wo.enlargeConstants h1 le_rfl, hWo.enlarge_constants h1 le_rfl⟩

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.LongTime

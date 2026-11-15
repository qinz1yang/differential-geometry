module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessUniformTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open Perelman.CanonicalNeighborhood.FiniteHorn

universe u

section Margins

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}
  {eps eps' C1 C2 m : ℝ} {x : M}

theorem hasMargins_monoEps {W : Geometry.Neck.SpatialCanonicalWitness g eps C1 C2 x} (h : W.HasMargins m)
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
      change Geometry.Neck.SpatialCanonicalAlternative.cap (data.monoEps heps hsmall) deep =
        Geometry.Neck.SpatialCanonicalAlternative.cap c d at heq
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

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

structure BufferedFootprintData (E : MetricCutCapEvent P Q a s) (p : P.Carrier)
    (q : Q.Carrier) (ηout C1 C2 m : ℝ) (k : ℕ) where
  ηout_lt : ηout < 1 / 11
  one_le_C1 : 1 ≤ C1
  one_le_C2 : 1 ≤ C2
  m_pos : 0 < m
  m_le : m ≤ 1 / 2
  order_le : max 2 ⌈ηout⁻¹⌉₊ ≤ k
  J : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P.Carrier Q.Carrier ∞
  J_apply : J p = q
  U : Opens P.Carrier
  U_sub : (U : Set P.Carrier) ⊆ J.source
  v : ℕ → ℝ
  v_mem : ∀ n, v n ∈ Ioo a s
  v_tendsto : Tendsto v atTop (𝓝 s)
  Q_pos : 0 < metricScalarAt E.outputMetric q
  scalar_tendsto : Tendsto (fun n => metricScalarAt (E.incoming.flow.base.metric (v n)) p) atTop
    (𝓝 (metricScalarAt E.outputMetric q))
  footprint : ∀ᶠ n in atTop,
    riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (E.incoming.flow.base.metric (v n)) p
      ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
        Real.sqrt (metricScalarAt (E.incoming.flow.base.metric (v n)) p)) ⊆ U
  comparison : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun _ => E.incoming.flow.base.metric (v n))
      (fun _ => E.outputMetric) J U {0} k δ)
  gradient_tendsto : ∀ w : TangentSpace Topology.Manifold.ThreeSpaceModel q, ∃ u : TangentSpace Topology.Manifold.ThreeSpaceModel p,
    Tendsto (fun n => (show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ)
        (metricScalarAt (E.incoming.flow.base.metric (v n))) p u)) atTop
      (𝓝 (show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) q w)) ∧
    Tendsto (fun n => (E.incoming.flow.base.metric (v n)).inner p u u) atTop
      (𝓝 (E.outputMetric.inner q w w))

structure BufferedTransferData (E : MetricCutCapEvent P Q a s) (p : P.Carrier)
    (q : Q.Carrier) (ηfine ηout C1 C2 m : ℝ) (k : ℕ) extends
    E.BufferedFootprintData p q ηout C1 C2 m k where
  ηfine_le : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2)
  fine : ∀ᶠ n in atTop, ∃ W : Geometry.Neck.SpatialCanonicalWitness (E.incoming.flow.base.metric (v n)) ηfine
    C1 C2 p, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m

variable {E : MetricCutCapEvent P Q a s} {p : P.Carrier} {q : Q.Carrier}
  {ηfine ηout C1 C2 m : ℝ} {k : ℕ}

def BufferedTransferData.ofFootprint
    (D : E.BufferedFootprintData p q ηout C1 C2 m k)
    (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hfine : ∀ᶠ n in atTop, ∃ W : Geometry.Neck.SpatialCanonicalWitness (E.incoming.flow.base.metric (D.v n))
      ηfine C1 C2 p, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m) :
    E.BufferedTransferData p q ηfine ηout C1 C2 m k :=
  { D with ηfine_le := hle, fine := hfine }

theorem BufferedFootprintData.ratio_tendsto_one
    (D : E.BufferedFootprintData p q ηout C1 C2 m k) :
    Tendsto (fun n => metricScalarAt (E.incoming.flow.base.metric (D.v n)) p /
      metricScalarAt E.outputMetric q) atTop (𝓝 1) := by
  have h := D.scalar_tendsto.div_const (metricScalarAt E.outputMetric q)
  rwa [div_self D.Q_pos.ne'] at h

theorem BufferedTransferData.ηfine_lt_ηout
    (D : E.BufferedTransferData p q ηfine ηout C1 C2 m k) :
    0 < ηfine ∧ ηfine < ηout ∧ ηout < 1 / 11 := by
  obtain ⟨n, W, -, -⟩ := D.fine.exists
  have h0 : 0 < ηfine := W.eps_pos
  have h1 : ηfine ≤ ηout / 2 := D.ηfine_le.trans (Geometry.Neck.neckModelTolerance_le _)
  exact ⟨h0, by linarith, D.ηout_lt⟩

theorem BufferedTransferData.gradient_bound
    (D : E.BufferedTransferData p q ηfine ηout C1 C2 m k) {C2' : ℝ} (hC : C2 ≤ C2')
    (w : TangentSpace Topology.Manifold.ThreeSpaceModel q) :
    |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) q w)| ≤
      C2' * metricScalarAt E.outputMetric q * Real.sqrt (metricScalarAt E.outputMetric q) *
        Real.sqrt (E.outputMetric.inner q w w) := by
  obtain ⟨u, hu1, hu2⟩ := D.gradient_tendsto w
  have hev : ∀ᶠ n in atTop,
      |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ)
          (metricScalarAt (E.incoming.flow.base.metric (D.v n))) p u)| ≤
        C2 * metricScalarAt (E.incoming.flow.base.metric (D.v n)) p *
          Real.sqrt (metricScalarAt (E.incoming.flow.base.metric (D.v n)) p) *
          Real.sqrt ((E.incoming.flow.base.metric (D.v n)).inner p u u) := by
    filter_upwards [D.fine] with n hn
    obtain ⟨W, -, -⟩ := hn
    exact W.gradient u
  have hR := ((tendsto_const_nhds (x := C2)).mul D.scalar_tendsto).mul
    D.scalar_tendsto.sqrt
  have hlim := le_of_tendsto_of_tendsto hu1.abs (hR.mul hu2.sqrt) hev
  have hQ := D.Q_pos
  exact hlim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hQ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem spatialWitness_of_bufferedTransfer
    (D : E.BufferedTransferData p q ηfine ηout C1 C2 m k) {C1out C2out : ℝ}
    (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out) :
    ∃ W : Geometry.Neck.SpatialCanonicalWitness E.outputMetric ηout C1out C2out q,
      W.capTubeHasNeckChart ηout := by
  obtain ⟨hf0, hf1, hf2⟩ := D.ηfine_lt_ηout
  have hα : 0 < ηout / 2 := by linarith
  have hsmall : 2 * (ηout / 2) < 1 / 11 := by linarith
  have hQ := D.Q_pos
  obtain ⟨δ, hδ, hT⟩ :=
    Geometry.Neck.SpatialCanonicalWitness.exists_uniform_comparison_transport_tolerance (P := P.Carrier) hα
      hsmall D.m_pos D.m_le D.one_le_C1 D.one_le_C2 (half_pos hQ)
  have hlow : ∀ᶠ n in atTop, metricScalarAt E.outputMetric q / 2 ≤
      metricScalarAt (E.incoming.flow.base.metric (D.v n)) p :=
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
    (E.incoming.flow.base.metric (D.v n)) p
    ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
      Real.sqrt (metricScalarAt (E.incoming.flow.base.metric (D.v n)) p))).isCompact
  have hC2 : C2 ≤ C2out := by linarith [D.one_le_C2]
  have hgrad : ∀ w : TangentSpace Topology.Manifold.ThreeSpaceModel (D.J p),
      |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) (D.J p) w)| ≤
        C2out * metricScalarAt E.outputMetric (D.J p) *
          Real.sqrt (metricScalarAt E.outputMetric (D.J p)) *
          Real.sqrt (E.outputMetric.inner (D.J p) w w) := by
    rw [D.J_apply]
    exact D.gradient_bound hC2
  obtain ⟨Wo, hWo, -⟩ := hT (E.incoming.flow.base.metric (D.v n)) p (W.monoEps hle hnt) hW'c
    hW'm hQn D.U hcpt hfoot Q.Carrier E.outputMetric D.J D.U_sub
    (Geometry.Metric.Comparison.MetricComparisonOn.mono Cmp (subset_refl _) hord le_rfl) C2out h2 hgrad
  rw [← h2α, ← D.J_apply]
  exact ⟨Wo.enlargeConstants h1 le_rfl, hWo.enlarge_constants h1 le_rfl⟩

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarNegDefect
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TrackedBall
public import DifferentialGeometry.Geometry.Curvature.RicciBounds

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem flow_scalar_nonpos_of_defect (K : EventData.ObservedHistory.{u}) (i : Fin K.eventCount)
    {z : (K.stage i.castSucc).Carrier} {a' η : ℝ} (ha' : a' ∈ Ico (K.time i.castSucc) (K.time i.succ))
    (ha0 : 0 < a') (hη : η ≤ 1)
    (hdef : ∀ t ∈ Ico a' (K.time i.succ), ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      |2 * t * ricciTensor ((K.event i).incoming.flow.metric t) z V V +
          ((K.event i).incoming.flow.metric t).inner z V V| ≤
        η * ((K.event i).incoming.flow.metric t).inner z V V) :
    ∀ᶠ t in 𝓝[<] (K.time i.succ),
      metricScalarAt ((K.event i).incoming.flow.metric t) z ≤ 0 := by
  filter_upwards [Ico_mem_nhdsLT ha'.2] with t ht
  exact scalar_nonpos_of_quad_defect _ z (lt_of_lt_of_le ha0 ht.1) hη (hdef t ht)

theorem tracked_survives_event_of_good (K : EventData.ObservedHistory.{u}) {i : Fin K.eventCount}
    {pr : CutoffParameters} (R : GeometricCutoffRecord K i pr) {Λ K0 η : ℝ}
    (hΛ : 1 ≤ Λ) {a' : ℝ} (ha' : a' ∈ Ico (K.time i.castSucc) (K.time i.succ)) (ha0 : 0 < a')
    (hK0 : 0 ≤ K0) (hKΛ : 2 * (9 * K0) < Λ ^ 2)
    (hδ : ∀ j, R.delta j ≤ 1 / 8646) (hnom : ∀ h, Λ * R.nominalRadius h ≤ Real.sqrt a')
    {j0 : Fin (K.eventCount + 1)} (hle : j0 ≤ i.castSucc) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X)
    (hY : IsPreconnected {z | ∃ x ∈ B, TrackedAt K hle J x z})
    (hV : IsOpen {z | ∃ x ∈ B, TrackedAt K hle J x z})
    (hB : ∀ z ∈ {z | ∃ x ∈ B, TrackedAt K hle J x z}, ∀ t ∈ Ico a' (K.time i.succ),
      (K.event i).incoming.riemannNorm t z ≤ K0 / t)
    {x₀ : X} (hx₀ : x₀ ∈ B) {z₀ : (K.stage i.castSucc).Carrier}
    (hz₀ : TrackedAt K hle J x₀ z₀) (hη : η ≤ 1)
    (hdef : ∀ t ∈ Ico a' (K.time i.succ), ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z₀,
      |2 * t * ricciTensor ((K.event i).incoming.flow.metric t) z₀ V V +
          ((K.event i).incoming.flow.metric t).inner z₀ V V| ≤
        η * ((K.event i).incoming.flow.metric t).inner z₀ V V) :
    ∃ E : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (K.event i).incoming.terminalRegularOpen (K.stage i.succ).Carrier ∞,
      (∀ x ∈ B, ∀ z, TrackedAt K hle J x z →
        ∃ h : z ∈ (K.event i).incoming.terminalRegularRegion,
          (⟨z, h⟩ : (K.event i).incoming.terminalRegularOpen) ∈ E.source ∧
          TrackedAt K (hle.trans i.castSucc_lt_succ.le) J x (E ⟨z, h⟩)) ∧
      ∀ z ∈ E.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (K.event i).outputMetric.inner (E z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z w) =
          (K.event i).terminal.metric.inner z v w := by
  have hsq : Real.sqrt a' ^ 2 = a' := Real.sq_sqrt ha0.le
  refine tracked_survives_event K R (Real.sqrt_pos.mpr ha0) hΛ hKΛ hδ hnom hle J B hY hV ha'
    (fun z hz t ht => ?_) hx₀ hz₀ (flow_scalar_nonpos_of_defect K i ha' ha0 hη hdef)
  rw [hsq]
  exact (hB z hz t ht).trans (div_le_div_of_nonneg_left hK0 ha0 ht.1)

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem sqrt_normSq_riemann_le_of_ricci_defect {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric)
    (x : P.Carrier) {t η : ℝ} (ht : 0 < t) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |2 * t * ricciTensor g x V V + g.inner x V V| ≤ η * g.inner x V V) :
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 189 / t := by
  have hq : ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x, |ricciTensor g x V V| ≤ (1 / t) * g.inner x V V := by
    intro V
    have h1 := hdef V
    have hg : 0 ≤ g.inner x V V := metric_inner_self_nonneg _ _ _
    have h2 : |2 * t * ricciTensor g x V V| ≤ 2 * g.inner x V V := by
      have := abs_sub_abs_le_abs_sub (2 * t * ricciTensor g x V V) (-(g.inner x V V))
      rw [abs_neg, abs_of_nonneg hg] at this
      have h3 : |2 * t * ricciTensor g x V V - -g.inner x V V| = |2 * t * ricciTensor g x V V + g.inner x V V| := by
        rw [sub_neg_eq_add]
      nlinarith [h1, h3]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)] at h2
    rw [show 1 / t * g.inner x V V = g.inner x V V / t by ring, le_div_iff₀ ht]
    nlinarith [h2]
  have hRic := DifferentialGeometry.Geometry.Curvature.sqrt_normSq0S_ricci_le_of_quad g x (by positivity) hq
  have hthree := sqrt_normSq_metricRm04_le_ricci_three g x finrank_euclideanSpace_fin
  calc Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 63 * (3 * (1 / t)) := hthree.trans (by linarith)
    _ = 189 / t := by ring

theorem riemannNorm_le_of_defect {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {t η : ℝ} (z : P.Carrier) (ht : 0 < t) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      |2 * t * ricciTensor (G.flow.metric t) z V V + (G.flow.metric t).inner z V V| ≤
        η * (G.flow.metric t).inner z V V) :
    G.riemannNorm t z ≤ 189 / t :=
  sqrt_normSq_riemann_le_of_ricci_defect (G.flow.metric t) z ht hη hdef

theorem tracked_survives_event_of_defect (K : EventData.ObservedHistory.{u}) {i : Fin K.eventCount}
    {pr : CutoffParameters} (R : GeometricCutoffRecord K i pr) {Λ η : ℝ}
    (hΛ : 1 ≤ Λ) {a' : ℝ} (ha' : a' ∈ Ico (K.time i.castSucc) (K.time i.succ)) (ha0 : 0 < a')
    (hKΛ : 2 * (9 * 189) < Λ ^ 2)
    (hδ : ∀ j, R.delta j ≤ 1 / 8646) (hnom : ∀ h, Λ * R.nominalRadius h ≤ Real.sqrt a')
    {j0 : Fin (K.eventCount + 1)} (hle : j0 ≤ i.castSucc) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X)
    (hY : IsPreconnected {z | ∃ x ∈ B, TrackedAt K hle J x z})
    (hV : IsOpen {z | ∃ x ∈ B, TrackedAt K hle J x z})
    (hη : η ≤ 1)
    (hdef : ∀ z ∈ {z | ∃ x ∈ B, TrackedAt K hle J x z}, ∀ t ∈ Ico a' (K.time i.succ),
      ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        |2 * t * ricciTensor ((K.event i).incoming.flow.metric t) z V V +
            ((K.event i).incoming.flow.metric t).inner z V V| ≤
          η * ((K.event i).incoming.flow.metric t).inner z V V)
    {x₀ : X} (hx₀ : x₀ ∈ B) {z₀ : (K.stage i.castSucc).Carrier}
    (hz₀ : TrackedAt K hle J x₀ z₀) :
    ∃ E : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (K.event i).incoming.terminalRegularOpen (K.stage i.succ).Carrier ∞,
      (∀ x ∈ B, ∀ z, TrackedAt K hle J x z →
        ∃ h : z ∈ (K.event i).incoming.terminalRegularRegion,
          (⟨z, h⟩ : (K.event i).incoming.terminalRegularOpen) ∈ E.source ∧
          TrackedAt K (hle.trans i.castSucc_lt_succ.le) J x (E ⟨z, h⟩)) ∧
      ∀ z ∈ E.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (K.event i).outputMetric.inner (E z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z w) =
          (K.event i).terminal.metric.inner z v w :=
  tracked_survives_event_of_good K R hΛ ha' ha0 (by norm_num) hKΛ hδ hnom hle J B hY hV
    (fun z hz t ht => riemannNorm_le_of_defect _ z (ha0.trans_le ht.1) hη (hdef z hz t ht))
    hx₀ hz₀ hη (hdef z₀ ⟨x₀, hx₀, hz₀⟩ · ·)

end DifferentialGeometry.RicciFlow.LongTime

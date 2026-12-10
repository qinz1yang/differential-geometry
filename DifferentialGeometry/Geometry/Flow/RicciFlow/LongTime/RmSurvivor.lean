module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentProtection
public import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.HeatFlow

public section
section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_regularCrossing_of_protected
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p)
    (hOld : (H.event i).old = (H.event i).transition.trace.retainedCore)
    (x : (H.event i).incoming.terminalRegularOpen)
    (hanchor : metricScalarAt (H.event i).terminal.metric x ≤
      ((p.protectedRadius (H.time i.succ)) ^ 2)⁻¹) :
    ∃ q : (H.stage i.succ).Carrier, (H.event i).RegularCrossing x.val q := by
  have hx : x.val ∈ interior (Subtype.val '' (H.event i).old) := by
    rw [hOld]
    exact R.protected_interior x hanchor
  let W : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen :=
    ⟨{y | y.val ∈ interior (Subtype.val '' (H.event i).old)},
      isOpen_interior.preimage continuous_subtype_val⟩
  obtain ⟨F, _, hcross, _⟩ :=
    (H.event i).exists_survivor_partialDiffeomorph W ⟨x, hx⟩ (fun _ hy => hy)
  exact ⟨F x, hcross x hx⟩

theorem terminal_scalar_le_of_eventually
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (T : G.TerminalLimitMetric) (x : G.terminalRegularOpen) {L : ℝ}
    (h : ∀ᶠ t in 𝓝[<] s, metricScalarAt (G.flow.metric t) x.val ≤ L) :
    metricScalarAt T.metric x ≤ L := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hclose := T.eventually_scalar_close_on_compact (K := {x}) isCompact_singleton hε
  obtain ⟨t, ht1, ht2⟩ := (h.and hclose).exists
  have := ht2 x rfl
  rw [abs_lt] at this
  linarith [this.1]

theorem exists_regularCrossing_of_flow_nonpos
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p)
    (hOld : (H.event i).old = (H.event i).transition.trace.retainedCore)
    (x : (H.event i).incoming.terminalRegularOpen)
    (hflow : ∀ᶠ t in 𝓝[<] (H.time i.succ),
      metricScalarAt ((H.event i).incoming.flow.metric t) x.val ≤ 0) :
    ∃ q : (H.stage i.succ).Carrier, (H.event i).RegularCrossing x.val q :=
  exists_regularCrossing_of_protected R hOld x
    ((terminal_scalar_le_of_eventually (H.event i).terminal x hflow).trans
      (inv_nonneg.mpr (sq_nonneg _)))

theorem survivor_chart_of_protected_anchor
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p) {r Λ K : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ) (hKΛ : 2 * K < Λ ^ 2)
    (hδ : ∀ j, R.delta j ≤ 1 / 8646)
    (hnom : ∀ h, Λ * R.nominalRadius h ≤ r)
    {U : Set (H.event i).incoming.terminalRegularOpen} (hU : IsPreconnected U)
    (hscalar : ∀ x ∈ U, metricScalarAt (H.event i).terminal.metric x ≤ K / r ^ 2)
    {x : (H.event i).incoming.terminalRegularOpen} (hx : x ∈ U)
    (hanchor : metricScalarAt (H.event i).terminal.metric x ≤
      ((p.protectedRadius (H.time i.succ)) ^ 2)⁻¹) :
    ∃ E : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i).incoming.terminalRegularOpen (H.stage i.succ).Carrier ∞,
      U ⊆ E.source ∧
      (∀ z ∈ E.source, (H.event i).RegularCrossing z.val (E z)) ∧
      ∀ z ∈ E.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (H.event i).outputMetric.inner (E z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z w) =
          (H.event i).terminal.metric.inner z v w := by
  obtain ⟨q, hq⟩ := exists_regularCrossing_of_protected R R.old_eq_retained x hanchor
  obtain ⟨E, hUE, _, hcrossE, hmetric⟩ :=
    survivor_chart_of_nominal_threshold R hr hΛ hKΛ hδ hnom hU hscalar hx hq
  exact ⟨E, hUE, hcrossE, hmetric⟩

theorem survivor_chart_of_flow_scalar
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p) {r Λ K : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ) (hKΛ : 2 * K < Λ ^ 2)
    (hδ : ∀ j, R.delta j ≤ 1 / 8646)
    (hnom : ∀ h, Λ * R.nominalRadius h ≤ r)
    {U : Set (H.event i).incoming.terminalRegularOpen} (hU : IsPreconnected U)
    (hflowU : ∀ y ∈ U, ∀ᶠ t in 𝓝[<] (H.time i.succ),
      metricScalarAt ((H.event i).incoming.flow.metric t) y.val ≤ K / r ^ 2)
    {x : (H.event i).incoming.terminalRegularOpen} (hx : x ∈ U)
    (hflowx : ∀ᶠ t in 𝓝[<] (H.time i.succ),
      metricScalarAt ((H.event i).incoming.flow.metric t) x.val ≤ 0) :
    ∃ E : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i).incoming.terminalRegularOpen (H.stage i.succ).Carrier ∞,
      U ⊆ E.source ∧
      (∀ z ∈ E.source, (H.event i).RegularCrossing z.val (E z)) ∧
      ∀ z ∈ E.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (H.event i).outputMetric.inner (E z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z w) =
          (H.event i).terminal.metric.inner z v w :=
  survivor_chart_of_protected_anchor R hr hΛ hKΛ hδ hnom hU
    (fun y hy => terminal_scalar_le_of_eventually (H.event i).terminal y (hflowU y hy)) hx
    ((terminal_scalar_le_of_eventually (H.event i).terminal x hflowx).trans
      (inv_nonneg.mpr (sq_nonneg _)))

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem mem_terminalRegularRegion_of_bound {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) {x : P.Carrier} {V : Set P.Carrier} (hV : IsOpen V) (hxV : x ∈ V)
    {a' : ℝ} (ha' : a' ∈ Ico a s) {B : ℝ}
    (hB : ∀ y ∈ V, ∀ t ∈ Ico a' s, G.riemannNorm t y ≤ B) :
    x ∈ G.terminalRegularRegion :=
  ⟨V, hV, hxV, a', ha', max B 0, le_max_right _ _,
    fun y hy t ht => (hB y hy t ht).trans (le_max_left _ _)⟩

theorem flow_scalar_le_of_riemannNorm {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (t : ℝ) (y : P.Carrier) {K r : ℝ}
    (h : G.riemannNorm t y ≤ K / r ^ 2) :
    metricScalarAt (G.flow.metric t) y ≤ (9 * K) / r ^ 2 :=
  scalar_le_nine_rm_bound P (G.flow.metric t) y h

theorem isPreconnected_preimage_terminalRegularOpen {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) {Y : Set P.Carrier} (hY : IsPreconnected Y)
    (hsub : Y ⊆ G.terminalRegularRegion) :
    IsPreconnected {y : G.terminalRegularOpen | y.val ∈ Y} := by
  have himg : Subtype.val '' {y : G.terminalRegularOpen | y.val ∈ Y} = Y := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
  have hind : Topology.IsInducing (Subtype.val : G.terminalRegularOpen → P.Carrier) :=
    Topology.IsEmbedding.subtypeVal.isInducing
  rw [← hind.isPreconnected_image, himg]
  exact hY

theorem survivor_chart_of_rm_bound
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p) {r Λ K : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ) (hKΛ : 2 * (9 * K) < Λ ^ 2)
    (hδ : ∀ j, R.delta j ≤ 1 / 8646)
    (hnom : ∀ h, Λ * R.nominalRadius h ≤ r)
    {Y : Set (H.stage i.castSucc).Carrier} (hY : IsPreconnected Y)
    {V : Set (H.stage i.castSucc).Carrier} (hV : IsOpen V) (hYV : Y ⊆ V)
    {a' : ℝ} (ha' : a' ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (hB : ∀ y ∈ V, ∀ t ∈ Ico a' (H.time i.succ),
      (H.event i).incoming.riemannNorm t y ≤ K / r ^ 2)
    {x : (H.stage i.castSucc).Carrier} (hx : x ∈ Y)
    (hflowx : ∀ᶠ t in 𝓝[<] (H.time i.succ),
      metricScalarAt ((H.event i).incoming.flow.metric t) x ≤ 0) :
    ∃ E : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i).incoming.terminalRegularOpen (H.stage i.succ).Carrier ∞,
      (∀ y ∈ Y, ∃ h : y ∈ (H.event i).incoming.terminalRegularRegion,
        (⟨y, h⟩ : (H.event i).incoming.terminalRegularOpen) ∈ E.source) ∧
      (∀ z ∈ E.source, (H.event i).RegularCrossing z.val (E z)) ∧
      ∀ z ∈ E.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (H.event i).outputMetric.inner (E z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z w) =
          (H.event i).terminal.metric.inner z v w := by
  have hreg : Y ⊆ (H.event i).incoming.terminalRegularRegion := fun y hy =>
    mem_terminalRegularRegion_of_bound (H.event i).incoming hV (hYV hy) ha' hB
  have hU := isPreconnected_preimage_terminalRegularOpen (H.event i).incoming hY hreg
  obtain ⟨E, hUE, hcross, hmetric⟩ := survivor_chart_of_flow_scalar R hr hΛ
    (K := 9 * K) hKΛ hδ hnom hU
    (fun y hy => by
      have hyV := hYV hy
      filter_upwards [Ico_mem_nhdsLT ha'.2] with t ht
      have := hB y.val hyV t ht
      exact flow_scalar_le_of_riemannNorm (H.event i).incoming t y.val this)
    (x := ⟨x, hreg hx⟩) hx hflowx
  exact ⟨E, fun y hy => ⟨hreg hy, hUE hy⟩, hcross, hmetric⟩

end DifferentialGeometry.RicciFlow.LongTime

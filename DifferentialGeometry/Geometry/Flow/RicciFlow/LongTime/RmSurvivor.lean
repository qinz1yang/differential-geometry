import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnchorSurvivor
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentProtection
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem mem_terminalRegularRegion_of_bound {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) {x : P.Carrier} {V : Set P.Carrier} (hV : IsOpen V) (hxV : x ∈ V)
    {a' : ℝ} (ha' : a' ∈ Ico a s) {B : ℝ}
    (hB : ∀ y ∈ V, ∀ t ∈ Ico a' s, G.riemannNorm t y ≤ B) :
    x ∈ G.terminalRegularRegion :=
  ⟨V, hV, hxV, a', ha', max B 0, le_max_right _ _,
    fun y hy t ht => (hB y hy t ht).trans (le_max_left _ _)⟩

theorem flow_scalar_le_of_riemannNorm {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (t : ℝ) (y : P.Carrier) {K r : ℝ}
    (h : G.riemannNorm t y ≤ K / r ^ 2) :
    metricScalarAt (G.flow.base.metric t) y ≤ (9 * K) / r ^ 2 :=
  scalar_le_nine_rm_bound P (G.flow.base.metric t) y h

theorem isPreconnected_preimage_terminalRegularOpen {P : OrientedThreeStage.{u}} {a s : ℝ}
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
    Topology.IsInducing.subtypeVal
  rw [← hind.isPreconnected_image, himg]
  exact hY

theorem survivor_chart_of_rm_bound
    {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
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
      metricScalarAt ((H.event i).incoming.flow.base.metric t) x ≤ 0) :
    ∃ E : PartialDiffeomorph ThreeModel ThreeModel
        (H.event i).incoming.terminalRegularOpen (H.stage i.succ).Carrier ∞,
      (∀ y ∈ Y, ∃ h : y ∈ (H.event i).incoming.terminalRegularRegion,
        (⟨y, h⟩ : (H.event i).incoming.terminalRegularOpen) ∈ E.source) ∧
      (∀ z ∈ E.source, (H.event i).RegularCrossing z.val (E z)) ∧
      ∀ z ∈ E.source, ∀ v w : TangentSpace ThreeModel z,
        (H.event i).outputMetric.inner (E z)
          (mfderiv ThreeModel ThreeModel E z v) (mfderiv ThreeModel ThreeModel E z w) =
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

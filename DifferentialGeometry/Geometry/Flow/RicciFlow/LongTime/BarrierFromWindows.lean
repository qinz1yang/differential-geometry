module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedBarrier

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hFront_of_collar {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters}
    {i : Fin H.eventCount} (R : GeometricCutoffRecord H i pp) {Dc : ℝ}
    (hlocal : ∀ y ∈ frontier (range (H.event i).oldOutput),
      ∃ (b : (H.event i).RetainedBoundaryIndex)
        (c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
          (R.static b).inclusion ((R.static b).witness.retained c) = y)
    (hwin : ∀ (b : (H.event i).RetainedBoundaryIndex)
        (c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 →
      ∃ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius, ‖x.val‖ < Dc + 1 ∧
        (R.static b).window x = (R.static b).inclusion ((R.static b).witness.retained c)) :
    ∀ y ∈ frontier (range (H.event i).oldOutput),
      ∃ (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
        (R.static b).window x = y ∧ ‖x.val‖ < Dc + 1 := by
  intro y hy
  obtain ⟨b, c, hc, rfl⟩ := hlocal y hy
  obtain ⟨x, hx, hxe⟩ := hwin b c hc
  exact ⟨b, x, hxe, hx⟩

theorem barrier_of_frontier_windows {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters}
    {i : Fin H.eventCount} (R : GeometricCutoffRecord H i pp) {Dc : ℝ}
    (hFront : ∀ y ∈ frontier (range (H.event i).oldOutput),
      ∃ (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
        (R.static b).window x = y ∧ ‖x.val‖ < Dc + 1)
    {U : Set (H.stage i.succ).Carrier} (hU : IsPreconnected U)
    (hfree : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
      ‖x.val‖ < Dc + 1 → (R.static b).window x ∉ U)
    {x : (H.event i).incoming.terminalRegularOpen} {y : (H.stage i.succ).Carrier}
    (hy : y ∈ U) (hcross : (H.event i).RegularCrossing x.val y) :
    U ⊆ interior (range (H.event i).oldOutput) := by
  refine barrier_of_no_frontier hU hy hcross (Set.disjoint_left.mpr fun q hqU hqF => ?_)
  obtain ⟨b, w, hw, hn⟩ := hFront q hqF
  exact hfree b w hn (hw ▸ hqU)

theorem preconnected_subset_interior_oldOutput_of_no_cap_event {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters}
    (T₀ θ Dc r K : ℝ) (W : Fin H.eventCount → Prop)
    (records : ∀ i : Fin H.eventCount, T₀ - θ ≤ H.time i.succ → GeometricCutoffRecord H i pp)
    (hFront : ∀ (j : Fin H.eventCount) (hj : T₀ - θ ≤ H.time j.succ),
      ∀ y ∈ frontier (range (H.event j).oldOutput),
        ∃ (b : (H.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
          ((records j hj).static b).window x = y ∧ ‖x.val‖ < Dc + 1)
    (c : ∀ i : Fin H.eventCount, W i → (H.stage i.succ).Carrier)
    (CAPat : Fin H.eventCount → Prop) (hno : ∀ i, ¬ CAPat i)
    (hAbs : ∀ (i : Fin H.eventCount) (hi : T₀ - θ ≤ H.time i.succ),
      ∀ (hW : W i) (U : Set (H.stage i.succ).Carrier),
      U ⊆ riemannianBallOf (H.event i).outputMetric (c i hW) (20 * r) →
      (∀ y ∈ U, metricScalarAt (H.event i).outputMetric y ≤ (9 * K) / r ^ 2) →
      (∃ (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
        ‖x.val‖ < Dc + 1 ∧ ((records i hi).static b).window x ∈ U) → CAPat i)
    (hold : ∀ (i : Fin H.eventCount) (hW : W i), ¬ (T₀ - θ ≤ H.time i.succ) →
      ∀ U : Set (H.stage i.succ).Carrier,
      U ⊆ riemannianBallOf (H.event i).outputMetric (c i hW) (20 * r) → IsPreconnected U →
      (∀ y ∈ U, metricScalarAt (H.event i).outputMetric y ≤ (9 * K) / r ^ 2) →
      ∀ (x : (H.event i).incoming.terminalRegularOpen) (y : (H.stage i.succ).Carrier),
        y ∈ U → (H.event i).RegularCrossing x.val y →
        U ⊆ interior (range (H.event i).oldOutput)) :
    ∀ (i : Fin H.eventCount) (hW : W i) (U : Set (H.stage i.succ).Carrier),
      U ⊆ riemannianBallOf (H.event i).outputMetric (c i hW) (20 * r) → IsPreconnected U →
      (∀ y ∈ U, metricScalarAt (H.event i).outputMetric y ≤ (9 * K) / r ^ 2) →
      ∀ (x : (H.event i).incoming.terminalRegularOpen) (y : (H.stage i.succ).Carrier),
        y ∈ U → (H.event i).RegularCrossing x.val y →
        U ⊆ interior (range (H.event i).oldOutput) := by
  intro i hW U hUb hU hs x y hy hc
  by_cases hi : T₀ - θ ≤ H.time i.succ
  · refine barrier_of_frontier_windows (records i hi) (hFront i hi) hU ?_ hy hc
    intro b w hw hmem
    exact hno i (hAbs i hi hW U hUb hs ⟨b, w, hw, hmem⟩)
  · exact hold i hW hi U hUb hU hs x y hy hc

theorem preconnected_subset_interior_oldOutput_of_no_cap_event_young {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters}
    (T₀ θ Dc r K : ℝ) (W : Fin H.eventCount → Prop)
    (hyoung : ∀ i, W i → T₀ - θ ≤ H.time i.succ)
    (records : ∀ i : Fin H.eventCount, T₀ - θ ≤ H.time i.succ → GeometricCutoffRecord H i pp)
    (hFront : ∀ (j : Fin H.eventCount) (hj : T₀ - θ ≤ H.time j.succ),
      ∀ y ∈ frontier (range (H.event j).oldOutput),
        ∃ (b : (H.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
          ((records j hj).static b).window x = y ∧ ‖x.val‖ < Dc + 1)
    (c : ∀ i : Fin H.eventCount, W i → (H.stage i.succ).Carrier)
    (CAPat : Fin H.eventCount → Prop) (hno : ∀ i, ¬ CAPat i)
    (hAbs : ∀ (i : Fin H.eventCount) (hi : T₀ - θ ≤ H.time i.succ),
      ∀ (hW : W i) (U : Set (H.stage i.succ).Carrier),
      U ⊆ riemannianBallOf (H.event i).outputMetric (c i hW) (20 * r) →
      (∀ y ∈ U, metricScalarAt (H.event i).outputMetric y ≤ (9 * K) / r ^ 2) →
      (∃ (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
        ‖x.val‖ < Dc + 1 ∧ ((records i hi).static b).window x ∈ U) → CAPat i) :
    ∀ (i : Fin H.eventCount) (hW : W i) (U : Set (H.stage i.succ).Carrier),
      U ⊆ riemannianBallOf (H.event i).outputMetric (c i hW) (20 * r) → IsPreconnected U →
      (∀ y ∈ U, metricScalarAt (H.event i).outputMetric y ≤ (9 * K) / r ^ 2) →
      ∀ (x : (H.event i).incoming.terminalRegularOpen) (y : (H.stage i.succ).Carrier),
        y ∈ U → (H.event i).RegularCrossing x.val y →
        U ⊆ interior (range (H.event i).oldOutput) :=
  preconnected_subset_interior_oldOutput_of_no_cap_event T₀ θ Dc r K W records hFront c CAPat hno hAbs
    (fun i hW hi => absurd (hyoung i hW) hi)

theorem age_le_of_scalar {q a S c₀ θ τ r K : ℝ} (hq : 0 < q) (hc : 0 < c₀) (hr : 0 < r)
    (hτ : 0 < τ) (ha : a < τ * r ^ 2) (hS1 : c₀ * q ≤ S) (hS2 : S ≤ 9 * K / r ^ 2)
    (hτK : 9 * K * τ ≤ c₀ * θ) : a ≤ θ * q⁻¹ := by
  by_contra h
  rw [not_le] at h
  have h1 : θ < a * q := by
    have := mul_lt_mul_of_pos_right h hq
    rwa [mul_assoc, inv_mul_cancel₀ hq.ne', mul_one] at this
  have hr2 : 0 < r ^ 2 := by positivity
  have h2 : c₀ * q * r ^ 2 ≤ 9 * K := by
    have := (hS1.trans hS2)
    rw [le_div_iff₀ hr2] at this
    exact this
  have h3 : θ < τ * r ^ 2 * q := by
    have : a * q < τ * r ^ 2 * q := mul_lt_mul_of_pos_right ha hq
    linarith only [h1, this]
  have h4 : c₀ * θ < c₀ * (τ * r ^ 2 * q) := mul_lt_mul_of_pos_left h3 hc
  have h5 : c₀ * q * r ^ 2 * τ ≤ 9 * K * τ := mul_le_mul_of_nonneg_right h2 hτ.le
  nlinarith only [h4, h5, hτK]

end DifferentialGeometry.RicciFlow.LongTime

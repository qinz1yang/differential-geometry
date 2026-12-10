module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SmoothDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.FirstExitUpperSemicontinuity
public import DifferentialGeometry.Analysis.ODE.FirstExit

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem edist_le_add_of_slab_ricci (H : ObservedHistory.{u})
    (e : Fin H.eventCount) {s t ℓ : ℝ} (hℓ : 0 < ℓ) (hst : s ≤ t) (hs : H.time e.castSucc < s)
    (ht : t < H.time e.succ) (p q : (H.stage e.castSucc).Carrier)
    (hRic : ∀ r ∈ Ioo s t, ∀ z : (H.stage e.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf ((H.event e).incoming.flow.metric r) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf ((H.event e).incoming.flow.metric r) q z < ENNReal.ofReal ℓ) →
      ricciTensor ((H.event e).incoming.flow.metric r) z ξ ξ ≤
        (3 / ℓ ^ 2) * ((H.event e).incoming.flow.metric r).inner z ξ ξ) :
    riemannianEDistOf ((H.event e).incoming.flow.metric s) p q ≤
      riemannianEDistOf ((H.event e).incoming.flow.metric t) p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) :=
  edist_le_add_of_local_ricci_upper_bound (H.event e).incoming.flow
    (H.event e).incoming.equation hst hℓ
    (fun _ hr => ⟨hs.le.trans hr.1, lt_of_le_of_lt hr.2 ht⟩)
    (fun _ hr => ⟨hs.trans hr.1, hr.2.trans ht⟩) p q hRic

theorem firstExit_distance (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {a t ℓ : ℝ} (hℓ : 0 < ℓ) (hat : a ≤ t) (ha : H.time e.castSucc < a)
    (ht : t < H.time e.succ) (p q : (H.stage e.castSucc).Carrier) {X : ℝ≥0∞}
    (hmargin : riemannianEDistOf ((H.event e).incoming.flow.metric t) p q +
      ENNReal.ofReal ((8 / ℓ) * (t - a)) < X)
    (hRic : ∀ s ∈ Ioo a t,
      riemannianEDistOf ((H.event e).incoming.flow.metric s) p q < X →
      ∀ z : (H.stage e.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf ((H.event e).incoming.flow.metric s) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf ((H.event e).incoming.flow.metric s) q z < ENNReal.ofReal ℓ) →
      ricciTensor ((H.event e).incoming.flow.metric s) z ξ ξ ≤
        (3 / ℓ ^ 2) * ((H.event e).incoming.flow.metric s).inner z ξ ξ) :
    ∀ s ∈ Icc a t, riemannianEDistOf ((H.event e).incoming.flow.metric s) p q ≤
      riemannianEDistOf ((H.event e).incoming.flow.metric t) p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) := by
  refine DifferentialGeometry.Analysis.ODE.le_add_of_forall_lt_ennreal
    (f := fun s => riemannianEDistOf ((H.event e).incoming.flow.metric s) p q)
    (a := a) (t := t) (C := 8 / ℓ) (X := X) hat ?_ ?_ ?_ ?_
  · positivity
  · intro s hs hgood
    exact H.edist_le_add_of_slab_ricci e hℓ hs.2 (ha.trans_le hs.1) ht p q
      (fun r hr z ξ hz => hRic r ⟨hs.1.trans_lt hr.1, hr.2⟩ (hgood r hr) z ξ hz)
  · intro s hs hX
    obtain ⟨s₁, has₁, hs₁, hnear⟩ := LongTime.Local.edist_lt_near_left (H.event e).incoming.flow
      (H.event e).incoming.equation hs.1
      (fun r hr => ⟨ha.trans_le hr.1, lt_of_le_of_lt (hr.2.trans hs.2) ht⟩) p q hX
    exact ⟨s₁, ⟨has₁, hs₁⟩, hnear⟩
  · exact hmargin

theorem firstExit_distance_of_window_ricci
    (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {a t ℓ : ℝ} (hℓ : 0 < ℓ) (hat : a ≤ t) (ha : H.time e.castSucc < a)
    (ht : t < H.time e.succ) (p q : (H.stage e.castSucc).Carrier) {X : ℝ≥0∞}
    (hmargin : riemannianEDistOf ((H.event e).incoming.flow.metric t) p q +
      ENNReal.ofReal ((8 / ℓ) * (t - a)) < X)
    (hRic : ∀ s ∈ Icc a t,
      (∀ u ∈ Ioo s t,
        riemannianEDistOf ((H.event e).incoming.flow.metric u) p q < X) →
      ∀ u ∈ Ioo s t,
      ∀ z : (H.stage e.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf ((H.event e).incoming.flow.metric u) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf ((H.event e).incoming.flow.metric u) q z < ENNReal.ofReal ℓ) →
      ricciTensor ((H.event e).incoming.flow.metric u) z ξ ξ ≤
        (3 / ℓ ^ 2) * ((H.event e).incoming.flow.metric u).inner z ξ ξ) :
    ∀ s ∈ Icc a t, riemannianEDistOf ((H.event e).incoming.flow.metric s) p q ≤
      riemannianEDistOf ((H.event e).incoming.flow.metric t) p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) := by
  refine DifferentialGeometry.Analysis.ODE.le_add_of_forall_lt_ennreal
    (f := fun s => riemannianEDistOf ((H.event e).incoming.flow.metric s) p q)
    (a := a) (t := t) (C := 8 / ℓ) (X := X) hat ?_ ?_ ?_ ?_
  · positivity
  · intro s hs hgood
    exact H.edist_le_add_of_slab_ricci e hℓ hs.2 (ha.trans_le hs.1) ht p q
      (hRic s hs hgood)
  · intro s hs hX
    obtain ⟨s₁, has₁, hs₁, hnear⟩ := LongTime.Local.edist_lt_near_left (H.event e).incoming.flow
      (H.event e).incoming.equation hs.1
      (fun r hr => ⟨ha.trans_le hr.1, lt_of_le_of_lt (hr.2.trans hs.2) ht⟩) p q hX
    exact ⟨s₁, ⟨has₁, hs₁⟩, hnear⟩
  · exact hmargin

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

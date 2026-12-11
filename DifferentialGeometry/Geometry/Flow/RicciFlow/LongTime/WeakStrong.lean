module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageContinuity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

def SurvAt (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) (s : ℝ) : Prop :=
  ∃ h : j0 ≤ actS K s, ∀ x ∈ B, ∃ z, TrackedAt K h J x z

def DefectAllAt (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) (η s : ℝ) : Prop :=
  ∀ (h : j0 ≤ actS K s), ∀ x ∈ B, ∀ z, TrackedAt K h J x z →
    ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z, DefectAt K (actS K s) z V η s

def WeakAt (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) (η s : ℝ) : Prop :=
  SurvAt K j0 J B s ∧ DefectAllAt K j0 J B η s

theorem defectAt_mono (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    (z : (K.stage j).Carrier) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) {η η' : ℝ} (r : ℝ) (h : η ≤ η')
    (hd : DefectAt K j z V η r) : DefectAt K j z V η' r := by
  unfold DefectAt at *
  have hnn : 0 ≤ (K.stageMetric j r).inner z V V := by
    rcases eq_or_ne V 0 with hV | hV
    · rw [hV]; simp
    · exact ((K.stageMetric j r).pos z V hV).le
  exact hd.trans (mul_le_mul_of_nonneg_right h hnn)

theorem weak_of_strong (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η : ℝ} (hη : 0 ≤ η) (s : ℝ)
    (h : WeakAt K j0 J B (η / 2) s) : WeakAt K j0 J B η s :=
  ⟨h.1, fun hle x hx z hz V =>
    defectAt_mono K _ z V s (by linarith) (h.2 hle x hx z hz V)⟩

theorem survAt_of_actS_eq (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {r s : ℝ} (hact : actS K r = actS K s)
    (h : SurvAt K j0 J B r) : SurvAt K j0 J B s := by
  unfold SurvAt at *
  generalize actS K s = j' at hact ⊢
  subst hact
  exact h

theorem defectAllAt_transport (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η r : ℝ} {j : Fin (K.eventCount + 1)}
    (hact : actS K r = j) (hr : DefectAllAt K j0 J B η r) :
    ∀ (h : j0 ≤ j), ∀ x ∈ B, ∀ z : (K.stage j).Carrier, TrackedAt K h J x z →
      ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z, DefectAt K j z V η r := by
  subst hact
  exact hr

theorem weak_closed_regular (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) (η : ℝ) {t s : ℝ} (ht0 : 0 ≤ t) (hts : t < s)
    (hs : s ≤ K.horizon) {ε : ℝ} (hε : 0 < ε)
    (hact : ∀ r ∈ Icc (s - ε) s, actS K r = actS K s)
    (hW : ∀ r ∈ Ico t s, WeakAt K j0 J B η r) : WeakAt K j0 J B η s := by
  set a := max t (s - ε) with ha
  have hta : t ≤ a := le_max_left _ _
  have hsa : s - ε ≤ a := le_max_right _ _
  have has : a < s := max_lt hts (by linarith)
  have hmem : ∀ r ∈ Icc a s, r ∈ Icc (s - ε) s := fun r hr => ⟨hsa.trans hr.1, hr.2⟩
  have hr0 : ∀ r ∈ Icc a s, r ∈ Icc (0 : ℝ) K.horizon := fun r hr =>
    ⟨ht0.trans (hta.trans hr.1), hr.2.trans hs⟩
  have hWa := hW a ⟨hta, has⟩
  refine ⟨survAt_of_actS_eq K j0 J B (hact a (hmem a ⟨le_rfl, has.le⟩)) hWa.1, ?_⟩
  intro h x hx z hz V
  refine defectAt_closed K (actS K s) z V η has (fun r hr => ?_) (fun r hr => ?_)
  · have h1 := actS_mem_stageDomain K (hr0 r hr)
    rwa [hact r (hmem r hr)] at h1
  · exact defectAllAt_transport K j0 J B (hact r (hmem r ⟨hr.1, hr.2.le⟩))
      (hW r ⟨hta.trans hr.1, hr.2⟩).2 h x hx z hz V

end DifferentialGeometry.RicciFlow.LongTime

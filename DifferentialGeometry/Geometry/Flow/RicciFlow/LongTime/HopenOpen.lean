module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.RicciJointContinuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
public import DifferentialGeometry.Geometry.Collapse.Parameters
public import DifferentialGeometry.Geometry.Hyperbolic.CuspCurvatureFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakStrong
public import DifferentialGeometry.Geometry.Metric.UniformDefect

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem slab_ricci_inner_jointCont {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)}
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn S D) {J : Set ℝ} (hJ : J ⊆ D.carrier) :
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier =>
      ricciTensor (S.metric q.1.1) q.2.proj q.2.2 q.2.2) ∧
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier =>
      (S.metric q.1.1).inner q.2.proj q.2.2 q.2.2) :=
  DifferentialGeometry.RicciFlow.continuous_ricci_inner_of_smooth_metricFamily
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) S hS hJ

theorem ricci_jointly_continuous (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    {J : Set ℝ} (hJ : J ⊆ K.stageDomain j) (hlt : ∀ r ∈ J, r < K.horizon) :
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage j).Carrier =>
      ricciTensor (K.stageMetric j q.1.1) q.2.proj q.2.2 q.2.2) ∧
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage j).Carrier =>
      (K.stageMetric j q.1.1).inner q.2.proj q.2.2 q.2.2) := by
  cases j using Fin.lastCases with
  | last =>
    have hdom : K.stageDomain (Fin.last K.eventCount) =
        Icc (K.time (Fin.last K.eventCount)) K.horizon := by
      ext τ
      exact EventData.ObservedHistory.mem_stageDomain_last K τ
    by_cases h : K.time (Fin.last K.eventCount) < K.horizon
    · have hm : ∀ τ, K.stageMetric (Fin.last K.eventCount) τ = (K.finalSlab h).flow.metric τ :=
        fun τ => EventData.ObservedHistory.stageMetric_last_of_lt (H := K) (h := h) τ
      simp only [hm]
      exact slab_ricci_inner_jointCont (K.finalSlab h).equation (J := J)
        (fun r hr => by rw [hdom] at hJ; exact hJ hr)
    · have hempty : ∀ r : ℝ, r ∉ J := by
        intro r hr
        have h1 := hJ hr
        rw [hdom] at h1
        exact h (lt_of_le_of_lt h1.1 (hlt r hr))
      have hc : ∀ f : {r : ℝ // r ∈ J} × TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (K.stage (Fin.last K.eventCount)).Carrier → ℝ, Continuous f := fun f =>
        continuous_iff_continuousAt.mpr (fun q => absurd q.1.2 (hempty q.1.1))
      exact ⟨hc _, hc _⟩
  | cast i =>
    have hdom : K.stageDomain i.castSucc = Ico (K.time i.castSucc) (K.time i.succ) := by
      rw [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    simp only [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact slab_ricci_inner_jointCont (K.event i).incoming.equation (J := J)
      (fun r hr => by rw [hdom] at hJ; exact hJ hr)

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem defect_open_stage (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    {s s' : ℝ} (hss' : s < s') (hdom : Icc s s' ⊆ K.stageDomain j)
    (hlt : ∀ r ∈ Icc s s', r < K.horizon) {η : ℝ} (hη : 0 < η) (T : Set (K.stage j).Carrier)
    (h0 : ∀ z ∈ T, ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z, DefectAt K j z V (η / 2) s) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ s' - s ∧
      ∀ r ∈ Icc s (s + ε), ∀ z ∈ T, ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z, DefectAt K j z V η r := by
  obtain ⟨hR, hG⟩ := ricci_jointly_continuous K j hdom hlt
  refine DifferentialGeometry.Geometry.Metric.uniform_quadratic_bound_of_compact (K.stageMetric j s)
    (fun r x V => (K.stageMetric j r).inner x V V)
    (fun r x V => 2 * r * ricciTensor (K.stageMetric j r) x V V + (K.stageMetric j r).inner x V V)
    hss' hG ?_ (fun r x V c => metric_smul2 _ c V) ?_ (fun x V => rfl) hη T h0
  · exact ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul hR).add hG
  · intro r x V c
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring

theorem defectAll_of_stage (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η r : ℝ} {j : Fin (K.eventCount + 1)}
    (hact : actS K r = j)
    (h : ∀ (h : j0 ≤ j), ∀ x ∈ B, ∀ z : (K.stage j).Carrier, TrackedAt K h J x z →
      ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z, DefectAt K j z V η r) :
    DefectAllAt K j0 J B η r := by
  subst hact
  exact h

theorem hopen (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η t : ℝ} (hη : 0 < η) (ht0 : 0 < t)
    (h2t : 2 * t ≤ K.horizon) :
    ∀ s ∈ Ico t (2 * t), WeakAt K j0 J B (η / 2) s →
      ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc s (s + ε), WeakAt K j0 J B η r := by
  intro s hs hW
  have hs0 : s ∈ Icc (0 : ℝ) K.horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsh : s < K.horizon := by linarith [hs.2]
  obtain ⟨ε₁, hε₁, hεh, hact⟩ := exists_actS_eq_right K hs0 hsh
  obtain ⟨j, hj⟩ : ∃ j, actS K s = j := ⟨_, rfl⟩
  obtain ⟨hle, hsurv⟩ := hW.1
  have hle' : j0 ≤ j := hj ▸ hle
  have hrange : ∀ r ∈ Icc s (s + ε₁), r ∈ Icc (0 : ℝ) K.horizon := fun r hr =>
    ⟨hs0.1.trans hr.1, hr.2.trans hεh⟩
  have hdom : Icc s (s + ε₁ / 2) ⊆ K.stageDomain j := by
    intro r hr
    have hr' : r ∈ Icc s (s + ε₁) := ⟨hr.1, by linarith [hr.2]⟩
    have h1 := actS_mem_stageDomain K (hrange r hr')
    rwa [hact r hr', hj] at h1
  have hlt : ∀ r ∈ Icc s (s + ε₁ / 2), r < K.horizon := fun r hr => by
    linarith [hr.2]
  let T : Set (K.stage j).Carrier := {z | ∃ x ∈ B, TrackedAt K hle' J x z}
  have hdefs := defectAllAt_transport K j0 J B hj hW.2
  obtain ⟨ε, hε, hεle, hmain⟩ := defect_open_stage K j (s := s) (s' := s + ε₁ / 2)
    (by linarith) hdom hlt hη T (fun z ⟨x, hx, hz⟩ V => hdefs hle' x hx z hz V)
  refine ⟨ε, hε, fun r hr => ?_⟩
  have hr' : r ∈ Icc s (s + ε₁) := ⟨hr.1, by linarith [hr.2, hεle]⟩
  have hrj : actS K r = j := (hact r hr').trans hj
  refine ⟨survAt_of_actS_eq K j0 J B (hact r hr').symm hW.1, ?_⟩
  exact defectAll_of_stage K j0 J B hrj fun _ x hx z hz V => hmain r hr z ⟨x, hx, hz⟩ V

end DifferentialGeometry.RicciFlow.LongTime

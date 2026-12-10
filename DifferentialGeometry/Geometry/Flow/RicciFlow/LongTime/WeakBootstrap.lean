module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TrackedRestrict
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakEvent
public import DifferentialGeometry.Analysis.Order.FirstFailure
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimBaseSmooth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding

public section
section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem exists_lift_on_open_of_smoothEmbedding (H : FiniteVolumeHyperbolicModel.{u})
    (K : EventData.ObservedHistory.{u}) (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    [hne : Nonempty (K.backwardSurvivorDomain first last hle)]
    (J : H.Carrier → (K.stage first).Carrier) (V : TopologicalSpace.Opens H.Carrier)
    (hJ : ContMDiffOn (𝓡 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J V)
    (hA : ∀ p ∈ V, ∃ x : K.backwardSurvivorDomain first last hle,
      K.backwardSurvivorMap first last hle first le_rfl hle x = J p) :
    ∃ φ : H.Carrier → K.backwardSurvivorDomain first last hle,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧
      ∀ p ∈ V, K.backwardSurvivorMap first last hle first le_rfl hle (φ p) = J p := by
  classical
  let σ := K.backwardSurvivorMap first last hle first le_rfl hle
  let φ : H.Carrier → K.backwardSurvivorDomain first last hle := fun p =>
    Function.invFun σ (J p)
  have hσ : IsSmoothEmbedding (𝓡 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ σ :=
    K.backwardSurvivorMap_isSmoothEmbedding first last hle first le_rfl hle
  refine ⟨φ, ?_, ?_⟩
  · intro p hp
    have hJp : ContMDiffAt (𝓡 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J p :=
      hJ.contMDiffAt (V.isOpen.mem_nhds hp)
    have hev : ∀ᶠ x in 𝓝 p, J x ∈ Set.range σ := by
      filter_upwards [V.isOpen.mem_nhds hp] with x hx
      obtain ⟨y, hy⟩ := hA x hx
      exact ⟨y, hy⟩
    exact (Manifold.IsSmoothEmbedding.contMDiffAt_invFun_comp hσ hJp hev).contMDiffWithinAt
  · intro p hp
    obtain ⟨y, hy⟩ := hA p hp
    exact Function.invFun_eq (show J p ∈ Set.range σ from ⟨y, hy⟩)

theorem exists_lift_on_open (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    (J : H.Carrier → (K.stage first).Carrier) (V : TopologicalSpace.Opens H.Carrier)
    (hJ : ContMDiffOn (𝓡 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J V) (hnon : (V : Set H.Carrier).Nonempty)
    (hA : ∀ p ∈ V, ∃ x : K.backwardSurvivorDomain first last hle,
      K.backwardSurvivorMap first last hle first le_rfl hle x = J p) :
    ∃ φ : H.Carrier → K.backwardSurvivorDomain first last hle,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧
      ∀ p ∈ V, K.backwardSurvivorMap first last hle first le_rfl hle (φ p) = J p := by
  obtain ⟨p₀, hp₀⟩ := hnon
  obtain ⟨x₀, -⟩ := hA p₀ hp₀
  exact exists_lift_on_open_of_smoothEmbedding H K first last hle (hne := ⟨x₀⟩) J V hJ hA

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem weak_bootstrap (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η t : ℝ} (hη : 0 ≤ η) (ht0 : 0 < t)
    (h2t : 2 * t ≤ K.horizon) (hj0t : j0 ≤ actS K t)
    (h0 : WeakAt K j0 J B (η / 2) t)
    (hev : ∀ i : Fin K.eventCount, t < K.time i.succ → K.time i.succ ≤ 2 * t →
      j0 ≤ i.castSucc → (∀ r ∈ Ico t (K.time i.succ), WeakAt K j0 J B η r) →
      WeakAt K j0 J B η (K.time i.succ))
    (hopen : ∀ s ∈ Ico t (2 * t), WeakAt K j0 J B (η / 2) s →
      ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc s (s + ε), WeakAt K j0 J B η r)
    (himprove : ∀ s ∈ Icc t (2 * t), (∀ r ∈ Icc t s, WeakAt K j0 J B η r) →
      WeakAt K j0 J B (η / 2) s) :
    ∀ s ∈ Icc t (2 * t), WeakAt K j0 J B (η / 2) s := by
  refine DifferentialGeometry.Analysis.forall_mem_Icc_of_completeOrder_bootstrap
    (by linarith) (fun s => WeakAt K j0 J B (η / 2) s)
    (fun s => WeakAt K j0 J B η s) h0 (fun s hs => weak_of_strong K j0 J B hη s hs) ?_
    (fun s hs hst => by
      obtain ⟨ε, hε, hW⟩ := hopen s hs hst
      exact ⟨s + ε, by linarith, hW⟩)
    himprove
  intro s hs hW
  have hs0 : s ∈ Icc (0 : ℝ) K.horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases actS_eq_left_or_event K hs0 with hev' | ⟨ε, hε, hact⟩
  · obtain ⟨i, hi⟩ := exists_succ_of_time_actS K (by linarith [hs.1]) hev'
    have hsi : K.time i.succ = s := by rw [← hi]; exact hev'
    have hj0i : j0 ≤ i.castSucc := by
      by_contra hnot
      have h1 : i.succ ≤ j0 := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hnot)
      have h2 := (K.time_strictMono.monotone (h1.trans hj0t)).trans
        (actS_time_le K (⟨ht0.le, by linarith⟩ : t ∈ Icc (0 : ℝ) K.horizon))
      linarith [hs.1]
    rw [← hsi] at hW ⊢
    exact hev i (by linarith [hs.1, hsi]) (by linarith [hs.2, hsi]) hj0i hW
  · exact weak_closed_regular K j0 J B η ht0.le hs.1 hs0.2 hε hact hW

theorem exists_lift_of_surv (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (j0 : Fin (K.eventCount + 1)) (J : H.Carrier → (K.stage j0).Carrier)
    (V : TopologicalSpace.Opens H.Carrier) (hJ : ContMDiffOn (𝓡 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J V)
    (hnon : (V : Set H.Carrier).Nonempty) {s : ℝ} (hs : SurvAt K j0 J (V : Set H.Carrier) s) :
    ∃ h : j0 ≤ actS K s, ∃ φ : H.Carrier → K.backwardSurvivorDomain j0 (actS K s) h,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧ ∀ p ∈ V,
        K.backwardSurvivorMap j0 (actS K s) h j0 le_rfl h (φ p) = J p ∧
        TrackedAt K h J p (φ p).val := by
  obtain ⟨h, hx⟩ := hs
  obtain ⟨φ, hφ, hφJ⟩ := exists_lift_on_open H K j0 (actS K s) h J V hJ hnon (fun p hp => by
    obtain ⟨z, x, -, hxJ⟩ := hx p hp
    exact ⟨x, hxJ⟩)
  exact ⟨h, φ, hφ, fun p hp => ⟨hφJ p hp, φ p, rfl, hφJ p hp⟩⟩

theorem defect_clause_of_weak (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η r : ℝ} (hW : WeakAt K j0 J B η r)
    (last : Fin (K.eventCount + 1)) (hle : j0 ≤ last) (hr1 : j0 ≤ actS K r)
    (hr2 : actS K r ≤ last) (φ : X → K.backwardSurvivorDomain j0 last hle) (p : X) (hp : p ∈ B)
    (hφ : K.backwardSurvivorMap j0 last hle j0 le_rfl hle (φ p) = J p)
    (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap j0 last hle (actS K r) hr1 hr2 (φ p))) :
    |2 * r * ricciTensor (K.stageMetric (actS K r) r)
        (K.backwardSurvivorMap j0 last hle (actS K r) hr1 hr2 (φ p)) V V +
      (K.stageMetric (actS K r) r).inner
        (K.backwardSurvivorMap j0 last hle (actS K r) hr1 hr2 (φ p)) V V| ≤
      η * (K.stageMetric (actS K r) r).inner
        (K.backwardSurvivorMap j0 last hle (actS K r) hr1 hr2 (φ p)) V V :=
  hW.2 hr1 p hp _ (tracked_restrict K hle hr1 hr2 J p (φ p) hφ) V

theorem actS_eq_activeStage (K : EventData.ObservedHistory.{u}) (r : Icc (0 : ℝ) K.horizon) :
    actS K r = K.activeStage r := by
  unfold actS
  congr 1
  exact Subtype.ext (clampT_val K r.2)

theorem window_stages (K : EventData.ObservedHistory.{u}) {t : ℝ} (ht0 : 0 < t) (h2t : 2 * t < K.horizon) :
    ∃ a b : ℝ, a ≤ t ∧ 2 * t < b ∧ b ≤ K.horizon ∧ ∀ r ∈ Icc (0 : ℝ) K.horizon, r ∈ Ico a b →
      actS K t ≤ actS K r ∧ actS K r ≤ actS K (2 * t) := by
  have ht : t ∈ Icc (0 : ℝ) K.horizon := ⟨ht0.le, by linarith⟩
  have h2 : 2 * t ∈ Icc (0 : ℝ) K.horizon := ⟨by linarith, h2t.le⟩
  obtain ⟨ε, hε, hεh, hact⟩ := exists_actS_eq_right K h2 h2t
  refine ⟨K.time (actS K t), 2 * t + ε, actS_time_le K ht, by linarith, hεh, fun r hr hrab => ?_⟩
  refine ⟨le_actS K hr hrab.1, ?_⟩
  rcases le_or_gt r (2 * t) with h | h
  · exact actS_mono K hr h2 h
  · exact (hact r ⟨h.le, hrab.2.le⟩).le

theorem survAt_start (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {t : ℝ} (h : actS K t = j0) :
    SurvAt K j0 J B t :=
  survAt_of_stage K j0 J B h le_rfl (fun x _ =>
    ⟨J x, ⟨J x, K.mem_backwardSurvivorDomain_self j0 (J x)⟩, rfl,
      K.backwardSurvivorMap_last j0 j0 le_rfl ⟨J x, K.mem_backwardSurvivorDomain_self j0 (J x)⟩⟩)

end DifferentialGeometry.RicciFlow.LongTime

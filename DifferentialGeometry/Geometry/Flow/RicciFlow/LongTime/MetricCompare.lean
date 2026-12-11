module

public import DifferentialGeometry.Geometry.Hyperbolic.CoverCkErr
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Analysis.Calculus.Inequalities.Elementary
public import DifferentialGeometry.Analysis.ODE.Gronwall.Backward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurvivorFlowIdent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TrackedRestrict
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakStrong

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem stage_inner_hasDerivAt (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    (z : (K.stage j).Carrier) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) {ρ : ℝ}
    (hρ : ρ ∈ interior (K.stageDomain j)) :
    HasDerivAt (fun r => (K.stageMetric j r).inner z V V)
      (-2 * ricciTensor (K.stageMetric j ρ) z V V) ρ := by
  revert z V
  cases j using Fin.lastCases with
  | last =>
    intro z V
    have hdom : K.stageDomain (Fin.last K.eventCount) =
        Icc (K.time (Fin.last K.eventCount)) K.horizon := by
      ext τ
      exact EventData.ObservedHistory.mem_stageDomain_last K τ
    rw [hdom, interior_Icc] at hρ
    have hlt : K.time (Fin.last K.eventCount) < K.horizon := hρ.1.trans hρ.2
    have hm : ∀ τ, K.stageMetric (Fin.last K.eventCount) τ = (K.finalSlab hlt).flow.metric τ :=
      fun τ => EventData.ObservedHistory.stageMetric_last_of_lt (H := K) (h := hlt) τ
    simp only [hm]
    have h := DifferentialGeometry.RicciFlow.metricDerivAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (K.finalSlab hlt).flow (K.finalSlab hlt).equation ⟨ρ, hρ⟩ z V V
    refine h.congr_deriv ?_
    have e : (K.finalSlab hlt).flow.ricciAt ρ z (vec2 V V) =
        ricciTensor ((K.finalSlab hlt).flow.metric ρ) z V V :=
      metricRicciAt_apply_eq_ricciTensor _ z V V
    rw [e]
  | cast i =>
    intro z V
    have hdom : K.stageDomain i.castSucc = Ico (K.time i.castSucc) (K.time i.succ) := by
      rw [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    rw [hdom, interior_Ico] at hρ
    simp only [EventData.ObservedHistory.stageMetric_castSucc_apply]
    have h := DifferentialGeometry.RicciFlow.metricDerivAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (K.event i).incoming.flow (K.event i).incoming.equation ⟨ρ, hρ⟩ z V V
    refine h.congr_deriv ?_
    have e : (K.event i).incoming.flow.ricciAt ρ z (vec2 V V) =
        ricciTensor ((K.event i).incoming.flow.metric ρ) z V V :=
      metricRicciAt_apply_eq_ricciTensor _ z V V
    rw [e]

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

def pushInner (K : EventData.ObservedHistory.{u}) (first last : Fin (K.eventCount + 1))
    (hle : first ≤ last) (j : Fin (K.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last) (r : ℝ)
    (y : K.backwardSurvivorDomain first last hle) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) : ℝ :=
  (K.stageMetric j r).inner (K.backwardSurvivorMap first last hle j hj hl y)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap first last hle j hj hl) y V)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap first last hle j hj hl) y V)

theorem pushInner_self (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1)) (hle : j ≤ j)
    (r : ℝ) (y : K.backwardSurvivorDomain j j hle) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
    pushInner K j j hle j hle hle r y V = (K.stageMetric j r).inner y.val V V := by
  unfold pushInner
  have he : K.backwardSurvivorMap j j hle j hle hle = Subtype.val := by
    funext x
    exact K.backwardSurvivorMap_last j j hle x
  rw [he, mfderiv_subtype_val_apply]

theorem Icc_subset_stageDomain (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1)) {s : ℝ}
    (hs : s ∈ K.stageDomain j) : Icc (K.time j) s ⊆ K.stageDomain j := by
  intro ρ hρ
  cases j using Fin.lastCases with
  | last =>
    exact (EventData.ObservedHistory.mem_stageDomain_last K ρ).2
      ⟨hρ.1, hρ.2.trans ((EventData.ObservedHistory.mem_stageDomain_last K s).1 hs).2⟩
  | cast i =>
    rw [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hs ⊢
    exact ⟨hρ.1, lt_of_le_of_lt hρ.2 hs.2⟩

theorem metric_chain (K : EventData.ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η t s : ℝ} (ht0 : 0 < t) (hts : t ≤ s)
    (hs : s ≤ K.horizon) (hj0 : actS K t = j0)
    (hW : ∀ r ∈ Icc t s, DefectAllAt K j0 J B η r)
    {last : Fin (K.eventCount + 1)} (hlast : actS K s = last) (hle : j0 ≤ last)
    (p : X) (hp : p ∈ B) (y : K.backwardSurvivorDomain j0 last hle)
    (hy : K.backwardSurvivorMap j0 last hle j0 le_rfl hle y = J p) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
    pushInner K j0 last hle j0 le_rfl hle t y V / t ≤
        (s / t) ^ η * ((K.stageMetric last s).inner y.val V V / s) ∧
      (K.stageMetric last s).inner y.val V V / s ≤
        (s / t) ^ η * (pushInner K j0 last hle j0 le_rfl hle t y V / t) := by
  have hrange : ∀ r ∈ Icc t s, r ∈ Icc (0 : ℝ) K.horizon := fun r hr =>
    ⟨ht0.le.trans hr.1, hr.2.trans hs⟩
  have hs' : s ∈ Icc (0 : ℝ) K.horizon := hrange s ⟨hts, le_rfl⟩
  have ht' : t ∈ Icc (0 : ℝ) K.horizon := hrange t ⟨le_rfl, hts⟩
  have hTs : K.time last ≤ s := hlast ▸ actS_time_le K hs'
  have hj0t : K.time j0 ≤ t := hj0 ▸ actS_time_le K ht'
  have hsdom : s ∈ K.stageDomain last := hlast ▸ actS_mem_stageDomain K hs'
  have piece2 : ∀ a : ℝ, 0 < a → K.time last ≤ a → a ≤ s → t ≤ a →
      (K.stageMetric last a).inner y.val V V / a ≤
          (s / a) ^ η * ((K.stageMetric last s).inner y.val V V / s) ∧
        (K.stageMetric last s).inner y.val V V / s ≤
          (s / a) ^ η * ((K.stageMetric last a).inner y.val V V / a) := by
    intro a ha hTa has hta
    have hsub : Icc (K.time last) s ⊆ K.stageDomain last := Icc_subset_stageDomain K last hsdom
    refine DifferentialGeometry.Analysis.gronwall_variation_open (rv := fun ρ => ricciTensor (K.stageMetric last ρ) y.val V V)
      ha has ((stage_inner_ricci_continuousOn K last y.val V).2.mono
        (fun ρ hρ => hsub ⟨hTa.trans hρ.1, hρ.2⟩)) (fun ρ hρ => ?_) (fun ρ hρ => ?_)
    · exact stage_inner_hasDerivAt K last y.val V
        ((interior_maximal (t := Ioo (K.time last) s) (s := K.stageDomain last)
          (fun τ hτ => hsub ⟨hτ.1.le, hτ.2.le⟩) isOpen_Ioo) ⟨lt_of_le_of_lt hTa hρ.1, hρ.2⟩)
    · have hr : ρ ∈ Icc t s := ⟨hta.trans hρ.1.le, hρ.2.le⟩
      have hact : actS K ρ = last :=
        le_antisymm (hlast ▸ actS_mono K (hrange ρ hr) hs' hr.2)
          (le_actS K (hrange ρ hr) (hTa.trans hρ.1.le))
      exact defectAllAt_transport K j0 J B hact (hW ρ hr) hle p hp y.val ⟨y, rfl, hy⟩ V
  by_cases hjl : j0 = last
  · subst hjl
    have hTt : K.time j0 ≤ t := hj0t
    have h2 := piece2 t ht0 hTt hts le_rfl
    rw [pushInner_self]
    simpa using h2
  · have hlt : j0 < last := lt_of_le_of_ne hle hjl
    have hTt : t ≤ K.time last := by
      by_contra hcon
      have h1 := le_actS K ht' (j := last) (not_le.mp hcon).le
      rw [hj0] at h1
      exact absurd hlt (not_lt.mpr h1)
    obtain ⟨G, hslab, hinit, -, hsol⟩ := K.exists_backwardSurvivor_isSolutionOn j0 last hlt
    have hdom0 : t ∈ K.stageDomain j0 := by
      have := actS_mem_stageDomain K ht'
      rwa [hj0] at this
    have hx1 : (G t).inner y V V = pushInner K j0 last hle j0 le_rfl hle t y V :=
      (survivorFlow_inner K j0 last hlt.le G hslab hinit j0 le_rfl hlt.le hdom0 hTt y V).1
    have hx2 : (G (K.time last)).inner y V V = (K.stageMetric last (K.time last)).inner y.val V V := by
      rw [hinit last hlt.le le_rfl, K.backwardSurvivorInitialMetric_last j0 last hlt.le,
        SmoothRiemannianMetric.restrictOpen_inner, K.stageMetric_initial]
    have p1 : (G t).inner y V V / t ≤ (K.time last / t) ^ η * ((G (K.time last)).inner y V V / K.time last) ∧
        (G (K.time last)).inner y V V / K.time last ≤ (K.time last / t) ^ η * ((G t).inner y V V / t) := by
      refine DifferentialGeometry.Analysis.gronwall_variation_open (gv := fun ρ => (G ρ).inner y V V)
        (rv := fun ρ => ricciTensor (G ρ) y V V) ht0 hTt
        ((hsol.smoothMetric.coeff_cont y V V).mono (fun ρ hρ => ⟨hj0t.trans hρ.1, hρ.2⟩))
        (fun ρ hρ => ?_) (fun ρ hρ => ?_)
      · have hreg : ρ ∈ Ioo (K.time j0) (K.time last) := ⟨hj0t.trans_lt hρ.1, hρ.2⟩
        refine (DifferentialGeometry.RicciFlow.metricDerivAt _ hsol ⟨ρ, hreg⟩ y V V).congr_deriv ?_
        congr 1
        exact metricRicciAt_apply_eq_ricciTensor (G ρ) y V V
      · have hr : ρ ∈ Icc t s := ⟨hρ.1.le, hρ.2.le.trans hTs⟩
        have hρ0 := hrange ρ hr
        have hjl' : j0 ≤ actS K ρ := hj0 ▸ actS_mono K ht' hρ0 hr.1
        have hjl'' : actS K ρ ≤ last := hlast ▸ actS_mono K hρ0 hs' hr.2
        have hL := survivorFlow_inner K j0 last hlt.le G hslab hinit (actS K ρ) hjl' hjl''
          (actS_mem_stageDomain K hρ0) hρ.2.le y V
        have hD := hW ρ hr hjl' p hp _ (tracked_restrict K hle hjl' hjl'' J p y hy)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap j0 last hle (actS K ρ) hjl' hjl'') y V)
        unfold DefectAt at hD
        rw [hL.1, hL.2]
        exact hD
    rw [hx1, hx2] at p1
    have hTpos : 0 < K.time last := ht0.trans_le hTt
    exact DifferentialGeometry.Analysis.chain_combine ht0 hTt hTs p1 (piece2 (K.time last) hTpos le_rfl hTs hTt)

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
   DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem pushInner_eq_pullback (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (j0 last : Fin (K.eventCount + 1)) (hle : j0 ≤ last) (J : H.Carrier → (K.stage j0).Carrier)
    {B : Set H.Carrier} (hB : IsOpen B) (φ : H.Carrier → K.backwardSurvivorDomain j0 last hle)
    (hφ : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ φ B)
    (hφJ : ∀ p ∈ B, K.backwardSurvivorMap j0 last hle j0 le_rfl hle (φ p) = J p) (t : ℝ)
    {p : H.Carrier} (hp : p ∈ B) (w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) :
    pushInner K j0 last hle j0 le_rfl hle t (φ p) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) =
      (K.stageMetric j0 t).inner (J p) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p w)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p w) := by
  set ψ := K.backwardSurvivorMap j0 last hle j0 le_rfl hle with hψdef
  have hψ : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ψ (φ p) :=
    ((K.backwardSurvivorMap_isLocalDiffeomorph j0 last hle j0 le_rfl hle).contMDiff.contMDiffAt
      ).mdifferentiableAt (by decide)
  have hφd : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p :=
    ((hφ.contMDiffAt (hB.mem_nhds hp)).mdifferentiableAt (by decide))
  have hcomp : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (ψ ∘ φ) p =
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ψ (φ p)).comp (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p) :=
    mfderiv_comp p hψ hφd
  have hev : (ψ ∘ φ) =ᶠ[nhds p] J :=
    Filter.eventually_of_mem (hB.mem_nhds hp) (fun q hq => hφJ q hq)
  have h1 : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (ψ ∘ φ) p = mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p :=
    hev.mfderiv_eq
  have h2 : ψ (φ p) = J p := hφJ p hp
  have key : ∀ (y₁ y₂ : (K.stage j0).Carrier), y₁ = y₂ → ∀ u : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y₁,
      (K.stageMetric j0 t).inner y₁ u u = (K.stageMetric j0 t).inner y₂ u u := by
    rintro _ _ rfl _
    rfl
  unfold pushInner
  have h3 : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ψ (φ p) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p w := by
    rw [← h1, hcomp]
    rfl
  rw [h3]
  exact key _ _ h2 _

theorem metric_compare (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (j0 : Fin (K.eventCount + 1)) (J : H.Carrier → (K.stage j0).Carrier) {t s η : ℝ}
    (ht0 : 0 < t) (hts : t ≤ s) (hs2 : s ≤ 2 * t) (hs : s ≤ K.horizon) (hη1 : η ≤ 1)
    (hj0 : actS K t = j0) {last : Fin (K.eventCount + 1)} (hlast : actS K s = last)
    (hle : j0 ≤ last) {B : Set H.Carrier} (hB : IsOpen B)
    (hW : ∀ r ∈ Icc t s, DefectAllAt K j0 J B η r)
    (φ : H.Carrier → K.backwardSurvivorDomain j0 last hle)
    (hφ : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ φ B)
    (hφJ : ∀ p ∈ B, K.backwardSurvivorMap j0 last hle j0 le_rfl hle (φ p) = J p)
    (hck : ∀ p ∈ B, Geometry.Hyperbolic.ckErr H (K.stageMetric j0 t) t⁻¹ J 0 p < 1 / 2) :
    ∀ p ∈ B, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
      (1 / 4 : ℝ) * H.metric.inner p w w ≤
          s⁻¹ * (K.stageMetric last s).inner (φ p).val (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) ∧
        s⁻¹ * (K.stageMetric last s).inner (φ p).val (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) ≤ 3 * H.metric.inner p w w := by
  intro p hp w
  have hch := metric_chain K j0 J B ht0 hts hs hj0 hW hlast hle p hp (φ p) (hφJ p hp)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w)
  rw [pushInner_eq_pullback H K j0 last hle J hB φ hφ hφJ t hp w] at hch
  have hlo := pullback_inner_ge_of_ckErr H (K.stageMetric j0 t) t⁻¹ J p (hck p hp) w
  have hup := pullback_inner_le_of_ckErr H (K.stageMetric j0 t) t⁻¹ J p (hck p hp) w
  have hν : (s / t) ^ η ≤ 2 := by
    have h1 : 1 ≤ s / t := by rw [le_div_iff₀ ht0]; linarith
    have h2 : s / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
    calc (s / t) ^ η ≤ (s / t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hη1
      _ = s / t := Real.rpow_one _
      _ ≤ 2 := h2
  have hνpos : 0 < (s / t) ^ η := Real.rpow_pos_of_pos (div_pos (ht0.trans_le hts) ht0) _
  set a := t⁻¹ * (K.stageMetric j0 t).inner (J p) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p w)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p w) with ha
  set b := s⁻¹ * (K.stageMetric last s).inner (φ p).val (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) with hb
  have hch1 : a ≤ (s / t) ^ η * b := by
    simpa only [ha, hb, div_eq_inv_mul] using hch.1
  have hch2 : b ≤ (s / t) ^ η * a := by
    simpa only [ha, hb, div_eq_inv_mul] using hch.2
  have hhh : 0 ≤ H.metric.inner p w w := metric_inner_self_nonneg _ _ _
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (inv_nonneg.mpr (ht0.trans_le hts).le) (metric_inner_self_nonneg _ _ _)
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (metric_inner_self_nonneg _ _ _)
  constructor
  · have : a ≤ 2 * b := by nlinarith
    nlinarith
  · have : b ≤ 2 * a := by nlinarith
    nlinarith

end DifferentialGeometry.RicciFlow.LongTime

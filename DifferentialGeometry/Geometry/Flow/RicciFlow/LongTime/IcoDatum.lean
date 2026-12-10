module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageMetric
public import DifferentialGeometry.Geometry.Hyperbolic.CkError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakBootstrap
public import DifferentialGeometry.Geometry.Curvature.RicciJetContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Curvature.Convergence.RicciDefect
public import DifferentialGeometry.Geometry.Metric.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HopenOpen
public import DifferentialGeometry.Geometry.Hyperbolic.ScaledMetricError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricCompare
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem terminal_defect_of_flow_defect {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (gbar : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen)
    (hconv : G.TerminalMetricConverges gbar) (z : G.terminalRegularOpen)
    (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) {η a' : ℝ} (ha' : a' < s)
    (hdef : ∀ t ∈ Ico a' s,
      |2 * t * ricciTensor ((G.flow.metric t).restrictOpen G.terminalRegularOpen) z V V +
          ((G.flow.metric t).restrictOpen G.terminalRegularOpen).inner z V V| ≤
        η * ((G.flow.metric t).restrictOpen G.terminalRegularOpen).inner z V V) :
    |2 * s * ricciTensor gbar z V V + gbar.inner z V V| ≤ η * gbar.inner z V V := by
  classical
  let _ : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  let _ : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  have hK : IsCompact ({z} : Set G.terminalRegularOpen) := isCompact_singleton
  set gt : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen :=
    fun t => (G.flow.metric t).restrictOpen G.terminalRegularOpen with hgt
  have hev : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[<] s, ∀ j : ℕ, j ≤ 2 →
      metricDerivNorm j (gt t) gbar gbar z < δ := by
    intro δ hδ
    obtain ⟨d0, hd0, h0⟩ := hconv _ hK 0 δ hδ
    obtain ⟨d1, hd1, h1⟩ := hconv _ hK 1 δ hδ
    obtain ⟨d2, hd2, h2⟩ := hconv _ hK 2 δ hδ
    have hmax : max d0 (max d1 d2) < s := max_lt hd0.2 (max_lt hd1.2 hd2.2)
    filter_upwards [Ioo_mem_nhdsLT hmax] with t ht j hj
    have ht0 : t ∈ Ioo d0 s := ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
    have ht1 : t ∈ Ioo d1 s :=
      ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩
    have ht2 : t ∈ Ioo d2 s :=
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩
    interval_cases j
    · exact h0 t ht0 z rfl
    · exact h1 t ht1 z rfl
    · exact h2 t ht2 z rfl
  have hRic : Tendsto (fun t => ricciTensor (gt t) z V V) (𝓝[<] s)
      (𝓝 (ricciTensor gbar z V V)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := ricci_inner_close_of_jet gbar z V hε
    filter_upwards [hev δ hδ] with t ht
    rw [Real.dist_eq]
    exact (hu (gt t) ht).1
  have hInn : Tendsto (fun t => (gt t).inner z V V) (𝓝[<] s) (𝓝 (gbar.inner z V V)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := ricci_inner_close_of_jet gbar z V hε
    filter_upwards [hev δ hδ] with t ht
    rw [Real.dist_eq]
    exact (hu (gt t) ht).2
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] s) (𝓝 s) :=
    (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝[<] s) (𝓝[<] s)).mono_right
      nhdsWithin_le_nhds
  exact ricci_defect_le_of_tendsto (l := 𝓝[<] s) (g := gt) (g₀ := gbar)
    (t := fun t : ℝ => t) (t₀ := s) (η := η) V hRic hInn ht (by
      filter_upwards [Ico_mem_nhdsLT ha'] with t htmem
      exact hdef t htmem)

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
   DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem ricci_survivor_chart (K : EventData.ObservedHistory.{u}) (i : Fin K.eventCount)
    (E : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (K.event i).incoming.terminalRegularOpen (K.stage i.succ).Carrier ∞)
    (hiso : ∀ z ∈ E.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (K.event i).outputMetric.inner (E z)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z w) =
        (K.event i).terminal.metric.inner z v w)
    (z : (K.event i).incoming.terminalRegularOpen) (hz : z ∈ E.source)
    (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :
    ricciTensor (K.event i).outputMetric (E z)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v) =
      ricciTensor (K.event i).terminal.metric z v v := by
  classical
  let U : TopologicalSpace.Opens (K.event i).incoming.terminalRegularOpen := ⟨E.source, E.open_source⟩
  let x : U := ⟨z, hz⟩
  let Phi : U → (K.stage i.succ).Carrier := fun y => E y.1
  have hPhi : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi := fun y =>
    (isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) U y).comp DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
      (PartialDiffeomorph.isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ E y.2)
  have hmf : ∀ y : U, mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Phi y =
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E y.1).comp
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val : U → _) y) := by
    intro y
    have h1 : ContMDiffAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ E y.1 :=
      E.contMDiffOn.contMDiffAt (E.open_source.mem_nhds y.2)
    have h2 : ContMDiffAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Subtype.val : U → _) y :=
      contMDiff_subtype_val.contMDiffAt
    exact mfderiv_comp y (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
  have hval : ∀ (y : U) (a : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y),
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val : U → _) y a = a := fun y a =>
    mfderiv_subtype_val_apply (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) U y a
  have hpull : localPullMetric (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (K.event i).outputMetric Phi hPhi =
      (K.event i).terminal.metric.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    rw [localPullMetric_inner, hmf, SmoothRiemannianMetric.restrictOpen_inner]
    simp only [ContinuousLinearMap.comp_apply, hval]
    exact hiso y.1 y.2 a b
  have h := ricciTensor_localPull (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (K.event i).outputMetric Phi hPhi x v v
  have h2 := ricciTensor_restrictOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (K.event i).terminal.metric U x v v
  rw [hpull] at h
  have h3 : ricciTensor (K.event i).terminal.metric z v v =
      ricciTensor (K.event i).outputMetric (Phi x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Phi x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Phi x v) := by
    refine Eq.trans ?_ (h2.symm.trans h)
    rw [hval x v]
  have e : ((mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E x.1).comp
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val : U → _) x)) v =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z v := by
    exact congrArg (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E z) (hval x v)
  rw [hmf, e] at h3
  exact h3.symm

theorem weak_closed_event (K : EventData.ObservedHistory.{u}) {i : Fin K.eventCount}
    {pr : CutoffParameters} (R : GeometricCutoffRecord K i pr) {Λ η t : ℝ} (hΛ : 1 ≤ Λ)
    (hKΛ : 2 * (9 * 189) < Λ ^ 2) (hδ : ∀ j, R.delta j ≤ 1 / 8646) (hη : η ≤ 1) (ht0 : 0 < t)
    (hts : t < K.time i.succ)
    (hnom : ∀ h, Λ * R.nominalRadius h ≤ Real.sqrt (max t (K.time i.castSucc)))
    {j0 : Fin (K.eventCount + 1)} (hj0 : j0 ≤ i.castSucc) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) (hJo : IsOpen (J '' B))
    (hJp : IsPreconnected (J '' B)) (hBne : B.Nonempty)
    (hW : ∀ r ∈ Ico t (K.time i.succ), WeakAt K j0 J B η r) :
    WeakAt K j0 J B η (K.time i.succ) := by
  obtain ⟨E, hE, hiso, hsurv⟩ :=
    weak_surv_event K R hΛ hKΛ hδ hη ht0 hts hnom hj0 J B hJo hJp hBne hW
  refine ⟨hsurv, ?_⟩
  set a' := max t (K.time i.castSucc) with ha'
  have hlt : K.time i.castSucc < K.time i.succ := K.time_strictMono i.castSucc_lt_succ
  have ha'lt : a' < K.time i.succ := max_lt hts hlt
  have hta : t ≤ a' := le_max_left _ _
  have hact : ∀ r ∈ Ico a' (K.time i.succ), actS K r = i.castSucc := fun r hr =>
    actS_eq_castSucc K i ⟨(le_max_right _ _).trans hr.1, hr.2⟩
  have hsurvPre : ∀ x ∈ B, ∃ z : (K.stage i.castSucc).Carrier, TrackedAt K hj0 J x z :=
    survAt_stage K j0 J B (hact a' ⟨le_rfl, ha'lt⟩) hj0 (hW a' ⟨hta, ha'lt⟩).1
  refine DifferentialGeometry.RicciFlow.LongTime.defectAll_of_stage K j0 J B (actS_time_stage K i.succ) (fun hj x hx z' hz' V => ?_)
  obtain ⟨z, hz⟩ := hsurvPre x hx
  obtain ⟨h, hmem, hz2⟩ := hE x hx z hz
  have hzz : z' = E ⟨z, h⟩ := tracked_unique K hj J x hz' hz2
  subst hzz
  have hmet : K.stageMetric i.succ (K.time i.succ) = (K.event i).outputMetric :=
    (K.stageMetric_initial i.succ).trans (K.event_output i).symm
  obtain ⟨w, hw⟩ := ((PartialDiffeomorph.isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ E hmem
    ).mfderivToContinuousLinearEquiv (by simp)).surjective V
  have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E ⟨z, h⟩ w = V := hw
  have hdefR : ∀ t' ∈ Ico a' (K.time i.succ),
      |2 * t' * ricciTensor (((K.event i).incoming.flow.metric t').restrictOpen
          (K.event i).incoming.terminalRegularOpen) ⟨z, h⟩ w w +
          (((K.event i).incoming.flow.metric t').restrictOpen
            (K.event i).incoming.terminalRegularOpen).inner ⟨z, h⟩ w w| ≤
        η * (((K.event i).incoming.flow.metric t').restrictOpen
          (K.event i).incoming.terminalRegularOpen).inner ⟨z, h⟩ w w := by
    intro t' ht'
    have hd' := defectAllAt_transport K j0 J B (hact t' ht')
      (hW t' ⟨hta.trans ht'.1, ht'.2⟩).2 hj0 x hx z hz w
    have hd'' : |2 * t' * ricciTensor ((K.event i).incoming.flow.metric t') z w w +
        ((K.event i).incoming.flow.metric t').inner z w w| ≤
        η * ((K.event i).incoming.flow.metric t').inner z w w := by
      simpa only [DefectAt, EventData.ObservedHistory.stageMetric_castSucc_apply] using hd'
    obtain ⟨e1, e2⟩ := DifferentialGeometry.Geometry.Metric.ricci_restrict ((K.event i).incoming.flow.metric t')
      (K.event i).incoming.terminalRegularOpen ⟨z, h⟩ w
    rw [e1, e2]
    exact hd''
  have hdefT := terminal_defect_of_flow_defect (K.event i).incoming (K.event i).terminal.metric
    (K.event i).terminal.converges ⟨z, h⟩ w ha'lt hdefR
  have hRic := ricci_survivor_chart K i E hiso ⟨z, h⟩ hmem w
  have hInn := hiso ⟨z, h⟩ hmem w w
  unfold DefectAt
  rw [hmet, ← hd]
  rw [hRic, hInn]
  exact hdefT

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
   DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem mfderiv_val_lift (K : EventData.ObservedHistory.{u}) (j0 last : Fin (K.eventCount + 1))
    (hle : j0 ≤ last) {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (φ : X → K.backwardSurvivorDomain j0 last hle) {B : Set X} (hB : IsOpen B)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ B) {p : X} (hp : p ∈ B) (w : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) (𝓡 3) (fun q => (φ q).val) p w = mfderiv (𝓡 3) (𝓡 3) φ p w := by
  have hφd : MDifferentiableAt (𝓡 3) (𝓡 3) φ p :=
    (hφ.contMDiffAt (hB.mem_nhds hp)).mdifferentiableAt (by decide)
  have hval := (hasMFDerivAt_subtype_val (I := 𝓡 3) (K.backwardSurvivorDomain j0 last hle)
    (φ p)).mdifferentiableAt
  have hc : mfderiv (𝓡 3) (𝓡 3) (fun q => (φ q).val) p =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : K.backwardSurvivorDomain j0 last hle → _)
        (φ p)).comp (mfderiv (𝓡 3) (𝓡 3) φ p) := mfderiv_comp p hval hφd
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  rfl

theorem metric_compare_sharp (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (j0 : Fin (K.eventCount + 1)) (J : H.Carrier → (K.stage j0).Carrier) {t s η δ ε : ℝ}
    (ht0 : 0 < t) (hts : t ≤ s) (hs2 : s ≤ 2 * t) (hs : s ≤ K.horizon) (hη0 : 0 ≤ η)
    (_ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 10 * η ≤ ε) (hδ : 10 * δ ≤ ε)
    (hj0 : actS K t = j0) {last : Fin (K.eventCount + 1)} (hlast : actS K s = last)
    (hle : j0 ≤ last) {B : Set H.Carrier} (hB : IsOpen B)
    (hW : ∀ r ∈ Icc t s, DefectAllAt K j0 J B η r)
    (φ : H.Carrier → K.backwardSurvivorDomain j0 last hle)
    (hφ : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ φ B)
    (hφJ : ∀ p ∈ B, K.backwardSurvivorMap j0 last hle j0 le_rfl hle (φ p) = J p)
    (hck : ∀ p ∈ B, Geometry.Hyperbolic.ckErr H (K.stageMetric j0 t) t⁻¹ J 0 p < δ) :
    ∀ p ∈ B, Geometry.Hyperbolic.ckErr H (K.stageMetric last s) s⁻¹ (fun q => (φ q).val) 0 p < ε := by
  intro p hp
  have hs0 : 0 < s := ht0.trans_le hts
  have hη1 : η ≤ 1 / 10 := by linarith only [hη, hε1]
  have hδ1 : δ ≤ 1 / 10 := by linarith only [hδ, hε1]
  have hupper : (1 + η) * (1 + δ) ≤ 1 + 3 * ε / 10 := by
    have hηδ : η * δ ≤ η / 10 := by nlinarith only [hδ1, hη0]
    nlinarith only [hη, hδ, hηδ, hε.le]
  have hlower : δ + η * (1 + 3 * ε / 10) ≤ 3 * ε / 10 := by
    have hηε : η * ε ≤ η := mul_le_of_le_one_right hη0 hε1
    nlinarith only [hη, hδ, hηε, hε.le]
  have hν : (s / t) ^ η ≤ 1 + η := by
    have h2 : s / t ≤ 2 := by rw [div_le_iff₀ ht0]; exact hs2
    have h0 : 0 ≤ s / t := (div_pos hs0 ht0).le
    calc (s / t) ^ η ≤ (2 : ℝ) ^ η := Real.rpow_le_rpow h0 h2 hη0
      _ = (1 + 1) ^ η := by norm_num
      _ ≤ 1 + η * 1 := rpow_one_add_le_one_add_mul_self (by norm_num) hη0
        (by linarith only [hη1])
      _ = 1 + η := by rw [mul_one]
  have hνpos : 0 < (s / t) ^ η := Real.rpow_pos_of_pos (div_pos hs0 ht0) _
  have hch := fun w => metric_chain K j0 J B ht0 hts hs hj0 hW hlast hle p hp (φ p)
    (hφJ p hp) w
  refine lt_of_le_of_lt (ckErr_zero_le_of_quad H (K.stageMetric last s) s⁻¹ (fun q => (φ q).val) p
    (e := 3 * ε / 10) (by linarith only [hε]) (fun w => ?_)) (by linarith only [hε])
  rw [mfderiv_val_lift K j0 last hle φ hB hφ hp w]
  have hch' := hch (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w)
  rw [pushInner_eq_pullback H K j0 last hle J hB φ hφ hφJ t hp w] at hch'
  have hlo := pullback_inner_ge_of_ckErr H (K.stageMetric j0 t) t⁻¹ J p (hck p hp) w
  have hup := pullback_inner_le_of_ckErr H (K.stageMetric j0 t) t⁻¹ J p (hck p hp) w
  set a := t⁻¹ * (K.stageMetric j0 t).inner (J p) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p w)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J p w) with ha
  set b := s⁻¹ * (K.stageMetric last s).inner (φ p).val (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) with hb
  have hch1 : a ≤ (s / t) ^ η * b := by simpa only [ha, hb, div_eq_inv_mul] using hch'.1
  have hch2 : b ≤ (s / t) ^ η * a := by simpa only [ha, hb, div_eq_inv_mul] using hch'.2
  have hhh : 0 ≤ H.metric.inner p w w := metric_inner_self_nonneg _ _ _
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (metric_inner_self_nonneg _ _ _)
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (inv_nonneg.mpr hs0.le) (metric_inner_self_nonneg _ _ _)
  have hbup : b ≤ (1 + 3 * ε / 10) * H.metric.inner p w w := by
    have h1 : b ≤ (1 + η) * a := hch2.trans (mul_le_mul_of_nonneg_right hν ha0)
    have h2 : (1 + η) * a ≤ (1 + η) * ((1 + δ) * H.metric.inner p w w) :=
      mul_le_mul_of_nonneg_left hup (by linarith only [hη0])
    calc b ≤ (1 + η) * ((1 + δ) * H.metric.inner p w w) := h1.trans h2
      _ = ((1 + η) * (1 + δ)) * H.metric.inner p w w := (mul_assoc _ _ _).symm
      _ ≤ (1 + 3 * ε / 10) * H.metric.inner p w w := mul_le_mul_of_nonneg_right hupper hhh
  have hblo : H.metric.inner p w w - b ≤ (3 * ε / 10) * H.metric.inner p w w := by
    have h1 : (1 - δ) * H.metric.inner p w w ≤ (1 + η) * b :=
      hlo.trans (hch1.trans (mul_le_mul_of_nonneg_right hν hb0))
    have h2 : η * b ≤ η * ((1 + 3 * ε / 10) * H.metric.inner p w w) :=
      mul_le_mul_of_nonneg_left hbup hη0
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hlower hhh]
  change |b - H.metric.inner p w w| ≤ (3 * ε / 10) * H.metric.inner p w w
  rw [abs_le]
  constructor <;> linarith only [hbup, hblo]

theorem hevS {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ (n : ℕ) (j0 : Fin ((F.tower.history n).eventCount + 1)) {X : Type v}
      (J : X → ((F.tower.history n).toHistory.stage j0).Carrier) (B : Set X)
      (_hJo : IsOpen (J '' B)) (_hJp : IsPreconnected (J '' B)) (_hBne : B.Nonempty) {η t : ℝ}
      (_hη : η ≤ 2) (_ht : T₁ ≤ t) (i : Fin (F.tower.history n).eventCount),
      j0 ≤ i.castSucc → ∀ t'' : ℝ, t < t'' → t'' < (F.tower.history n).toHistory.time i.succ →
      (F.tower.history n).toHistory.time i.succ ≤ 2 * t →
      (∀ r ∈ Ico t'' ((F.tower.history n).toHistory.time i.succ),
        WeakAt (F.tower.history n).toHistory j0 J B (η / 2) r) →
      WeakAt (F.tower.history n).toHistory j0 J B (η / 2)
        ((F.tower.history n).toHistory.time i.succ) := by
  obtain ⟨Ta, hTa, hacc⟩ := eventually_recent_cutoff_accuracy Hp hdec
  have hrbar : 0 < Hp.parameters.neckRadius 0 := Hp.parameters.neckRadius_pos 0 le_rfl
  obtain ⟨Tb, hTb, hrecent⟩ :=
    Hp.recent_cutoff_smallness (1 / (100 * Hp.parameters.neckRadius 0)) (by positivity)
  refine ⟨max (max Ta Tb) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro n j0 X J B hJo hJp hBne η t hη ht i hj0 t'' htt'' ht''τ hτ2t hW
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have htTa : Ta ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have htTb : Tb ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have hτ0 : 0 < (F.tower.history n).toHistory.time i.succ := by linarith
  have hτI : (F.tower.history n).toHistory.time i.succ ∈
      Icc ((F.tower.history n).toHistory.time i.succ / 2) ((F.tower.history n).toHistory.time i.succ) :=
    ⟨by linarith, le_rfl⟩
  refine weak_closed_event (F.tower.history n).toHistory (Hp.records n i) (Λ := 100) (η := η / 2)
    (by norm_num) (by norm_num) (hacc _ (by linarith) n i hτI) (by linarith) (by linarith) ht''τ
    ?_ hj0 J B hJo hJp hBne hW
  intro h
  have h1 := hrecent _ (by linarith) n i hτI h
  have h2 : Hp.parameters.neckRadius ((F.tower.history n).toHistory.time i.succ) ≤
      Hp.parameters.neckRadius 0 :=
    Hp.radius_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ0.le) hτ0.le
  have h3 : (Hp.records n i).nominalRadius h ≤ 1 / 100 := by
    calc (Hp.records n i).nominalRadius h
        ≤ 1 / (100 * Hp.parameters.neckRadius 0) *
          Hp.parameters.neckRadius ((F.tower.history n).toHistory.time i.succ) := h1
      _ ≤ 1 / (100 * Hp.parameters.neckRadius 0) * Hp.parameters.neckRadius 0 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / 100 := by field_simp
  have h4 : (1 : ℝ) ≤ Real.sqrt (max t'' ((F.tower.history n).toHistory.time i.castSucc)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by
      exact le_trans (by linarith) (le_max_left _ _))
  linarith

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Hyperbolic
   DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ckErr_and_defect_at_stage (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (j0 : Fin (K.eventCount + 1)) (J : H.Carrier → (K.stage j0).Carrier)
    {R t η η₀ ε₁ δ' ε : ℝ} (ht0 : 0 < t) (hj0 : actS K t = j0) (hη0 : 0 ≤ η)
    (hηη₀ : η / 2 ≤ η₀) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₁ε : ε₁ ≤ ε) (hη : 10 * (η / 2) ≤ ε₁)
    (hδ0 : 0 ≤ δ') (hδ : 10 * δ' ≤ ε₁)
    (hBne : (riemannianBallOf H.metric H.basepoint (2 * R)).Nonempty)
    (hJ : ContMDiffOn (𝓡 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J (riemannianBallOf H.metric H.basepoint (2 * R)))
    (hck : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (K.stageMetric j0 t) t⁻¹ J 0 p < δ')
    (hboot : ∀ s ∈ Icc t (2 * t),
      WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) (η / 2) s)
    {last : Fin (K.eventCount + 1)} (ordered : j0 ≤ last)
    (φ : H.Carrier → K.backwardSurvivorDomain j0 last ordered)
    (hφJ : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      K.backwardSurvivorMap j0 last ordered j0 le_rfl ordered (φ p) = J p)
    {r : ℝ} (hrI : r ∈ Icc t (2 * t)) (hrh : r ≤ K.horizon) {j : Fin (K.eventCount + 1)}
    (hj : actS K r = j) (hj1 : j0 ≤ j) (hj2 : j ≤ last) :
    (∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (K.stageMetric j r) r⁻¹
        (fun q => K.backwardSurvivorMap j0 last ordered j hj1 hj2 (φ q)) 0 p < ε) ∧
    (∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap j0 last ordered j hj1 hj2 (φ p)),
        |2 * r * ricciTensor (K.stageMetric j r)
            (K.backwardSurvivorMap j0 last ordered j hj1 hj2 (φ p)) V V +
          (K.stageMetric j r).inner (K.backwardSurvivorMap j0 last ordered j hj1 hj2 (φ p)) V V| ≤
          η₀ * (K.stageMetric j r).inner (K.backwardSurvivorMap j0 last ordered j hj1 hj2 (φ p)) V V) := by
  subst hj
  have hBopen : IsOpen (riemannianBallOf H.metric H.basepoint (2 * R)) :=
    Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (2 * R)
  have hWr := hboot r hrI
  obtain ⟨hle, φr, hφr, hφrall⟩ := exists_lift_of_surv H K j0 J
    ⟨riemannianBallOf H.metric H.basepoint (2 * R), hBopen⟩ hJ hBne hWr.1
  have hcmp := metric_compare_sharp H K j0 J ht0 hrI.1 hrI.2 hrh (by linarith) hδ0 hε₁ hε₁1 hη hδ
    hj0 (last := actS K r) rfl hle hBopen
    (fun r' hr' => (hboot r' ⟨hr'.1, hr'.2.trans hrI.2⟩).2) φr hφr (fun p hp => (hφrall p hp).1) hck
  have hfe : ∀ q ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      K.backwardSurvivorMap j0 last ordered (actS K r) hj1 hj2 (φ q) = (φr q).val := by
    intro q hq
    exact tracked_unique K hj1 J q (tracked_restrict K ordered hj1 hj2 J q (φ q) (hφJ q hq))
      (hφrall q hq).2
  refine ⟨fun p hp => ?_, fun p hp V => ?_⟩
  · rw [ckErr_congr_open H (K.stageMetric (actS K r) r)
      (fun q => K.backwardSurvivorMap j0 last ordered (actS K r) hj1 hj2 (φ q))
      (fun q => (φr q).val) ⟨riemannianBallOf H.metric H.basepoint (2 * R), hBopen⟩ hfe r⁻¹ 0 p hp]
    exact lt_of_lt_of_le (hcmp p hp) hε₁ε
  · exact defectAt_mono K _ _ V r hηη₀
      (defect_clause_of_weak K j0 J _ hWr last ordered hj1 hj2 φ p hp (hφJ p hp) V)

theorem ico_datum (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (j0 : Fin (K.eventCount + 1)) (J : H.Carrier → (K.stage j0).Carrier)
    {R t η η₀ ε₁ δ' ε : ℝ} (ht0 : 0 < t) (h2t : 2 * t < K.horizon) (hj0 : actS K t = j0)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηη₀ : η / 2 ≤ η₀) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₁ε : ε₁ ≤ ε)
    (hη : 10 * (η / 2) ≤ ε₁) (hδ0 : 0 ≤ δ') (hδ : 10 * δ' ≤ ε₁)
    (hBne : (riemannianBallOf H.metric H.basepoint (2 * R)).Nonempty)
    (hJ : ContMDiffOn (𝓡 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J (riemannianBallOf H.metric H.basepoint (2 * R)))
    (hck : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (K.stageMetric j0 t) t⁻¹ J 0 p < δ')
    (hboot : ∀ s ∈ Icc t (2 * t),
      WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) (η / 2) s) :
    ∃ (last : Fin (K.eventCount + 1)) (ordered : j0 ≤ last) (a b : ℝ) (_ : a ≤ t) (_ : 2 * t < b)
      (_ : b ≤ K.horizon)
      (stages : ∀ r : Icc (0 : ℝ) K.horizon, (r : ℝ) ∈ Ico a b →
        j0 ≤ K.activeStage r ∧ K.activeStage r ≤ last)
      (φ : H.Carrier → K.backwardSurvivorDomain j0 last ordered),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (2 * R)) ∧
      (∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
        K.backwardSurvivorMap j0 last ordered j0 le_rfl ordered (φ p) = J p) ∧
      (∀ (r : Icc (0 : ℝ) K.horizon) (hr : (r : ℝ) ∈ Ico a b), (r : ℝ) ∈ Icc t (2 * t) →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (K.stageMetric (K.activeStage r) r) r⁻¹
            (fun q => K.backwardSurvivorMap j0 last ordered (K.activeStage r) (stages r hr).1
              (stages r hr).2 (φ q)) 0 p < ε) ∧
      (∀ (r : Icc (0 : ℝ) K.horizon) (hr : (r : ℝ) ∈ Ico a b), (r : ℝ) ∈ Icc t (2 * t) →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap j0 last ordered (K.activeStage r)
              (stages r hr).1 (stages r hr).2 (φ p)),
            |2 * (r : ℝ) * ricciTensor (K.stageMetric (K.activeStage r) r)
                (K.backwardSurvivorMap j0 last ordered (K.activeStage r) (stages r hr).1
                  (stages r hr).2 (φ p)) V V +
              (K.stageMetric (K.activeStage r) r).inner (K.backwardSurvivorMap j0 last ordered
                (K.activeStage r) (stages r hr).1 (stages r hr).2 (φ p)) V V| ≤
              η₀ * (K.stageMetric (K.activeStage r) r).inner (K.backwardSurvivorMap j0 last ordered
                (K.activeStage r) (stages r hr).1 (stages r hr).2 (φ p)) V V) ∧
      (K.time j0 = t → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
        metricScalarAt (K.initialMetric j0)
          (K.backwardSurvivorMap j0 last ordered j0 le_rfl ordered (φ p)) ≤ 0) := by
  have hBopen : IsOpen (riemannianBallOf H.metric H.basepoint (2 * R)) :=
    Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (2 * R)
  have h2 : (2 * t) ∈ Icc t (2 * t) := ⟨by linarith, le_rfl⟩
  obtain ⟨hlast, φ, hφ, hφall⟩ := exists_lift_of_surv H K j0 J
    ⟨riemannianBallOf H.metric H.basepoint (2 * R), hBopen⟩ hJ hBne (hboot (2 * t) h2).1
  obtain ⟨a, b, hat, htb, hb, hwin⟩ := window_stages K ht0 h2t
  have hφJ : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      K.backwardSurvivorMap j0 (actS K (2 * t)) hlast j0 le_rfl hlast (φ p) = J p :=
    fun p hp => (hφall p hp).1
  have hstg : ∀ r : Icc (0 : ℝ) K.horizon, (r : ℝ) ∈ Ico a b →
      j0 ≤ K.activeStage r ∧ K.activeStage r ≤ actS K (2 * t) := by
    intro r hr
    have := hwin r r.2 hr
    rw [actS_eq_activeStage K r, hj0] at this
    exact this
  refine ⟨actS K (2 * t), hlast, a, b, hat, htb, hb, hstg, φ, hφ, hφJ, ?_, ?_, ?_⟩
  · intro r hr hrI p hp
    exact (ckErr_and_defect_at_stage H K j0 J ht0 hj0 hη0 hηη₀ hε₁ hε₁1 hε₁ε hη hδ0 hδ hBne hJ hck hboot hlast φ
      hφJ hrI r.2.2 (actS_eq_activeStage K r) (hstg r hr).1 (hstg r hr).2).1 p hp
  · intro r hr hrI p hp V
    exact (ckErr_and_defect_at_stage (ε := ε) H K j0 J ht0 hj0 hη0 hηη₀ hε₁ hε₁1 hε₁ε hη hδ0 hδ hBne hJ hck hboot hlast
      φ hφJ hrI r.2.2 (actS_eq_activeStage K r) (hstg r hr).1 (hstg r hr).2).2 p hp V
  · intro htime p hp
    rw [hφJ p hp]
    have hini := K.stageMetric_initial j0
    rw [htime] at hini
    rw [← hini]
    refine scalar_nonpos_of_quad_defect (η := η / 2) (K.stageMetric j0 t) (J p) ht0 (by linarith) ?_
    subst hj0
    have hself : TrackedAt K (le_refl (actS K t)) J p (J p) :=
      ⟨⟨J p, K.mem_backwardSurvivorDomain_self _ (J p)⟩, rfl,
        K.backwardSurvivorMap_last _ _ le_rfl ⟨J p, K.mem_backwardSurvivorDomain_self _ (J p)⟩⟩
    intro V
    exact (hboot t ⟨le_rfl, by linarith⟩).2 le_rfl p hp (J p) hself V

end DifferentialGeometry.RicciFlow.LongTime

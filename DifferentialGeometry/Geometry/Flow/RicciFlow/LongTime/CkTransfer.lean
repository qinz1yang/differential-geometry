module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackError
public import DifferentialGeometry.Geometry.Metric.Convergence.ReferenceChange
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricImmersion
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventRightFamily
public import DifferentialGeometry.Geometry.Metric.CkCloseness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventGeometry

public section

section RightFamily

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Observe
variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (O : ObservationTower P g)

theorem observe_last_time_le {t ε0 b : ℝ} (ht : 0 < t)
    (hgap : ∀ s ∈ O.eventTimes, t < s → s ≤ t + ε0 → False) (htb : t ≤ b) (hb : b ≤ t + ε0) :
    (O.observe b (ht.le.trans htb)).time
      (Fin.last (O.observe b (ht.le.trans htb)).eventCount) ≤ t := by
  set HB := O.observe b (ht.le.trans htb) with hHB
  have hEv : HB.eventTimes = O.eventTimes ∩ Ioc 0 b :=
    (O.eventTimes_inter _ (ht.le.trans htb)).symm
  rcases Fin.eq_zero_or_eq_succ (Fin.last HB.eventCount) with h0 | ⟨j, hj⟩
  · rw [h0, HB.time_zero]; exact ht.le
  · have hmem : HB.time (Fin.last HB.eventCount) ∈ HB.eventTimes := ⟨j, hj ▸ rfl⟩
    rw [hEv] at hmem
    by_contra hcon
    exact hgap _ hmem.1 (not_le.mp hcon) (hmem.2.2.trans hb)

theorem rightData (t : ℝ) (ht : 0 < t) :
    ∃ (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (G : ℝ → Q.Metric) (ε0 : ℝ), 0 < ε0 ∧
      (∀ s ∈ O.eventTimes, t < s → s ≤ t + ε0 → False) ∧
      Q.MetricSmoothUpTo G (Icc t (t + ε0)) ∧
      ∀ s : ℝ, t ≤ s → s ≤ t + ε0 → ∃ _ : postStage O s = Q, HEq (postMetric O s) (G s) := by
  obtain ⟨ε0, hε0, -, hgap⟩ := exists_eventFree_gap O (te := t)
  have htb : t ≤ t + ε0 := by linarith
  have hb : 0 ≤ t + ε0 := by linarith
  set HB := O.observe (t + ε0) hb with hHB
  have htl : HB.time (Fin.last HB.eventCount) ≤ t :=
    observe_last_time_le O ht hgap htb le_rfl
  have hlt : HB.time (Fin.last HB.eventCount) < t + ε0 := by linarith
  have hlt2 : HB.time (Fin.last HB.eventCount) < HB.horizon := hlt
  have hfs : ∀ τ, HB.stageMetric (Fin.last HB.eventCount) τ =
      (HB.finalSlab hlt).flow.metric τ := by
    intro τ
    simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left hlt2]
  have hsmooth : (HB.stage (Fin.last HB.eventCount)).MetricSmoothUpTo
      (HB.stageMetric (Fin.last HB.eventCount)) (Icc t (t + ε0)) := by
    have hG : HB.stageMetric (Fin.last HB.eventCount) = (HB.finalSlab hlt).flow.metric :=
      funext hfs
    rw [hG]
    refine (HB.finalSlab hlt).smoothUpTo.mono ?_
    intro x hx
    exact ⟨htl.trans hx.1, hx.2⟩
  have hk : ∀ a (ha : 0 ≤ a) (hab : a ≤ t + ε0), t ≤ a →
      HB.activeStage ⟨a, ha, hab⟩ = Fin.last HB.eventCount := fun a ha hab hta =>
    le_antisymm (Fin.le_last _) (HB.le_activeStage _ _ (htl.trans hta))
  refine ⟨HB.stage (Fin.last HB.eventCount), HB.stageMetric (Fin.last HB.eventCount), ε0, hε0,
    hgap, hsmooth, fun s hts hs2 => ?_⟩
  have hs0 : 0 ≤ s := ht.le.trans hts
  obtain ⟨e, hm⟩ := observe_last_eq O s (t + ε0) hs0 hb hs2 (hk s hs0 hs2 hts) hlt
  exact ⟨(postStage_eq_observe O s hs0).1.trans e,
    (postStage_eq_observe O s hs0).2.trans (hm s (htl.trans hts) le_rfl)⟩

theorem exists_right_family (t : ℝ) (ht : 0 < t) :
    ∃ (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (G : ℝ → Q.Metric) (ε0 : ℝ), 0 < ε0 ∧
      Q.MetricSmoothUpTo G (Icc t (t + ε0)) ∧
      ∀ s : ℝ, t ≤ s → s ≤ t + ε0 → ∃ _ : postStage O s = Q, HEq (postMetric O s) (G s) := by
  obtain ⟨Q, G, ε0, hε0, -, hG, hs⟩ := rightData O t ht
  exact ⟨Q, G, ε0, hε0, hG, hs⟩

theorem hRegRight :
    ∀ t : ℝ, 0 < t → ∀ δ : ℝ, 0 < δ → ∃ s : RegularSlice O,
      t ≤ s.time ∧ s.time < t + δ ∧ postStage O t = postStage O s.time := by
  intro t ht δ hδ
  obtain ⟨Q, G, ε0, hε0, hgap, -, hs⟩ := rightData O t ht
  set s : ℝ := t + min δ ε0 / 2 with hsdef
  have hm : 0 < min δ ε0 := lt_min hδ hε0
  have hts : t < s := by rw [hsdef]; linarith
  have hsε : s ≤ t + ε0 := by rw [hsdef]; linarith [min_le_right δ ε0]
  have hsδ : s < t + δ := by rw [hsdef]; linarith [min_le_left δ ε0]
  have hs0 : 0 < s := ht.trans hts
  have hreg : s ∉ O.eventTimes := fun he => hgap s he hts hsε
  have hpre : (O.observe s hs0.le).time (Fin.last (O.observe s hs0.le).eventCount) < s := by
    apply DifferentialGeometry.RicciFlow.Surgery.time_lt_of_non_event (O.observe s hs0.le) hs0
    intro he
    rw [← O.eventTimes_inter s hs0.le] at he
    exact hreg he.1
  refine ⟨⟨s, hs0, hreg, hpre⟩, hts.le, hsδ, ?_⟩
  obtain ⟨e1, -⟩ := hs t le_rfl (by linarith)
  obtain ⟨e2, -⟩ := hs s hts.le hsε
  exact e1.trans e2.symm

end Observe

end DifferentialGeometry.RicciFlow.LongTime
end
end RightFamily

open DifferentialGeometry.Geometry.Metric

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set Filter TopologicalSpace
open Manifold DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Core

variable (H₁ : FiniteVolumeHyperbolicModel.{u}) {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

omit [T2Space N] [SigmaCompactSpace N] in
theorem exists_partialDiffeo_of_injOn (f : H₁.Carrier → N) (U : Opens H₁.Carrier)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    (hinjU : Set.InjOn f U) (z : H₁.Carrier) (hz : z ∈ U) :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H₁.Carrier N (∞ : WithTop ℕ∞),
      Φ.source = (U : Set H₁.Carrier) ∧ ∀ x ∈ (U : Set H₁.Carrier), Φ x = f x := by
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) :=
    isLocalDiffeomorph_of_injective_mfderiv _ (Pullback.contMDiff_restrict f U hF)
      (immersion_restrict_inj H₁ f U hF hinj) rfl
  have hinj' : Function.Injective (fun x : U => f x) := fun a b hab =>
    Subtype.ext (hinjU a.2 b.2 hab)
  let p : U := ⟨z, hz⟩
  let V := hf.image
  let e : Diffeomorph (𝓡 3) (𝓡 3) U V ∞ :=
    DifferentialGeometry.Topology.diffeomorphRangeOfInjective hf hinj'
  let iU := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) U ⟨p⟩
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) V ⟨e p⟩
  let Φ := (iU.symm.trans e.toPartialDiffeomorph).trans iV
  have hsrc : Φ.source = (U : Set H₁.Carrier) := by
    ext x
    change ((x ∈ iU.target ∧ iU.symm x ∈ (univ : Set U)) ∧
      e (iU.symm x) ∈ (univ : Set V)) ↔ x ∈ U
    simp only [mem_univ, and_true, iU,
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  refine ⟨Φ, hsrc, fun x hx => ?_⟩
  change (e (iU.symm x) : N) = _
  rw [show iU.symm x = (⟨x, hx⟩ : U) from
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply (𝓡 3) U ⟨p⟩ hx]
  rfl

omit [SigmaCompactSpace N] in
theorem pullbackRestrict_eq_local (g : SmoothRiemannianMetric (𝓡 3) N)
    (f : H₁.Carrier → N) (U : Opens H₁.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H₁.Carrier N (∞ : WithTop ℕ∞))
    (hU : (U : Set H₁.Carrier) ⊆ Φ.source) (hΦ : ∀ x ∈ (U : Set H₁.Carrier), Φ x = f x) :
    pullbackRestrict H₁ g f U hF hinj =
      Naturality.localPullbackMetric Φ U hU (Naturality.partialImage Φ U hU) subset_rfl
        (g.restrictOpen (Naturality.partialImage Φ U hU)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Naturality.localPullbackMetric_inner]
  have hev : (Φ : H₁.Carrier → N) =ᶠ[𝓝 (x : H₁.Carrier)] f := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy using hΦ y hy
  have hx : Φ x = f x := hΦ x x.2
  simp only [pullbackRestrict, SmoothRiemannianMetric.pullbackOfImmersion_inner,
    Pullback.mfderiv_comp_val f U hF x, hev.mfderiv_eq]
  have key : ∀ (y₁ y₂ : N), y₁ = y₂ → ∀ a b : EuclideanSpace ℝ (Fin 3),
      g.inner y₁ a b = g.inner y₂ a b := by
    intro y₁ y₂ h a b; subst h; rfl
  exact key _ _ hx.symm _ _

theorem ckErr_metric_change (gA gB : SmoothRiemannianMetric (𝓡 3) N) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) (f : H₁.Carrier → N) (U : Opens H₁.Carrier)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) (hinjU : Set.InjOn f U) {δ ε : ℝ} {p : ℕ}
    (hδ1 : δ < 1)
    (habs : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤ δ) →
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤ δ) →
      ∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε)
    (hN : ∀ y : N, ∀ j : ℕ, j ≤ p → metricDerivNorm (I := 𝓡 3) j (scaleMetric cB hcB gB)
      (scaleMetric cA hcA gA) (scaleMetric cA hcA gA) y ≤ δ)
    (hA : ∀ j : ℕ, j ≤ p → ∀ x ∈ U, Geometry.Hyperbolic.ckErr H₁ gA cA f j x ≤ δ) :
    ∀ j : ℕ, j ≤ p → ∀ x ∈ U, Geometry.Hyperbolic.ckErr H₁ gB cB f j x ≤ ε := by
  intro j hj x hx
  have hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) := fun y hy =>
    (ckErr0_immersion H₁ gA cA f y ((hA 0 (Nat.zero_le _) y hy).trans_lt hδ1)).2
  obtain ⟨Φ, hsrc, hΦ⟩ := exists_partialDiffeo_of_injOn H₁ f U hF hinj hinjU x hx
  have hU : (U : Set H₁.Carrier) ⊆ Φ.source := hsrc.symm.subset
  let W := Naturality.partialImage Φ U hU
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) W.isOpen)
  have eA := pullbackRestrict_eq_local H₁ (scaleMetric cA hcA gA) f U hF hinj Φ hU hΦ
  have eB := pullbackRestrict_eq_local H₁ (scaleMetric cB hcB gB) f U hF hinj Φ hU hΦ
  have h1 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      metricDerivNorm (I := 𝓡 3) r (pullbackRestrict H₁ (scaleMetric cA hcA gA) f U hF hinj)
        (H₁.metric.restrictOpen U) (H₁.metric.restrictOpen U) y ≤ δ := by
    intro y r hr
    rw [← metricPullbackError_eq_metricDerivNorm H₁ gA cA hcA f U hF hinj r y]
    exact hA r hr y y.2
  have h2 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      metricDerivNorm (I := 𝓡 3) r (pullbackRestrict H₁ (scaleMetric cB hcB gB) f U hF hinj)
        (pullbackRestrict H₁ (scaleMetric cA hcA gA) f U hF hinj)
        (pullbackRestrict H₁ (scaleMetric cA hcA gA) f U hF hinj) y ≤ δ := by
    intro y r hr
    rw [eA, eB, Naturality.metricDerivNorm_localPullback Φ U hU W subset_rfl _ _ _ r y,
      DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    exact hN _ r hr
  have key := habs _ _ _ h1 h2 ⟨x, hx⟩ j hj
  rw [metricPullbackError_eq_metricDerivNorm H₁ gB cB hcB f U hF hinj j ⟨x, hx⟩]
  exact key

end Core

section Flow

theorem exists_small_derivNorm (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (G : ℝ → Q.Metric) {a ε0 : ℝ}
    (ha : 0 < a) (hε0 : 0 < ε0) (hG : Q.MetricSmoothUpTo G (Icc a (a + ε0))) (p : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ ε0 ∧ ∀ t : ℝ, a ≤ t → t ≤ a + ε1 → ∀ (x : Q.Carrier) (j : ℕ),
      j ≤ p → metricDerivNorm j (normFamily Q G t) (normFamily Q G a)
        (normFamily Q G a) x ≤ ε := by
  have hĜ := metricSmoothUpTo_normFamily Q G ha hG
  have hcomp : IsCompact (univ : Set Q.Carrier) := isCompact_univ
  have hj (j : ℕ) : ∀ᶠ t in 𝓝[Icc a (a + ε0)] a, ∀ x ∈ (univ : Set Q.Carrier),
      metricDerivNorm j (normFamily Q G t) (normFamily Q G a) (normFamily Q G a) x
        < ε := by
    have he (x : Q.Carrier) :
        {q : ℝ × Q.Carrier | metricDerivNorm j (normFamily Q G q.1) (normFamily Q G a)
          (normFamily Q G a) q.2 < ε} ∈ 𝓝[Icc a (a + ε0)] a ×ˢ 𝓝 x := by
      have h := (hĜ.metricDerivNorm_continuousOn Q (normFamily Q G a) (normFamily Q G a) j
        (a, x) ⟨⟨le_rfl, by linarith⟩, mem_univ x⟩).eventually_lt_const
        (by simpa only [DerivativeNorm.metricDerivNorm_self] using hε)
      simp only [nhdsWithin_prod_eq, nhdsWithin_univ] at h
      exact h
    have hprod : ∀ᶠ q in 𝓝[Icc a (a + ε0)] a ×ˢ 𝓝ˢ (univ : Set Q.Carrier),
        metricDerivNorm j (normFamily Q G q.1) (normFamily Q G a)
          (normFamily Q G a) q.2 < ε :=
      hcomp.mem_prod_nhdsSet_of_forall (fun x _ => he x)
    exact hprod.curry.mono (fun _ ht => ht.self_of_nhdsSet)
  have hall : ∀ᶠ t in 𝓝[Icc a (a + ε0)] a, ∀ j ∈ Finset.range (p + 1),
      ∀ x ∈ (univ : Set Q.Carrier),
      metricDerivNorm j (normFamily Q G t) (normFamily Q G a) (normFamily Q G a) x
        < ε :=
    (Filter.eventually_all_finset _).mpr (fun j _ => hj j)
  rw [nhdsWithin_Icc_eq_nhdsGE (by linarith)] at hall
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hall
  refine ⟨min ((u - a) / 2) ε0, lt_min (by linarith [mem_Ioi.mp hu]) hε0, min_le_right _ _, ?_⟩
  intro t hat hta x j hj
  have h1 : t ∈ Ico a u := ⟨hat, by
    have := min_le_left ((u - a) / 2) ε0
    linarith [mem_Ioi.mp hu]⟩
  exact (hsub h1 j (Finset.mem_range.mpr (by omega)) x (mem_univ x)).le

theorem heq_cast_comp {X : Type u} {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B)
    (q : X → A.Carrier) :
    HEq q (fun x => cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier h) (q x)) := by
  subst h; rfl

theorem ckErr_heq (H₁ : FiniteVolumeHyperbolicModel.{u}) {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (h : A = B) {gA : A.Metric} {gB : B.Metric} (hg : HEq gA gB)
    {qA : H₁.Carrier → A.Carrier} {qB : H₁.Carrier → B.Carrier} (hq : HEq qA qB) (c : ℝ)
    (j : ℕ) (x : H₁.Carrier) :
    Geometry.Hyperbolic.ckErr H₁ gA c qA j x = Geometry.Hyperbolic.ckErr H₁ gB c qB j x := by
  subst h; cases hg; cases hq; rfl

theorem contMDiffOn_heq {H₁ : FiniteVolumeHyperbolicModel.{u}} {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (h : A = B) {qA : H₁.Carrier → A.Carrier} {qB : H₁.Carrier → B.Carrier} (hq : HEq qA qB)
    (U : Set H₁.Carrier) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ qA U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ qB U := by
  subst h; cases hq; exact id

theorem injOn_heq {H₁ : FiniteVolumeHyperbolicModel.{u}} {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (h : A = B) {qA : H₁.Carrier → A.Carrier} {qB : H₁.Carrier → B.Carrier} (hq : HEq qA qB)
    (U : Set H₁.Carrier) : Set.InjOn qA U → Set.InjOn qB U := by
  subst h; cases hq; exact id

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem ckTransfer (O : ObservationTower P g) :
    ∀ (p : ℕ) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∃ τ : ℝ, 0 < τ ∧
      ∀ s : ℝ, t ≤ s → s < t + τ →
      ∀ (H₁ : FiniteVolumeHyperbolicModel.{u}) (U : TopologicalSpace.Opens H₁.Carrier)
        (q : H₁.Carrier → (postStage O t).Carrier) (q' : H₁.Carrier → (postStage O s).Carrier),
        HEq q q' → ContMDiffOn (𝓡 3) (𝓡 3) ∞ q U → Set.InjOn q U →
        ((∀ j : ℕ, j ≤ p → ∀ x ∈ U, Geometry.Hyperbolic.ckErr H₁ (postMetric O t) t⁻¹ q j x ≤ δ) →
          ∀ j : ℕ, j ≤ p → ∀ x ∈ U, Geometry.Hyperbolic.ckErr H₁ (postMetric O s) s⁻¹ q' j x ≤ ε) ∧
        ((∀ j : ℕ, j ≤ p → ∀ x ∈ U, Geometry.Hyperbolic.ckErr H₁ (postMetric O s) s⁻¹ q' j x ≤ δ) →
          ∀ j : ℕ, j ≤ p → ∀ x ∈ U, Geometry.Hyperbolic.ckErr H₁ (postMetric O t) t⁻¹ q j x ≤ ε) := by
  intro p ε hε
  obtain ⟨δc, hδc, habs⟩ := Convergence.ckComp_abstract (E := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) p hε
  set δ := min δc (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδc (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨Q, G, ε0, hε0, hG, hfam⟩ := exists_right_family O t ht
  obtain ⟨δ3, hδ3, h3⟩ := three_metric_closeness (M := Q.Carrier) p δ hδ
  obtain ⟨ε1, hε1, hε1le, hsmall⟩ := exists_small_derivNorm Q G ht hε0 hG p
    (ε := min δ (δ3 / 2)) (lt_min hδ (by linarith))
  refine ⟨ε1, hε1, fun s hts hst H₁ U q q' hqq' hqs hqi => ?_⟩
  have hs0 : 0 < s := ht.trans_le hts
  obtain ⟨eT, hGT⟩ := hfam t le_rfl (by linarith)
  obtain ⟨eS, hGS⟩ := hfam s hts (by linarith)
  set gT := scaleMetric t⁻¹ (inv_pos.mpr ht) (G t) with hgT
  set gS := scaleMetric s⁻¹ (inv_pos.mpr hs0) (G s) with hgS
  have hfwd : ∀ y : Q.Carrier, ∀ j : ℕ, j ≤ p →
      metricDerivNorm (I := 𝓡 3) j gS gT gT y ≤ min δ (δ3 / 2) := by
    intro y j hj
    have := hsmall s hts (by linarith) y j hj
    rwa [normFamily_of_pos Q G hs0, normFamily_of_pos Q G ht] at this
  have hbwd : ∀ y : Q.Carrier, ∀ j : ℕ, j ≤ p → metricDerivNorm (I := 𝓡 3) j gT gS gS y ≤ δ := by
    intro y j hj
    exact (h3 gS gS gT (fun z i _ => by rw [DerivativeNorm.metricDerivNorm_self]; exact hδ3)
      (fun z i hi => (hfwd z i hi).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
      y j hj).le
  let qQ : H₁.Carrier → Q.Carrier := fun x => cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier eT) (q x)
  have hq1 : HEq q qQ := heq_cast_comp eT q
  have hq2 : HEq q' qQ := hqq'.symm.trans hq1
  have hcT : ∀ j x, Geometry.Hyperbolic.ckErr H₁ (postMetric O t) t⁻¹ q j x = Geometry.Hyperbolic.ckErr H₁ (G t) t⁻¹ qQ j x :=
    fun j x => ckErr_heq H₁ eT hGT hq1 _ j x
  have hcS : ∀ j x, Geometry.Hyperbolic.ckErr H₁ (postMetric O s) s⁻¹ q' j x = Geometry.Hyperbolic.ckErr H₁ (G s) s⁻¹ qQ j x :=
    fun j x => ckErr_heq H₁ eS hGS hq2 _ j x
  have hQs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ qQ U := contMDiffOn_heq eT hq1 _ hqs
  have hQi : Set.InjOn qQ U := injOn_heq eT hq1 _ hqi
  have habsU : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤ δ) →
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤ δ) →
      ∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε :=
    fun A gHat gBase h1 h2 x q hq => habs isOpen_univ A gHat gBase
      (fun z _ r hr => (h1 z r hr).trans (min_le_left _ _))
      (fun z _ r hr => (h2 z r hr).trans (min_le_left _ _)) x (mem_univ x) q hq
  constructor
  · intro hA j hj x hx
    rw [hcS]
    exact ckErr_metric_change H₁ (G t) (G s) (inv_pos.mpr ht) (inv_pos.mpr hs0) qQ U hQs hQi
      hδ1 habsU (fun y i hi => (hfwd y i hi).trans (min_le_left _ _))
      (fun i hi z hz => by rw [← hcT]; exact hA i hi z hz) j hj x hx
  · intro hB j hj x hx
    rw [hcT]
    exact ckErr_metric_change H₁ (G s) (G t) (inv_pos.mpr hs0) (inv_pos.mpr ht) qQ U hQs hQi
      hδ1 habsU hbwd (fun i hi z hz => by rw [← hcS]; exact hB i hi z hz) j hj x hx

end Flow

end DifferentialGeometry.RicciFlow.LongTime

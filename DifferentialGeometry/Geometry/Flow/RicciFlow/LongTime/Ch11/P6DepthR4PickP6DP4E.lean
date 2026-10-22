import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.EndpointProtectionC11G
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DepthDriverR4P6DP4D
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6FirstFailureP6FF

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped NNReal Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem activeStage_time_succ_P6DP4E (K : RetainedCoreHistory.{u}) (e : Fin K.eventCount)
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (hσ : (σ : ℝ) = K.time e.succ) :
    K.toHistory.activeStage σ = e.succ := by
  refine ObservedHistory.activeStage_eq_of_maximal _ σ e.succ hσ.symm.le fun k' hk' => ?_
  have h : K.time k' ≤ K.time e.succ := hσ ▸ hk'
  exact K.time_strictMono.le_iff_le.mp h

theorem edist_activeStage_eq_P6DP4E (H : ObservedHistory.{u})
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {endpoint : (H.stage last).Carrier}
    (A : BackwardPointTrace H first last hle endpoint) (t : Icc (0 : ℝ) H.horizon)
    (k : Fin (H.eventCount + 1)) (hk : H.activeStage t = k)
    (h1 : first ≤ H.activeStage t) (h2 : H.activeStage t ≤ last) (h1' : first ≤ k) (h2' : k ≤ last)
    (y : (H.stageAt t).Carrier) (y' : (H.stage k).Carrier) (hy : HEq y y') :
    riemannianEDistOf (H.stageMetric (H.activeStage t) t) (A.point (H.activeStage t) h1 h2) y =
      riemannianEDistOf (H.stageMetric k t) (A.point k h1' h2') y' := by
  suffices key : ∀ (j : Fin (H.eventCount + 1)) (hj : j = k) (g1 : first ≤ j) (g2 : j ≤ last)
      (z : (H.stage j).Carrier), HEq z y' →
      riemannianEDistOf (H.stageMetric j t) (A.point j g1 g2) z =
        riemannianEDistOf (H.stageMetric k t) (A.point k h1' h2') y' from
    key (H.activeStage t) hk h1 h2 y hy
  intro j hj g1 g2 z hz
  subst hj
  obtain rfl := eq_of_heq hz
  rfl

theorem prot_of_scalar_lt_P6DP4E :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : ObservedHistory.{u}} {e : Fin H.eventCount} {q : CutoffParameters}
        (R : GeometricCutoffRecord H e q), q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
        (∀ b, (R.static b).hasCanonicalWindow) →
        StandardCap.transitionEnd + 10 < q.modelRadius →
        ∀ z : (H.stage e.succ).Carrier,
          (∀ b, metricScalarAt (H.event e).outputMetric z < (R.static b).neck.scale / 2) →
          ∀ b, z ∉ (R.static b).window ''
            {x : standardCapWindow q.modelRadius | ‖x.val‖ ≤ StandardCap.transitionEnd + 10} := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_not_ageZeroCapPoint_of_scalar_lt_C11G.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H e q R hacc hm hcan hDm z hz b
  have hD : StandardCap.transitionEnd + 9 < q.modelRadius - 1 := by linarith
  have hD1 : q.modelRadius - 1 + 1 ≤ q.modelRadius := by linarith
  exact not_mem_capWindow_inner_of_not_ageZero_C11G R hD (h R hacc hm hcan hD1 z hz) b

theorem scalar_lt_half_scale_of_sep_P6DP4E {a C R scal S : ℝ}
    (hsep : 2 * max a (C * R) < S) (hz : scal ≤ C * R) : scal < S / 2 := by
  have := le_max_right a (C * R)
  linarith

theorem scalar_lt_half_scale_of_sep_seed_P6DP4E {a C R scal S : ℝ}
    (hsep : 2 * max a (C * R) < S) (hz : scal ≤ a) : scal < S / 2 := by
  have := le_max_left a (C * R)
  linarith

theorem exists_pick_frequently_eventually_P6DP4E {s : ℕ → ℝ} {Bad Good : ℕ → ℝ → Prop}
    (hB : ∀ m, ∃ᶠ t in 𝓝[<] s m, Bad m t) (hG : ∀ m, ∀ᶠ t in 𝓝[<] s m, Good m t) :
    ∃ t : ℕ → ℝ, ∀ m, Bad m (t m) ∧ Good m (t m) := by
  choose t ht using fun m => ((hB m).and_eventually (hG m)).exists
  exact ⟨t, ht⟩

theorem eventually_close_P6DP4E {s R : ℝ} (hR : 0 < R) :
    ∀ᶠ t in 𝓝[<] s, s - t ≤ 1 / R ∧ t < s := by
  have hpos : 0 < 1 / R := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show s - 1 / R < s by linarith)] with t ht
  exact ⟨by linarith [ht.1], ht.2⟩

theorem hcomp_event_of_records_P6DP4E :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (H : ObservedHistory.{u}) (e : Fin H.eventCount) {q : CutoffParameters}
      (R : GeometricCutoffRecord H e q)
      {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
      {endpoint : (H.stage last).Carrier}
      (A : BackwardPointTrace H first last hle endpoint)
      (hf : first ≤ e.castSucc) (hl : e.succ ≤ last),
      (H.event e).old = (H.event e).transition.trace.retainedCore →
      (∀ b, (R.static b).hasCanonicalWindow) →
      q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder → StandardCap.transitionEnd + 10 < q.modelRadius →
      ∀ {ym : (H.stage e.castSucc).Carrier} {yp : (H.stage e.succ).Carrier},
      (H.event e).RegularCrossing ym yp →
      (∀ b, metricScalarAt (H.event e).outputMetric
          (A.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl) <
        (R.static b).neck.scale / 2) →
      (∀ b, metricScalarAt (H.event e).outputMetric yp < (R.static b).neck.scale / 2) →
      ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ t in 𝓝[<] H.time e.succ,
        riemannianEDistOf (H.stageMetric e.castSucc t)
            (A.point e.castSucc hf ((Fin.castSucc_lt_succ (i := e)).le.trans hl)) ym ≤
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
              (A.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl) yp +
            ENNReal.ofReal δ := by
  obtain ⟨ε₁, hε₁, hprot⟩ := prot_of_scalar_lt_P6DP4E.{u}
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), ?_⟩
  intro H e q R first last hle endpoint A hf hl hOld hcan hacc hm hDm ym yp hy hseed hyp δ hδ
  have hacc₁ : q.modelAccuracy ≤ ε₁ := hacc.trans (min_le_left _ _)
  have hacc₂ : q.modelAccuracy ≤ 1 / 2 := hacc.trans (min_le_right _ _)
  exact ObservedHistory.hcomp_event_of_noShortcut_P6DP4D H e A hf hl R.static hOld hcan hacc₂ hDm hy
    (hprot R hacc₁ hm hcan hDm _ hseed) (hprot R hacc₁ hm hcan hDm _ hyp) hδ

theorem hcomp_activeStage_of_event_P6DP4E (K : RetainedCoreHistory.{u}) (e : Fin K.eventCount)
    {Tn aSeed : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn)
    {p : (K.toHistory.stageAt Tn).Carrier}
    (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) p)
    (s t : Icc (0 : ℝ) K.toHistory.horizon) (hs : (s : ℝ) = K.time e.succ)
    (ht : (t : ℝ) ∈ Ioo (K.time e.castSucc) (K.time e.succ))
    (hat : aSeed ≤ t) (hts : t ≤ s) (hsT : s ≤ Tn) (has : aSeed ≤ s)
    (hf : K.toHistory.activeStage aSeed ≤ e.castSucc) (hl : e.succ ≤ K.toHistory.activeStage Tn)
    (w : (K.toHistory.stageAt s).Carrier) (y : (K.toHistory.stageAt t).Carrier)
    (wp : (K.toHistory.stage e.succ).Carrier) (ym : (K.toHistory.stage e.castSucc).Carrier)
    (hw : HEq w wp) (hy : HEq y ym) {d : ENNReal}
    (hev : riemannianEDistOf (K.toHistory.stageMetric e.castSucc t)
        (seedTrace.point e.castSucc hf ((Fin.castSucc_lt_succ (i := e)).le.trans hl)) ym ≤
      riemannianEDistOf (K.toHistory.stageMetric e.succ (K.time e.succ))
          (seedTrace.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl) wp + d) :
    riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (seedTrace.point (K.toHistory.activeStage t) (K.toHistory.activeStage_mono hat)
          (K.toHistory.activeStage_mono (hts.trans hsT))) y ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage s) s)
          (seedTrace.point (K.toHistory.activeStage s) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) w + d := by
  rw [edist_activeStage_eq_P6DP4E K.toHistory seedTrace t e.castSucc
      (RetainedCoreHistory.activeStage_eq_castSucc_of_mem_P6FF (H := K) e t ht) _ _ hf
      ((Fin.castSucc_lt_succ (i := e)).le.trans hl) y ym hy,
    edist_activeStage_eq_P6DP4E K.toHistory seedTrace s e.succ
      (activeStage_time_succ_P6DP4E K e s hs) _ _ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl
      w wp hw, hs]
  exact hev

theorem hcomp_R4_eventually_P6DP4E :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (K : RetainedCoreHistory.{u}) (e : Fin K.eventCount) {q : CutoffParameters}
      (R : GeometricCutoffRecord K.toHistory e q)
      {Tn aSeed : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn)
      {p : (K.toHistory.stageAt Tn).Carrier}
      (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
        (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) p)
      (hf : K.toHistory.activeStage aSeed ≤ e.castSucc)
      (hl : e.succ ≤ K.toHistory.activeStage Tn),
      (K.toHistory.event e).old = (K.toHistory.event e).transition.trace.retainedCore →
      (∀ b, (R.static b).hasCanonicalWindow) →
      q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder → StandardCap.transitionEnd + 10 < q.modelRadius →
      ∀ {ym : (K.toHistory.stage e.castSucc).Carrier} {wp : (K.toHistory.stage e.succ).Carrier},
      (K.toHistory.event e).RegularCrossing ym wp →
      (∀ b, metricScalarAt (K.toHistory.event e).outputMetric
          (seedTrace.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl) <
        (R.static b).neck.scale / 2) →
      (∀ b, metricScalarAt (K.toHistory.event e).outputMetric wp < (R.static b).neck.scale / 2) →
      ∀ {δ : ℝ}, 0 < δ →
      ∀ (s : Icc (0 : ℝ) K.toHistory.horizon), (s : ℝ) = K.time e.succ → ∀ (hsT : s ≤ Tn)
        (has : aSeed ≤ s) (w : (K.toHistory.stageAt s).Carrier), HEq w wp →
      ∀ᶠ t' in 𝓝[<] K.time e.succ, ∀ (t : Icc (0 : ℝ) K.toHistory.horizon), (t : ℝ) = t' →
        ∀ (hat : aSeed ≤ t) (hts : t ≤ s) (y : (K.toHistory.stageAt t).Carrier), HEq y ym →
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
            (seedTrace.point (K.toHistory.activeStage t) (K.toHistory.activeStage_mono hat)
              (K.toHistory.activeStage_mono (hts.trans hsT))) y ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage s) s)
              (seedTrace.point (K.toHistory.activeStage s) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) w + ENNReal.ofReal δ := by
  obtain ⟨ε₀, hε₀, h2⟩ := hcomp_event_of_records_P6DP4E.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K e q R Tn aSeed haT p seedTrace hf hl hOld hcan hacc hm hDm ym wp hy hseed hwp δ hδ s hs
    hsT has w hw
  have hev := h2 K.toHistory e R seedTrace hf hl hOld hcan hacc hm hDm hy hseed hwp hδ
  filter_upwards [hev, Ioo_mem_nhdsLT (K.time_strictMono (Fin.castSucc_lt_succ (i := e)))]
    with t' ht' hmem t htt hat hts y hyy
  subst htt
  exact hcomp_activeStage_of_event_P6DP4E K e haT seedTrace s t hs hmem hat hts hsT has hf hl w y
    wp ym hw hyy ht'

end DifferentialGeometry.RicciFlow.Surgery.Topology

module

public import DifferentialGeometry.Analysis.Estimates.FilterBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitStayEstimate
public import DifferentialGeometry.Analysis.Calculus.FiniteMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SurgeryNoShortcut
public import DifferentialGeometry.Analysis.Asymptotics
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Protection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstFailingSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CenterHistoryDistance

public section

section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hgood_center_transport {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    (H : EventData.ObservedHistory.{u}) (Tn aSeed s t : Icc (0 : ℝ) H.horizon)
    (haT : aSeed ≤ Tn) (hsT : s ≤ Tn) (has : aSeed ≤ s) (hat : aSeed ≤ t) (hts : t ≤ s)
    (p : (H.stageAt Tn).Carrier)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) p)
    (w : (H.stageAt s).Carrier) (y : (H.stageAt t).Carrier) {R Λ L δ : ℝ}
    (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ s),
      (s : ℝ) - Λ ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage s) s)
              (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) w +
            ENNReal.ofReal (Λ / Real.sqrt R) →
        4 * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hcomp : riemannianEDistOf (H.stageMetric (H.activeStage t) t)
        (seedTrace.point (H.activeStage t) (H.activeStage_mono hat)
          (H.activeStage_mono (hts.trans hsT))) y ≤
      riemannianEDistOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) w +
        ENNReal.ofReal (δ / Real.sqrt R))
    (hwinL : (s : ℝ) - Λ ^ 2 / R ≤ (t : ℝ) - L ^ 2 / R) (hLδ : L + δ ≤ Λ) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
      (t : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvt.trans (hts.trans hsT)))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage t) t)
              (seedTrace.point (H.activeStage t) (H.activeStage_mono hat)
                (H.activeStage_mono (hts.trans hsT))) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        4 * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  intro v hav hvt hvw z hd hz
  refine hgood v hav (hvt.trans hts) (by linarith) z ?_ hz
  have hsum : ENNReal.ofReal (δ / Real.sqrt R) + ENNReal.ofReal (L / Real.sqrt R) ≤
      ENNReal.ofReal (Λ / Real.sqrt R) := by
    rw [← ENNReal.ofReal_add (div_nonneg hδ (Real.sqrt_nonneg R))
      (div_nonneg hL (Real.sqrt_nonneg R)), ← add_div]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg R)
  calc _ ≤ _ := hd
    _ ≤ (riemannianEDistOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) w + ENNReal.ofReal (δ / Real.sqrt R)) +
          ENNReal.ofReal (L / Real.sqrt R) := add_le_add hcomp le_rfl
    _ = riemannianEDistOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) w +
          (ENNReal.ofReal (δ / Real.sqrt R) + ENNReal.ofReal (L / Real.sqrt R)) := add_assoc _ _ _
    _ ≤ _ := add_le_add le_rfl hsum

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hgood_center_transport_seq {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    (H : ℕ → EventData.ObservedHistory.{u}) (Tn aSeed s t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, s n ≤ Tn n) (has : ∀ n, aSeed n ≤ s n)
    (hat : ∀ n, aSeed n ≤ t n) (hts : ∀ n, t n ≤ s n)
    (p : ∀ n, ((H n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage (aSeed n))
      ((H n).activeStage (Tn n)) ((H n).activeStage_mono (haT n)) (p n))
    (w : ∀ n, ((H n).stageAt (s n)).Carrier) (y : ∀ n, ((H n).stageAt (t n)).Carrier)
    {R Λ : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hΛ : ∀ n, 2 ≤ Λ n)
    (hclose : ∀ n, (s n : ℝ) - t n ≤ 1 / R n)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (H n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ s n),
      (s n : ℝ) - Λ n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((H n).stageAt v).Carrier,
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage v) v)
            ((seedTrace n).point ((H n).activeStage v) ((H n).activeStage_mono hav)
              ((H n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (s n)) (s n))
              ((seedTrace n).point ((H n).activeStage (s n)) ((H n).activeStage_mono (has n))
                ((H n).activeStage_mono (hsT n))) (w n) +
            ENNReal.ofReal (Λ n / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) z →
        (H n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hcomp : ∀ n, riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n))
        ((seedTrace n).point ((H n).activeStage (t n)) ((H n).activeStage_mono (hat n))
          ((H n).activeStage_mono ((hts n).trans (hsT n)))) (y n) ≤
      riemannianEDistOf ((H n).stageMetric ((H n).activeStage (s n)) (s n))
          ((seedTrace n).point ((H n).activeStage (s n)) ((H n).activeStage_mono (has n))
            ((H n).activeStage_mono (hsT n))) (w n) +
        ENNReal.ofReal (1 / Real.sqrt (R n))) :
    ∀ n, ∀ (v : Icc (0 : ℝ) (H n).horizon) (hav : aSeed n ≤ v) (hvt : v ≤ t n),
      (t n : ℝ) - (Λ n - 2) ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((H n).stageAt v).Carrier,
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage v) v)
            ((seedTrace n).point ((H n).activeStage v) ((H n).activeStage_mono hav)
              ((H n).activeStage_mono (hvt.trans ((hts n).trans (hsT n))))) z ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n))
              ((seedTrace n).point ((H n).activeStage (t n)) ((H n).activeStage_mono (hat n))
                ((H n).activeStage_mono ((hts n).trans (hsT n)))) (y n) +
            ENNReal.ofReal ((Λ n - 2) / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) z →
        (H n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  intro n
  have hΛn := hΛ n
  have hRn := hR n
  have hwinL : (s n : ℝ) - Λ n ^ 2 / R n ≤ (t n : ℝ) - (Λ n - 2) ^ 2 / R n := by
    have h1 : (Λ n - 2) ^ 2 / R n + 1 / R n ≤ Λ n ^ 2 / R n := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hRn.le
      nlinarith
    linarith [hclose n]
  exact EventData.ObservedHistory.hgood_center_transport (H n) (Tn n) (aSeed n) (s n) (t n) (haT n) (hsT n) (has n)
    (hat n) (hts n) (p n) (seedTrace n) (w n) (y n) zero_le_one (by linarith) (hgood n)
    (hcomp n) hwinL (by linarith)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hcomp_event_of_noShortcut (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {endpoint : (H.stage last).Carrier}
    (A : Surgery.Topology.BackwardPointTrace H first last hle endpoint)
    (hf : first ≤ e.castSucc) (hl : e.succ ≤ last)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dc)
    {ym : (H.stage e.castSucc).Carrier} {yp : (H.stage e.succ).Carrier}
    (hy : (H.event e).RegularCrossing ym yp)
    (hseedprot : ∀ b, A.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl ∉
      (S b).window '' {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hyprot : ∀ b, yp ∉ (S b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t)
          (A.point e.castSucc hf ((Fin.castSucc_lt_succ (i := e)).le.trans hl)) ym ≤
        riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
            (A.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl) yp +
          ENNReal.ofReal δ :=
  H.surgery_no_shortcut e S hOld hcanonical hε hD (A.crossing e hf hl) hy hseedprot hyprot hδ

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

end
end

section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem edist_activeStage_eq (H : EventData.ObservedHistory.{u})
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {endpoint : (H.stage last).Carrier}
    (A : Surgery.Topology.BackwardPointTrace H first last hle endpoint) (t : Icc (0 : ℝ) H.horizon)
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

theorem prot_of_scalar_lt :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : EventData.ObservedHistory.{u}} {e : Fin H.eventCount} {q : Surgery.Topology.CutoffParameters}
        (R : Surgery.Topology.GeometricCutoffRecord H e q), q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
        (∀ b, (R.static b).hasCanonicalWindow) →
        DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius →
        ∀ z : (H.stage e.succ).Carrier,
          (∀ b, metricScalarAt (H.event e).outputMetric z < (R.static b).neck.scale / 2) →
          ∀ b, z ∉ (R.static b).window ''
            {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
  obtain ⟨ε₀, hε₀, h⟩ := LongTime.Dist.exists_not_ageZeroCapPoint_of_scalar_lt.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H e q R hacc hm hcan hDm z hz b
  have hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 9 < q.modelRadius - 1 := by linarith
  have hD1 : q.modelRadius - 1 + 1 ≤ q.modelRadius := by linarith
  exact LongTime.Dist.not_mem_capWindow_inner_of_not_ageZero R hD (h R hacc hm hcan hD1 z hz) b

theorem scalar_lt_half_scale_of_sep {a C R scal S : ℝ}
    (hsep : 2 * max a (C * R) < S) (hz : scal ≤ C * R) : scal < S / 2 := by
  have := le_max_right a (C * R)
  linarith

theorem scalar_lt_half_scale_of_sep_seed {a C R scal S : ℝ}
    (hsep : 2 * max a (C * R) < S) (hz : scal ≤ a) : scal < S / 2 := by
  have := le_max_left a (C * R)
  linarith

theorem hcomp_event_of_records :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount) {q : Surgery.Topology.CutoffParameters}
      (R : Surgery.Topology.GeometricCutoffRecord H e q)
      {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
      {endpoint : (H.stage last).Carrier}
      (A : Surgery.Topology.BackwardPointTrace H first last hle endpoint)
      (hf : first ≤ e.castSucc) (hl : e.succ ≤ last),
      (H.event e).old = (H.event e).transition.trace.retainedCore →
      (∀ b, (R.static b).hasCanonicalWindow) →
      q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder → DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius →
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
  obtain ⟨ε₁, hε₁, hprot⟩ := prot_of_scalar_lt.{u}
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), ?_⟩
  intro H e q R first last hle endpoint A hf hl hOld hcan hacc hm hDm ym yp hy hseed hyp δ hδ
  have hacc₁ : q.modelAccuracy ≤ ε₁ := hacc.trans (min_le_left _ _)
  have hacc₂ : q.modelAccuracy ≤ 1 / 2 := hacc.trans (min_le_right _ _)
  exact EventData.ObservedHistory.hcomp_event_of_noShortcut H e A hf hl R.static hOld hcan hacc₂ hDm hy
    (hprot R hacc₁ hm hcan hDm _ hseed) (hprot R hacc₁ hm hcan hDm _ hyp) hδ

theorem hcomp_activeStage_of_event (K : Surgery.Topology.RetainedCoreHistory.{u}) (e : Fin K.eventCount)
    {Tn aSeed : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn)
    {p : (K.toHistory.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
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
  rw [edist_activeStage_eq K.toHistory seedTrace t e.castSucc
      (Surgery.Topology.RetainedCoreHistory.activeStage_eq_castSucc_of_mem (H := K) e t ht) _ _ hf
      ((Fin.castSucc_lt_succ (i := e)).le.trans hl) y ym hy,
    edist_activeStage_eq K.toHistory seedTrace s e.succ
      (EventData.ObservedHistory.activeStage_eq_succ_of_time K.toHistory e s hs) _ _ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl
      w wp hw, hs]
  exact hev

theorem hcomp_R4_eventually :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (K : Surgery.Topology.RetainedCoreHistory.{u}) (e : Fin K.eventCount) {q : Surgery.Topology.CutoffParameters}
      (R : Surgery.Topology.GeometricCutoffRecord K.toHistory e q)
      {Tn aSeed : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn)
      {p : (K.toHistory.stageAt Tn).Carrier}
      (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
        (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) p)
      (hf : K.toHistory.activeStage aSeed ≤ e.castSucc)
      (hl : e.succ ≤ K.toHistory.activeStage Tn),
      (K.toHistory.event e).old = (K.toHistory.event e).transition.trace.retainedCore →
      (∀ b, (R.static b).hasCanonicalWindow) →
      q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder → DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius →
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
  obtain ⟨ε₀, hε₀, h2⟩ := hcomp_event_of_records.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K e q R Tn aSeed haT p seedTrace hf hl hOld hcan hacc hm hDm ym wp hy hseed hwp δ hδ s hs
    hsT has w hw
  have hev := h2 K.toHistory e R seedTrace hf hl hOld hcan hacc hm hDm hy hseed hwp hδ
  filter_upwards [hev, Ioo_mem_nhdsLT (K.time_strictMono (Fin.castSucc_lt_succ (i := e)))]
    with t' ht' hmem t htt hat hts y hyy
  subst htt
  exact hcomp_activeStage_of_event K e haT seedTrace s t hs hmem hat hts hsT has hf hl w y
    wp ym hw hyy ht'

end DifferentialGeometry.RicciFlow.LongTime

end
end


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem mem_Icc_of_mem_slab (K : Surgery.Topology.RetainedCoreHistory.{u}) (e : Fin K.eventCount) {t : ℝ}
    (ht : t ∈ Ioo (K.time e.castSucc) (K.time e.succ)) : t ∈ Icc (0 : ℝ) K.toHistory.horizon := by
  exact DifferentialGeometry.Analysis.Calculus.mem_Icc_of_mem_Ioo_of_strictMono_fin
    K.time_strictMono K.time_zero K.time_le_horizon ht

theorem exists_R4_center_family :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
      (i : ∀ k, Fin (K k).eventCount) {q : ℕ → Surgery.Topology.CutoffParameters}
      (rec : ∀ k, Surgery.Topology.GeometricCutoffRecord (K k).toHistory (i k) (q k))
      (Tn aSeed σ : ∀ k, Icc (0 : ℝ) (K k).toHistory.horizon)
      (haT : ∀ k, aSeed k ≤ Tn k) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k)
      (p : ∀ k, ((K k).toHistory.stageAt (Tn k)).Carrier)
      (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (K k).toHistory ((K k).toHistory.activeStage (aSeed k))
        ((K k).toHistory.activeStage (Tn k)) ((K k).toHistory.activeStage_mono (haT k)) (p k))
      (y : ∀ k, ((K k).toHistory.stageAt (σ k)).Carrier) (R Λ : ℕ → ℝ),
      (∀ k, 0 < R k) → (∀ k, 2 ≤ Λ k) → (∀ k, (aSeed k : ℝ) < σ k) →
      (∀ k, (σ k : ℝ) = (K k).time (i k).succ) →
      ∀ (hf : ∀ k, (K k).toHistory.activeStage (aSeed k) ≤ (i k).castSucc)
        (hl : ∀ k, (i k).succ ≤ (K k).toHistory.activeStage (Tn k)),
      (∀ k, ((K k).toHistory.event (i k)).old =
        ((K k).toHistory.event (i k)).transition.trace.retainedCore) →
      (∀ k b, ((rec k).static b).hasCanonicalWindow) →
      (∀ k, (q k).modelAccuracy ≤ ε₀) → (∀ k, 2 ≤ (q k).modelOrder) →
      (∀ k, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q k).modelRadius) →
      (∀ k b, metricScalarAt ((K k).toHistory.event (i k)).outputMetric
          ((seedTrace k).point (i k).succ ((hf k).trans (Fin.castSucc_lt_succ (i := i k)).le)
            (hl k)) < ((rec k).static b).neck.scale / 2) →
      (∀ k (wp : ((K k).toHistory.stage (i k).succ).Carrier), HEq (y k) wp →
        ∀ b, metricScalarAt ((K k).toHistory.event (i k)).outputMetric wp <
          ((rec k).static b).neck.scale / 2) →
      (∀ k, ∀ (v : Icc (0 : ℝ) (K k).toHistory.horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
        (σ k : ℝ) - Λ k ^ 2 / R k ≤ (v : ℝ) →
        ∀ z : ((K k).toHistory.stageAt v).Carrier,
          riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage v) v)
              ((seedTrace k).point ((K k).toHistory.activeStage v)
                ((K k).toHistory.activeStage_mono hav)
                ((K k).toHistory.activeStage_mono (hvs.trans (hsT k)))) z ≤
            riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (σ k))
                (σ k))
                ((seedTrace k).point ((K k).toHistory.activeStage (σ k))
                  ((K k).toHistory.activeStage_mono (has k))
                  ((K k).toHistory.activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (Λ k / Real.sqrt (R k)) →
          4 * R k ≤ metricScalarAt ((K k).toHistory.stageMetric
            ((K k).toHistory.activeStage v) v) z →
          (K k).toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z) →
      ∀ (Bad : ∀ k, ((K k).toHistory.stage (i k).castSucc).Carrier → ℝ → Prop),
      (∀ k, ∃ (pm : ((K k).toHistory.stage (i k).castSucc).Carrier)
          (wp : ((K k).toHistory.stage (i k).succ).Carrier),
          HEq (y k) wp ∧ ((K k).toHistory.event (i k)).RegularCrossing pm wp ∧
          ∃ᶠ t in 𝓝[<] (K k).time (i k).succ, Bad k pm t) →
      ∃ (pm : ∀ k, ((K k).toHistory.stage (i k).castSucc).Carrier)
        (t : ∀ k, Icc (0 : ℝ) (K k).toHistory.horizon)
        (y' : ∀ k, ((K k).toHistory.stageAt (t k)).Carrier)
        (hat : ∀ k, aSeed k ≤ t k) (hts : ∀ k, t k ≤ σ k),
        (∀ k, Bad k (pm k) (t k)) ∧ (∀ k, HEq (y' k) (pm k)) ∧
        (∀ k, (σ k : ℝ) - t k ≤ 1 / R k) ∧
        ∀ k, ∀ (v : Icc (0 : ℝ) (K k).toHistory.horizon) (hav : aSeed k ≤ v) (hvt : v ≤ t k),
          (t k : ℝ) - (Λ k - 2) ^ 2 / R k ≤ (v : ℝ) →
          ∀ z : ((K k).toHistory.stageAt v).Carrier,
            riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage v) v)
                ((seedTrace k).point ((K k).toHistory.activeStage v)
                  ((K k).toHistory.activeStage_mono hav)
                  ((K k).toHistory.activeStage_mono (hvt.trans ((hts k).trans (hsT k))))) z ≤
              riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (t k))
                  (t k))
                  ((seedTrace k).point ((K k).toHistory.activeStage (t k))
                    ((K k).toHistory.activeStage_mono (hat k))
                    ((K k).toHistory.activeStage_mono ((hts k).trans (hsT k)))) (y' k) +
                ENNReal.ofReal ((Λ k - 2) / Real.sqrt (R k)) →
            4 * R k ≤ metricScalarAt ((K k).toHistory.stageMetric
              ((K k).toHistory.activeStage v) v) z →
            (K k).toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  obtain ⟨ε₀, hε₀, hR4⟩ := hcomp_R4_eventually.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro eps C1' C2' Ctime' K i q rec Tn aSeed σ haT hsT has p seedTrace y R Λ hR hΛ hasl hσ hf hl
    hOld hcan hacc hm hDm hseed hysc hgood Bad hbad
  choose pm wp hwp hcr hfreq using hbad
  have hgoodset : ∀ k, ∀ᶠ t' in 𝓝[<] (K k).time (i k).succ,
      (∀ (tt : Icc (0 : ℝ) (K k).toHistory.horizon), (tt : ℝ) = t' →
        ∀ (hat : aSeed k ≤ tt) (hts : tt ≤ σ k) (yy : ((K k).toHistory.stageAt tt).Carrier),
        HEq yy (pm k) →
        riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage tt) tt)
            ((seedTrace k).point ((K k).toHistory.activeStage tt)
              ((K k).toHistory.activeStage_mono hat)
              ((K k).toHistory.activeStage_mono (hts.trans (hsT k)))) yy ≤
          riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (σ k))
              (σ k))
              ((seedTrace k).point ((K k).toHistory.activeStage (σ k))
                ((K k).toHistory.activeStage_mono (has k))
                ((K k).toHistory.activeStage_mono (hsT k))) (y k) +
            ENNReal.ofReal (1 / Real.sqrt (R k))) ∧
      ((σ k : ℝ) - t' ≤ 1 / R k ∧ t' < σ k) ∧ (aSeed k : ℝ) < t' ∧
      (K k).time (i k).castSucc < t' := by
    intro k
    have hδ : 0 < 1 / Real.sqrt (R k) := by
      have := Real.sqrt_pos.mpr (hR k)
      positivity
    have h1 := hR4 (K k) (i k) (rec k) (haT k) (seedTrace k) (hf k) (hl k) (hOld k) (hcan k)
      (hacc k) (hm k) (hDm k) (hcr k) (hseed k) (hysc k (wp k) (hwp k)) hδ (σ k) (hσ k) (hsT k)
      (has k) (y k) (hwp k)
    have h2 := DifferentialGeometry.Analysis.eventually_sub_le_inv_nhdsWithin_Iio (s := (σ k : ℝ)) (hR k)
    rw [hσ k] at h2
    have h3 : ∀ᶠ t' in 𝓝[<] (K k).time (i k).succ, (aSeed k : ℝ) < t' :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (show (aSeed k : ℝ) < (K k).time (i k).succ from
        (hσ k) ▸ hasl k)) fun t' ht' => ht'.1
    have h4 : ∀ᶠ t' in 𝓝[<] (K k).time (i k).succ, (K k).time (i k).castSucc < t' :=
      Filter.mem_of_superset
        (Ioo_mem_nhdsLT ((K k).time_strictMono (Fin.castSucc_lt_succ (i := i k))))
        fun t' ht' => ht'.1
    filter_upwards [h1, h2, h3, h4] with t' a b c d
    refine ⟨a, ?_, c, d⟩
    rw [hσ k]
    exact b
  obtain ⟨t', ht'⟩ := DifferentialGeometry.Analysis.exists_seq_of_frequently_and_eventually_nhdsWithin_Iio hfreq hgoodset
  have hmem : ∀ k, t' k ∈ Ioo ((K k).time (i k).castSucc) ((K k).time (i k).succ) := fun k =>
    ⟨(ht' k).2.2.2.2, by rw [← hσ k]; exact (ht' k).2.2.1.2⟩
  let t : ∀ k, Icc (0 : ℝ) (K k).toHistory.horizon := fun k =>
    ⟨t' k, mem_Icc_of_mem_slab (K k) (i k) (hmem k)⟩
  have hact : ∀ k, (K k).toHistory.activeStage (t k) = (i k).castSucc := fun k =>
    Surgery.Topology.RetainedCoreHistory.activeStage_eq_castSucc_of_mem (H := K k) (i k) (t k) (hmem k)
  choose y' hy' using fun k => EventData.ObservedHistory.exists_heq_stageAt (K k).toHistory (hact k)
    (pm k)
  have hat : ∀ k, aSeed k ≤ t k := fun k => (ht' k).2.2.2.1.le
  have hts : ∀ k, t k ≤ σ k := fun k => (ht' k).2.2.1.2.le
  have hclose : ∀ k, (σ k : ℝ) - t k ≤ 1 / R k := fun k => (ht' k).2.2.1.1
  have hcomp := fun k => (ht' k).2.1 (t k) rfl (hat k) (hts k) (y' k) (hy' k)
  refine ⟨pm, t, y', hat, hts, fun k => (ht' k).1, hy', hclose, ?_⟩
  exact EventData.ObservedHistory.hgood_center_transport_seq (fun k => (K k).toHistory) Tn aSeed σ t
    haT hsT has hat hts p seedTrace y y' hR hΛ hclose hgood hcomp

end DifferentialGeometry.RicciFlow.LongTime

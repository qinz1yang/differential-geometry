module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkErrCast
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VectorThresholdBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Hreg
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.IcoDatum

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem himprove_of_regular (K : ObservedHistory.{u}) (j0 : Fin (K.eventCount + 1)) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X) {η t : ℝ} (ht0 : 0 < t) (h2t : 2 * t ≤ K.horizon)
    (hj0t : j0 ≤ actS K t) (h0 : WeakAt K j0 J B (η / 2) t)
    (hreg : ∀ s ∈ Icc t (2 * t), K.time (actS K s) < s →
      (∀ r ∈ Icc t s, WeakAt K j0 J B η r) → WeakAt K j0 J B (η / 2) s)
    (hevS : ∀ i : Fin K.eventCount, j0 ≤ i.castSucc → ∀ t'' : ℝ, t < t'' → t'' < K.time i.succ →
      K.time i.succ ≤ 2 * t → (∀ r ∈ Ico t'' (K.time i.succ), WeakAt K j0 J B (η / 2) r) →
      WeakAt K j0 J B (η / 2) (K.time i.succ)) :
    ∀ s ∈ Icc t (2 * t), (∀ r ∈ Icc t s, WeakAt K j0 J B η r) →
      WeakAt K j0 J B (η / 2) s := by
  intro s hs hW
  have hs0 : s ∈ Icc (0 : ℝ) K.horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht' : t ∈ Icc (0 : ℝ) K.horizon := ⟨ht0.le, by linarith⟩
  rcases hs.1.eq_or_lt with hst | hst
  · rw [← hst]; exact h0
  rcases (actS_time_le K hs0).eq_or_lt with hev | hregular
  · obtain ⟨i, hi⟩ := exists_succ_of_time_actS K (by linarith [hs.1]) hev
    have hsi : K.time i.succ = s := by rw [← hi]; exact hev
    have hj0i : j0 ≤ i.castSucc := by
      by_contra hnot
      have h1 : i.succ ≤ j0 := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hnot)
      have h2 := (K.time_strictMono.monotone (h1.trans hj0t)).trans (actS_time_le K ht')
      linarith [hs.1]
    have hlt : K.time i.castSucc < K.time i.succ := K.time_strictMono i.castSucc_lt_succ
    set a' := max t (K.time i.castSucc) with ha'
    have ha's : a' < s := by rw [← hsi]; exact max_lt (by linarith) hlt
    set t'' := (a' + s) / 2 with ht''
    have ht''a : a' < t'' := by rw [ht'']; linarith
    have ht''s : t'' < s := by rw [ht'']; linarith
    have htt'' : t < t'' := lt_of_le_of_lt (le_max_left _ _) ht''a
    refine hsi ▸ hevS i hj0i t'' htt'' (hsi ▸ ht''s) (hsi ▸ hs.2) (fun r hr => ?_)
    have hrs : r < s := by rw [← hsi]; exact hr.2
    have hrI : r ∈ Icc t (2 * t) := ⟨by linarith [hr.1], by linarith [hs.2]⟩
    have hact : actS K r = i.castSucc :=
      actS_eq_castSucc K i ⟨(le_max_right t _).trans (ht''a.le.trans hr.1), by rw [hsi]; exact hrs⟩
    refine hreg r hrI ?_ (fun r' hr' => hW r' ⟨hr'.1, hr'.2.trans hrs.le⟩)
    rw [hact]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) ht''a) hr.1
  · exact hreg s hs hregular hW

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hico {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (H : FiniteVolumeHyperbolicModel.{u}) (R ε η₀ : ℝ) (hR : 0 < R) (hε : 0 < ε) (hη₀ : 0 < η₀) :
    ∃ δ' T : ℝ, 0 < δ' ∧ 0 < T ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
      (U : TopologicalSpace.Opens H.Carrier)
      (f : H.Carrier → (postStage F.observation t).Carrier),
      riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
      (∀ j : ℕ, j ≤ 2 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
      ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
        (ordered : first ≤ last) (a b : ℝ) (_ : a ≤ t) (_ : 2 * t < b)
        (_ : b ≤ (F.tower.history n).horizon)
        (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
          first ≤ (F.tower.history n).toHistory.activeStage r ∧
            (F.tower.history n).toHistory.activeStage r ≤ last)
        (φ : H.Carrier →
          (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (2 * R)) ∧
        (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
          (r : ℝ) = t → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
              (φ p)) (f p)) ∧
        (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
          (r : ℝ) ∈ Icc t (2 * t) →
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
            Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
              ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
              (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                (φ q)) 0 p < ε) ∧
        (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
          (r : ℝ) ∈ Icc t (2 * t) →
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
            ∀ V : TangentSpace ThreeModel
                ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                  ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                  (φ p)),
              |2 * (r : ℝ) * ricciTensor ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r)
                  ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ p)) V V +
                ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r).inner
                  ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ p)) V V| ≤
                η₀ * ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r).inner
                  ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ p)) V V) ∧
        ((F.tower.history n).toHistory.time first = t →
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
            metricScalarAt ((F.tower.history n).toHistory.initialMetric first)
              ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered first le_rfl
                ordered (φ p)) ≤ 0) := by
  have hε₁ : 0 < min ε 1 := lt_min hε one_pos
  have hε₁1 : min ε 1 ≤ 1 := min_le_right _ _
  have hε₁ε : min ε 1 ≤ ε := min_le_left _ _
  have hη : 0 < min (min η₀ (1 / 2)) (min ε 1 / 10) :=
    lt_min (lt_min hη₀ (by norm_num)) (by positivity)
  have hηη₀ : min (min η₀ (1 / 2)) (min ε 1 / 10) ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη12 : min (min η₀ (1 / 2)) (min ε 1 / 10) ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : min (min η₀ (1 / 2)) (min ε 1 / 10) ≤ min ε 1 / 10 := min_le_right _ _
  generalize min (min η₀ (1 / 2)) (min ε 1 / 10) = η at hη hηη₀ hη12 hηε
  generalize min ε 1 = ε₁ at hε₁ hε₁1 hε₁ε hηε
  have hδp : 0 < min (1 / 2 : ℝ) (η / 5764) := lt_min (by norm_num) (by positivity)
  have hδh : min (1 / 2 : ℝ) (η / 5764) ≤ 1 / 2 := min_le_left _ _
  have hδη : min (1 / 2 : ℝ) (η / 5764) ≤ η / 5764 := min_le_right _ _
  generalize min (1 / 2 : ℝ) (η / 5764) = δ' at hδp hδh hδη
  have ha₀ : 0 < min (R / 8) (1 / 14 : ℝ) := lt_min (by positivity) (by norm_num)
  have ha₀R : min (R / 8) (1 / 14 : ℝ) ≤ R / 8 := min_le_left _ _
  have ha₀14 : min (R / 8) (1 / 14 : ℝ) ≤ 1 / 14 := min_le_right _ _
  generalize min (R / 8) (1 / 14 : ℝ) = a₀ at ha₀ ha₀R ha₀14
  have ha₀1 : 189 * a₀ ^ 2 ≤ 1 := by nlinarith
  obtain ⟨v, hv0, hv⟩ := exists_v H ha₀
  obtain ⟨T₁, hT₁, hevS⟩ := LongTime.hevS Hp hdec
  obtain ⟨T', hK⟩ := uniformVectorThreshold_on_surgeryHistory Hp hdec hneg hLTF03 a₀ v (4 * R) (η / 2) ha₀ hv0
    (by positivity) (by positivity)
  refine ⟨δ', max (max T₁ T') 1, hδp, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro t ht0 htT U f hU hf hemb hck
  have hT₁t : T₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans htT
  have hT't : T' ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans htT
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * t < (n : ℝ) := ⟨⌈2 * t⌉₊ + 1, by
    have := Nat.le_ceil (2 * t); push_cast; linarith⟩
  refine ⟨n, ?_⟩
  have hhor : (F.tower.history n).toHistory.horizon = (n : ℝ) := F.observation.horizon_eq n
  set K := (F.tower.history n).toHistory with hKdef
  have h2t : 2 * t < K.horizon := by rw [hhor]; exact hn
  have h2t' : 2 * t ≤ K.horizon := h2t.le
  let τ0 : Icc (0 : ℝ) K.horizon := ⟨t, ht0.le, by rw [hhor]; linarith⟩
  set j0 := K.activeStage τ0 with hj0def
  have hact : actS K t = j0 := actS_eq_activeStage K τ0
  have hP : postStage F.observation t = K.stage j0 := postStage_eq_stage_active F.observation n τ0
  have hm : HEq (postMetric F.observation t) (K.stageMetric j0 t) :=
    postMetric_heq_stageMetric F.observation n τ0
  obtain ⟨hJ, hJinj, hJo, hJp, hBne⟩ := jb_facts H hP f U hR hU hf hemb
  set J : H.Carrier → (K.stage j0).Carrier :=
    fun p => cast (congrArg OrientedThreeStage.Carrier hP) (f p) with hJdef
  have hck0 : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (K.stageMetric j0 t) t⁻¹ J 0 p < δ' := by
    intro p hp
    have e := metricPullbackError_cast_stage H hP (postMetric F.observation t) (K.stageMetric j0 t) hm t⁻¹ f 0 p
    rw [e]
    exact hck 0 (by norm_num) p hp
  have h0 : WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) (η / 2) t :=
    ⟨survAt_start K j0 J _ hact,
      h0_defect_of_post F.observation H K j0 ht0 hact hP hm f U hf hemb _ hU (η := η / 2) (by linarith)
        (by linarith) hck⟩
  have hj0t : j0 ≤ actS K t := hact.symm.le
  have hopen := LongTime.hopen K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) hη ht0 h2t'
  have hevS' := fun (i : Fin K.eventCount) (hi : j0 ≤ i.castSucc) (t'' : ℝ) (h1 : t < t'')
    (h2 : t'' < K.time i.succ) (h3 : K.time i.succ ≤ 2 * t)
    (h4 : ∀ r ∈ Ico t'' (K.time i.succ),
      WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) (η / 2) r) =>
    hevS n j0 J _ hJo hJp hBne (η := η) (t := t) (by linarith) hT₁t i hi t'' h1 h2 h3 h4
  have hev : ∀ i : Fin K.eventCount, t < K.time i.succ → K.time i.succ ≤ 2 * t → j0 ≤ i.castSucc →
      (∀ r ∈ Ico t (K.time i.succ),
        WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) η r) →
      WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) η (K.time i.succ) := by
    intro i h1 h2 hi hW
    have e : 2 * η / 2 = η := by ring
    have := hevS n j0 J _ hJo hJp hBne (η := 2 * η) (t := t) (by linarith) hT₁t i hi
      ((t + K.time i.succ) / 2) (by linarith) (by linarith) h2 (fun r hr => by
        rw [e]; exact hW r ⟨by linarith [hr.1], hr.2⟩)
    rw [e] at this
    exact this
  have hreg := LongTime.hreg H K j0 J (R := R) (η := η) (t := t) (a₀ := a₀) (v := v) (T' := T') hR
    (by linarith) ht0 h2t' hact ha₀ ha₀R ha₀1 hv hJ hJinj
    (fun p hp => lt_of_lt_of_le (hck0 p hp) (by linarith)) hT't (hK n)
  have himprove := himprove_of_regular K j0 J _ ht0 h2t' hj0t h0 hreg hevS'
  have hboot := weak_bootstrap K j0 J _ hη.le ht0 h2t' hj0t h0 hev hopen himprove
  obtain ⟨last, ordered, a, b, hat, htb, hb, stages, φ, hφ, hφJ, hCK, hDEF, hNEG⟩ :=
    ico_datum (R := R) (η₀ := η₀) (ε := ε) (δ' := δ') H K j0 J ht0 h2t hact hη.le (by linarith) (by linarith) hε₁ hε₁1 hε₁ε
      (by linarith) hδp.le (by linarith) hBne hJ hck0 hboot
  refine ⟨j0, last, ordered, a, b, hat, htb, hb, stages, φ, hφ, ?_, hCK, hDEF, hNEG⟩
  intro r hr hrt p hp
  have hr' : r = τ0 := Subtype.ext hrt
  subst hr'
  exact heq_of_eq_cast _ (hφJ p hp)

end DifferentialGeometry.RicciFlow.LongTime

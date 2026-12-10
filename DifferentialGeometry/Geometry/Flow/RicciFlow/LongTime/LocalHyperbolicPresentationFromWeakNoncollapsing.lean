module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BridgeIoo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Weak
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
public import DifferentialGeometry.Geometry.Hyperbolic.CkError

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Hyperbolic
   DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem defect_pt_eq {A : ThreeManifold.EventData.OrientedThreeStage.{u}} (g : A.Metric) {x y : A.Carrier} (h : x = y)
    (c η : ℝ)
    (hx : ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |2 * c * ricciTensor g x V V + g.inner x V V| ≤ η * g.inner x V V) :
    ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      |2 * c * ricciTensor g y V V + g.inner y V V| ≤ η * g.inner y V V := by
  subst h
  exact hx

theorem ioo_of_ico {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (K : EventData.ObservedHistory.{u}) {pp : CutoffParameters}
    (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K i pp) {t : ℝ}
    (hscale : ∀ i : Fin K.eventCount, K.time i.succ = t →
      ∀ (b : (K.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
        ((records i).static b).neck.scale / 2 ≤
          metricScalarAt ((records i).static b).witness.metric
            (((records i).static b).witness.cap z))
    (hrc : ∀ i : Fin K.eventCount, K.time i.succ = t →
      pp.recenterConstant * pp.delta (K.time i.succ) ≤ 1 / 2)
    (B : Set X) (hB : B.Nonempty) (ht0 : 0 ≤ t) {first last : Fin (K.eventCount + 1)}
    {ordered : first ≤ last} {a b : ℝ} (hat : a ≤ t) (h2tb : 2 * t < b) (hb : b ≤ K.horizon)
    (stages : ∀ r : Icc (0 : ℝ) K.horizon, (r : ℝ) ∈ Ico a b →
      first ≤ K.activeStage r ∧ K.activeStage r ≤ last)
    (φ : X → K.backwardSurvivorDomain first last ordered)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ B)
    (hneg : K.time first = t → ∀ p ∈ B,
      metricScalarAt (K.initialMetric first)
        (K.backwardSurvivorMap first last ordered first le_rfl ordered (φ p)) ≤ 0) :
    ∃ (first' last' : Fin (K.eventCount + 1)) (ordered' : first' ≤ last') (a' : ℝ) (_ : a' < t)
      (stages' : ∀ r : Icc (0 : ℝ) K.horizon, (r : ℝ) ∈ Ioo a' b →
        first' ≤ K.activeStage r ∧ K.activeStage r ≤ last')
      (φ' : X → K.backwardSurvivorDomain first' last' ordered'),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ' B ∧
      ∀ (r : Icc (0 : ℝ) K.horizon) (hr : (r : ℝ) ∈ Ioo a' b) (hr0 : (r : ℝ) ∈ Ico a b),
        (r : ℝ) ∈ Icc t (2 * t) → ∀ p ∈ B,
          K.backwardSurvivorMap first' last' ordered' (K.activeStage r) (stages' r hr).1
            (stages' r hr).2 (φ' p) =
          K.backwardSurvivorMap first last ordered (K.activeStage r) (stages r hr0).1
            (stages r hr0).2 (φ p) := by
  have hmem : ∀ r : Icc (0 : ℝ) K.horizon, (r : ℝ) ∈ Icc t (2 * t) → (r : ℝ) ∈ Ico a b :=
    fun r hr => ⟨hat.trans hr.1, by linarith [hr.2]⟩
  obtain ⟨first', last', ordered', a', ha', -, -, stages', φ', hφ', hheq'⟩ :=
    hlift_Ioo_core K records hscale hrc B hB (α := fun r => (K.stage (K.activeStage r)).Carrier)
      (Icc t (2 * t))
      (fun r hrs q => K.backwardSurvivorMap first last ordered (K.activeStage r)
        (stages r (hmem r hrs)).1 (stages r (hmem r hrs)).2 (φ q))
      ht0 hat (fun r hr => hat.trans hr.1) (by linarith) hb stages φ hφ
      (fun r hr hrs p hp => HEq.rfl) hneg
  exact ⟨first', last', ordered', a', ha', stages', φ', hφ', fun r hr hr0 hrI p hp =>
    eq_of_heq (hheq' r hr hrI p hp)⟩

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_local_hyperbolic_presentation_of_weak_noncollapsing {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε η₀ : ℝ), 0 < R → 0 < ε → 0 < η₀ →
      ∃ δ' T : ℝ, 0 < δ' ∧ 0 < T ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
        (U : TopologicalSpace.Opens H.Carrier)
        (f : H.Carrier → (postStage F.observation t).Carrier),
        riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
        (∀ j : ℕ, j ≤ 2 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
        ∀ s ∈ Icc t (2 * t),
          ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
            (ordered : first ≤ last) (a b : ℝ) (_ : a < t) (_ : s < b)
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
            ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
                ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel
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
                        (φ p)) V V := by
  have hsc := (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose_spec.2 Hp hprof
  intro H R ε η₀ hR hε hη₀
  obtain ⟨δ', T0, hδ', hT0, hmain⟩ := hico Hp hdec hneg hLTF03 H R ε η₀ hR hε hη₀
  obtain ⟨Trc, hTrc⟩ := DifferentialGeometry.RicciFlow.LongTime.hrc_of_decay Hp hdec
  refine ⟨δ', max T0 Trc, hδ', lt_of_lt_of_le hT0 (le_max_left _ _), ?_⟩
  intro t ht0 htT U f hU hf hemb hck s hs
  have hBopen : IsOpen (riemannianBallOf H.metric H.basepoint (2 * R)) :=
    Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (2 * R)
  have hBne : (riemannianBallOf H.metric H.basepoint (2 * R)).Nonempty := by
    refine ⟨H.basepoint, ?_⟩
    change riemannianEDistOf H.metric H.basepoint H.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos two_pos hR)
  obtain ⟨n, first, last, ordered, a, b, hat, htb, hb, stages, φ, hφ, hHEq, hCK, hDEF, hNEG⟩ :=
    hmain t ht0 ((le_max_left _ _).trans htT) U f hU hf hemb hck
  obtain ⟨first', last', ordered', a', ha', stages', φ', hφ', hEq⟩ :=
    ioo_of_ico (F.tower.history n).toHistory (Hp.records n) (fun i _ b z => hsc n i b z)
      (fun i hi => hTrc n i (by rw [hi]; exact (le_max_right _ _).trans htT))
      (riemannianBallOf H.metric H.basepoint (2 * R)) hBne ht0.le hat htb hb stages φ hφ hNEG
  have hmem : ∀ r : ℝ, r ∈ Ico ((a' + t) / 2) b → r ∈ Ioo a' b :=
    fun r hr => ⟨by linarith [hr.1], hr.2⟩
  have hr0 : ∀ r : ℝ, r ∈ Icc t (2 * t) → r ∈ Ico a b :=
    fun r hr => ⟨hat.trans hr.1, by linarith [hr.2]⟩
  refine ⟨n, first', last', ordered', (a' + t) / 2, b, by linarith, by linarith [hs.2], hb,
    fun r hr => stages' r (hmem r hr), φ', hφ', ?_, ?_, ?_⟩
  · intro r hr hrt p hp
    have hrI : (r : ℝ) ∈ Icc t (2 * t) := ⟨hrt.ge, by linarith [hrt]⟩
    exact (heq_of_eq (hEq r (hmem r hr) (hr0 r hrI) hrI p hp)).trans (hHEq r (hr0 r hrI) hrt p hp)
  · intro r hr hrI p hp
    have hfe : ∀ q ∈ riemannianBallOf H.metric H.basepoint (2 * R),
        _ = _ := fun q hq => hEq r (hmem r hr) (hr0 r hrI) hrI q hq
    exact (ckErr_congr_open H _ _ _ ⟨_, hBopen⟩ hfe r⁻¹ 0 p hp).trans_lt
      (hCK r (hr0 r hrI) hrI p hp)
  · intro r hr hrI p hp V
    exact defect_pt_eq _ (hEq r (hmem r hr) (hr0 r hrI) hrI p hp).symm _ _
      (hDEF r (hr0 r hrI) hrI p hp) V

end DifferentialGeometry.RicciFlow.LongTime

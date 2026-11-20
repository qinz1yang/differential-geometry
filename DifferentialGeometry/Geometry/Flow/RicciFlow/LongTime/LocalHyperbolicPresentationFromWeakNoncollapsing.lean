module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.IooBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Weak
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
public import DifferentialGeometry.Geometry.Hyperbolic.CkError

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_local_hyperbolic_presentation_of_weak_noncollapsing {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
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

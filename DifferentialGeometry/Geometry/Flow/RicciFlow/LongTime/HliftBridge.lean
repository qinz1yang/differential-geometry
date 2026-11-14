module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BridgeIooF
public import DifferentialGeometry.Analysis.Calculus.TimeSmoothingTheta
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroLowPoint

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem hlift0_of_Ico {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (H : FiniteVolumeHyperbolicModel.{u}) {T : ℝ} (hT : 0 < T) (ρ : ℕ → ℝ) (hρpos : ∀ j, 0 < ρ j)
    (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      H.Carrier → (postStage F.observation t).Carrier)
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount),
      ∀ (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
        ((Hp.records n i).static b).neck.scale / 2 ≤
          metricScalarAt ((Hp.records n i).static b).witness.metric
            (((Hp.records n i).static b).witness.cap z))
    (hrc : ∀ n (i : Fin (F.tower.history n).eventCount),
      T ≤ (F.tower.history n).toHistory.time i.succ →
      Hp.parameters.recenterConstant *
        Hp.parameters.delta ((F.tower.history n).toHistory.time i.succ) ≤ 1 / 2)
    (hneg : ∀ j (t : ℝ) (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        metricScalarAt (postMetric F.observation t) (f j t ht p) ≤ 0)
    (hlift0Ico : ∀ j (s : ℝ), s ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
      (ordered : first ≤ last) (a b : ℝ) (_ : a ≤ dyadicTime T j) (_ : a ≤ s) (_ : s < b)
      (_ : b ≤ (F.tower.history n).horizon)
      (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
        first ≤ (F.tower.history n).toHistory.activeStage r ∧
          (F.tower.history n).toHistory.activeStage r ≤ last)
      (φ : H.Carrier → (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
      ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b)
        (hrW : (r : ℝ) ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
          ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 (φ p))
          (f j r hrW p)) :
    ∀ j (s : ℝ), s ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
      (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
      (_ : b ≤ (F.tower.history n).horizon)
      (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
        first ≤ (F.tower.history n).toHistory.activeStage r ∧
          (F.tower.history n).toHistory.activeStage r ≤ last)
      (φ : H.Carrier → (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
      ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b)
        (hrW : (r : ℝ) ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
          ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 (φ p))
          (f j r hrW p) := by
  intro j s hs
  have hTj : T ≤ dyadicTime T j := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    change T ≤ 2 ^ j * T
    nlinarith
  have hTs : T ≤ s := hTj.trans hs.1
  obtain ⟨n, first, last, ordered, a, b, hat0, hat, htb, hb, stages, φ, hφ, hheq⟩ := hlift0Ico j s hs
  exact hlift_Ioo_of_Ico Hp (riemannianBallOf H.metric H.basepoint (4 * ρ j))
    ⟨H.basepoint, DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self H.metric H.basepoint (by linarith [hρpos j])⟩
    (Icc (dyadicTime T j) (dyadicTime T (j + 1))) (fun r hr => f j r hr) s hs
    (hT.le.trans hTs) (fun n i _ => hscale n i)
    (fun n i htime => hrc n i (htime ▸ hTs)) (hneg j s hs)
    ⟨n, first, last, ordered, a, b, hat, fun r hr _ => hat0.trans hr.1, htb, hb, stages, φ, hφ, hheq⟩

end DifferentialGeometry.RicciFlow.LongTime

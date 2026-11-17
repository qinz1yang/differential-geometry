module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricWindow
public import DifferentialGeometry.Geometry.Hyperbolic.ScaledMetricError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem isOpen_riemannianBallOf (H : FiniteVolumeHyperbolicModel.{u}) (r : ℝ) :
    IsOpen (riemannianBallOf H.metric H.basepoint r) :=
  isOpen_lt (by
    unfold riemannianEDistOf
    exact Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const

theorem hmetric_pt {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) (n : ℕ)
    (first last : Fin ((F.tower.history n).eventCount + 1)) (ordered : first ≤ last)
    (t : Icc (0 : ℝ) (F.tower.history n).horizon) (ht0 : 0 < (t : ℝ))
    (st : first ≤ (F.tower.history n).toHistory.activeStage t ∧
        (F.tower.history n).toHistory.activeStage t ≤ last)
    (A : Set H.Carrier) (hA : IsOpen A)
    (φ : H.Carrier → (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered)
    (w : H.Carrier → (postStage F.observation t).Carrier)
    (hraw : ∀ p ∈ A, HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
        ((F.tower.history n).toHistory.activeStage t) st.1 st.2 (φ p)) (w p))
    (hck : ∀ p ∈ A, Geometry.Hyperbolic.ckErr H (postMetric F.observation t) (t : ℝ)⁻¹ w 0 p < 1) :
    ∀ p ∈ A, ∀ v : TangentSpace (𝓡 3) p,
        let history := (F.tower.history n).toHistory;
        let ψ := history.backwardSurvivorMap first last ordered (history.activeStage t)
          st.1 st.2 ∘ φ;
        (history.stageMetric (history.activeStage t) t).inner (ψ p)
          (mfderiv (𝓡 3) (𝓡 3) ψ p v) (mfderiv (𝓡 3) (𝓡 3) ψ p v) ≤
            4 * (t : ℝ) * H.metric.inner p v v := by
  intro p hp v
  have hτn : (t : ℝ) ≤ ((n : ℕ) : ℝ) := by
    have := F.tower.horizon_eq n
    exact this ▸ t.2.2
  have hpd := postData_eq_history F.observation n t t.2.1 hτn
    ((F.tower.history n).toHistory.activeStage t) rfl
  have hf : ∀ q ∈ A, ∀ u : TangentSpace (𝓡 3) q,
      (t : ℝ)⁻¹ * (postMetric F.observation t).inner (w q) (mfderiv (𝓡 3) (𝓡 3) w q u)
        (mfderiv (𝓡 3) (𝓡 3) w q u) ≤ 2 * H.metric.inner q u u := by
    intro q hq u
    have := pullback_inner_le_of_ckErr H (postMetric F.observation t) (t : ℝ)⁻¹ w q
      (hck q hq) u
    simpa [one_add_one_eq_two] using this
  exact physical_metric_of_heq H hpd.1.symm _ _ hpd.2.symm _ w A hA hraw ht0 hf p hp v

end DifferentialGeometry.RicciFlow.LongTime

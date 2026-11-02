import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfile
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionShiWholeBallApplications
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def sliceTop (s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation) : Icc (0 : ℝ) s.history.horizon :=
  ⟨s.time, s.positive.le, le_rfl⟩

theorem wholeBall_of_traced (s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation)
    (j : Fin (s.history.eventCount + 1)) (hj : s.history.activeStage (sliceTop s) = j)
    (p : (s.history.stage j).Carrier) {τ r C : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hC : 0 < C)
    (htr : ∀ p' : (s.history.stageAt (sliceTop s)).Carrier, HEq p' p →
      s.history.isTracedRegion (sliceTop s) p' (2 * r) (τ * r ^ 2) (C / r ^ 2)) (m : ℕ) :
    ∀ q ∈ riemannianBallOf (s.history.stageMetric j s.time) p r,
      curvatureDerivativeNorm (s.history.stageMetric j s.time) m q ≤
        (shiLocalUniformBound 3 m (C * τ / 2)
            (Real.sqrt C / (8 * Real.exp ((3 : ℝ) ^ 2 * (C * τ / 2)))) *
          C / Real.sqrt (τ / 2) ^ m) * (r ^ (m + 2))⁻¹ := by
  subst hj
  have h := FILL910.curvatureDerivativeNorm_le_whole_ball_of_isTracedRegion s.history
    (sliceTop s) p hτ hr hC (htr p HEq.rfl) m
  intro q hq
  have := h q hq
  rw [div_eq_mul_inv] at this
  exact this

theorem macroWholeBall_of_bufferedTrace (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2)) :
    MacroWholeBall Hp := by
  intro w hw
  obtain ⟨T, Λ, b, τ, C, hT, hΛ, hb, hτ, hC, -, hW⟩ := hW2 w hw
  refine ⟨Λ, b, T, fun k => shiLocalUniformBound 3 k (C * τ / 2)
    (Real.sqrt C / (8 * Real.exp ((3 : ℝ) ^ 2 * (C * τ / 2)))) * C / Real.sqrt (τ / 2) ^ k,
    hΛ, hb, ?_⟩
  intro s hs p ρ hρ hρb hrec _ hsec hvol k
  have hgen : ∀ (j : Fin (s.history.eventCount + 1))
      (hj : s.history.activeStage (sliceTop s) = j) (p : (s.history.stage j).Carrier),
      (∀ q ∈ riemannianBallOf (s.history.stageMetric j s.time) p ρ,
        SectionalBoundedBelowAt (s.history.stageMetric j s.time) q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume (s.history.stageMetric j s.time) p ρ →
      ∀ q ∈ riemannianBallOf (s.history.stageMetric j s.time) p ρ,
        curvatureDerivativeNorm (s.history.stageMetric j s.time) k q ≤
          (shiLocalUniformBound 3 k (C * τ / 2)
            (Real.sqrt C / (8 * Real.exp ((3 : ℝ) ^ 2 * (C * τ / 2)))) * C /
              Real.sqrt (τ / 2) ^ k) * (ρ ^ (k + 2))⁻¹ := by
    intro j hj
    subst hj
    intro p hsec hvol
    have htr := hW s hs p ρ hρ hρb hsec hvol
      hrec
    exact wholeBall_of_traced s _ rfl p hτ hρ hC (fun p' hp' => by cases hp'; exact htr) k
  exact hgen (Fin.last _) s.history.activeStage_at_horizon p hsec hvol

end DifferentialGeometry.RicciFlow.LongTime

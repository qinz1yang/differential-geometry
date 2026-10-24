import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroWholeBallShi
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroLowPoint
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

def MicroWholeBallK (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (K : ℕ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∃ (b T : ℝ) (A : ℕ → ℝ), 0 < b ∧
    ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ b * Real.sqrt s.time →
      (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
        (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
        ρ < Λ * (Hp.records n i).nominalRadius h) →
      (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
      (∀ q ∈ riemannianBallOf s.metric p ρ,
        SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume s.metric p ρ →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.metric p ρ,
        curvatureDerivativeNorm s.metric k q ≤ A k * (ρ ^ (k + 2))⁻¹

theorem microWholeBallK_of_pointwise (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hpt : ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ K : ℕ, ∃ (b T a τ C : ℝ) (B : ℕ → ℝ),
      0 < b ∧ 0 < a ∧ 0 < τ ∧ 0 < C ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ b * Real.sqrt s.time →
        (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
          ρ < Λ * (Hp.records n i).nominalRadius h) →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume s.metric p ρ →
        ∀ q ∈ riemannianBallOf s.metric p ρ,
          (∀ q' : (s.history.stageAt (sliceTop s)).Carrier, HEq q' q →
            s.history.isTracedRegion (sliceTop s) q' (2 * (a * ρ)) (τ * (a * ρ) ^ 2)
              (C / (a * ρ) ^ 2)) ∨
          ∀ k : ℕ, k ≤ K → curvatureDerivativeNorm s.metric k q ≤ B k * (ρ ^ (k + 2))⁻¹) :
    ∀ K : ℕ, MicroWholeBallK Hp K := by
  intro K
  unfold MicroWholeBallK
  intro w hw Λ hΛ
  obtain ⟨b, T, a, τ, C, B, hb, ha, hτ, hC, hpt⟩ := hpt w hw Λ hΛ K
  refine ⟨b, T, fun k => max (shiTracedConst τ C k * (a ^ (k + 2))⁻¹) (B k), hb, ?_⟩
  intro s hs p ρ hρ hρb hmic hneg hsec hvol k hk q hq
  have hpos : (0 : ℝ) ≤ (ρ ^ (k + 2))⁻¹ := inv_nonneg.mpr (pow_nonneg hρ.le _)
  rcases hpt s hs p ρ hρ hρb hmic hneg hsec hvol q hq with htr | hcap
  · have haρ : 0 < a * ρ := mul_pos ha hρ
    have hqq : q ∈ riemannianBallOf s.metric q (a * ρ) :=
      DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self s.metric q haρ
    have h := wholeBall_of_traced s (Fin.last _) s.history.activeStage_at_horizon q hτ haρ hC
      htr k q hqq
    calc curvatureDerivativeNorm s.metric k q
        ≤ shiTracedConst τ C k * ((a * ρ) ^ (k + 2))⁻¹ := h
      _ = (shiTracedConst τ C k * (a ^ (k + 2))⁻¹) * (ρ ^ (k + 2))⁻¹ := by
          rw [mul_pow, mul_inv]; ring
      _ ≤ max (shiTracedConst τ C k * (a ^ (k + 2))⁻¹) (B k) * (ρ ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · exact (hcap k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)

end DifferentialGeometry.RicciFlow.LongTime

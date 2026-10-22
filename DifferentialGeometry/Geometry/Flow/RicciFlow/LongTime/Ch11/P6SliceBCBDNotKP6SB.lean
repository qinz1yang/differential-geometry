import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SliceBCBDThetaP6SB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.EndpointProtectionC11G

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem hnotK_of_capCeiling_P6SB :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t T₀ : ℕ → ℝ}
      {p : ℕ → CutoffParameters}
      {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (p n)}
      {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier} {θ M : ℕ → ℝ},
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n, (p n).modelAccuracy ≤ ε₀) → (∀ n, 2 ≤ (p n).modelOrder) →
      (∀ n : ℕ, ((n : ℝ) + 1) + 1 ≤ (p n).modelRadius) →
      (∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
        t n - (K n).time i.succ ≤ θ n * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        metricScalarAt ((K n).toHistory.event i).outputMetric (A.point i.succ le_rfl hl) ≤
          M n) →
      (∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (j n).castSucc →
        t n - (K n).time i.succ ≤ θ n * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        2 * M n < ((recordsK n i hi).static b).neck.scale) →
      ∀ n, ¬ ∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤ θ n * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  obtain ⟨ε₀, hε₀, hlow⟩ := exists_capWindow_scalar_lower_C11G.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K j t T₀ p recordsK yG θ M hcan hacc hord hrad hceil hsep n
  rintro ⟨i, hi, hl, A, b, x, h1, h2, h3⟩
  have hx : ‖x.val‖ < (p n).modelRadius := lt_of_lt_of_le h2 (hrad n)
  have hS := hlow ((K n).toHistory.event i) (hacc n) (hord n) ((recordsK n i hi).static b)
    (hcan n i hi b) x hx
  rw [← h1] at hS
  have hC := hceil n i hi hl A b h3
  have hP := hsep n i hi b hl h3
  linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology

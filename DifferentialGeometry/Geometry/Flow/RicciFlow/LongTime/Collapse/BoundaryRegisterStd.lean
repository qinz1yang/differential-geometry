module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterExt

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [local instance] Collapse.BoundaryStandingSequence.conn

theorem exists_boundarySequenceAssignmentX_std {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w}
    {χ : Collapse.BoundaryChainThresholds} (E : BoundaryEarlyChoicesX K hK A hA χ)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverX E V,
      (0 ≤ E.Λ ∧ 0 < E.Δ ∧ E.μ ≤ 1 / 100 ∧ E.τ ≤ 1 / 100 ∧ 100 * E.Δ * E.Λ ≤ 1 / 100 ∧ 0 ≤ V ∧
        0 < E.β 1 ∧ 0 < E.b ∧ E.e ≤ 1 / 10 ∧ 1 ≤ E.Δ ∧ 1000000 * E.Δ * E.Λ < 1 / 100000 ∧
        4 * (10 + 2 * (2000000 * E.Δ) + E.Δ / 3) ≤ R.Lmax ∧ E.e < 1 / 40 ∧
        1600 * (1000000 * E.Δ) ≤ E.T ∧
        E.σs ∈ Icc (0 : ℝ) 1 ∧ E.σc ∈ Icc (0 : ℝ) 1 ∧ E.γc ∈ Icc (0 : ℝ) 1 ∧
        E.εr ∈ Icc (0 : ℝ) 1) ∧
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Nonempty (Collapse.BoundaryMemberOutputX S n R) := by
  obtain ⟨V, R, n₀, hR⟩ := exists_boundarySequenceAssignmentX E S
  exact ⟨V, R, R.std_block, n₀, hR⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

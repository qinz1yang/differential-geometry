module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterOver
public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionWithOrientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence.conn

def BoundaryMemberOutput {Θ : BoundaryParameterThresholds} {K : ℕ} {A : ℝ → ℝ}
    {E : BoundaryEarlyOver Θ} {V : ℝ} (S : BoundaryStandingSequence K A Θ.δStar)
    (n : ℕ) (R : BoundaryRegisterOver E V) : Prop :=
  BoundaryCollarCompletionWithOrientation (S.W n) (S.g n) K A (boundaryCounterexampleRatio S.δ₀ (n + 1))
      (S.B n) ((n + 1 : ℕ) : ℝ) E.Λ E.w E.β E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc E.βc
      R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz R.βd R.εN ∧
    1000 * boundaryCounterexampleRatio S.δ₀ (n + 1) ^ 2 <
      E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2

theorem BoundaryMemberOutput.premise_cusp {Θ : BoundaryParameterThresholds}
    {K : ℕ} {A : ℝ → ℝ} {E : BoundaryEarlyOver Θ} {V : ℝ}
    {S : BoundaryStandingSequence K A Θ.δStar} {n : ℕ} {R : BoundaryRegisterOver E V}
    (h : BoundaryMemberOutput S n R) :
    1000 * boundaryCounterexampleRatio S.δ₀ (n + 1) ^ 2 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) *
      min (1 / 2) (cuspPhysicalScale R.βd (10 ^ 6 * E.Δ) R.Hd E.ϑmin E.c₃ / 4) ^ 2 := by
  have hw' : 0 ≤ E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) := by
    have := E.w_pos
    have := E.Λ_pos
    positivity
  exact bdry_premise_mono hw' R.rd_pos.le R.rd_le_cusp h.2

end DifferentialGeometry.Geometry.Collapse

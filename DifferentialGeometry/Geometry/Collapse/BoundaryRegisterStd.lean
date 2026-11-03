module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

theorem BoundaryEarlyOver.icc {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) :
    E.σs ∈ Icc (0 : ℝ) 1 ∧ E.σc ∈ Icc (0 : ℝ) 1 ∧ E.γc ∈ Icc (0 : ℝ) 1 ∧
      E.εr ∈ Icc (0 : ℝ) 1 := by
  have h1 := E.σs_le
  have h2 := E.γc_lt
  have h3 := E.εr_pos
  have h4 : E.εr < 1 / 4 := Θ.epsilonRUpperBound_lt _
  exact ⟨⟨E.σs_pos.le, by linarith⟩, ⟨E.σc_pos.le, E.σc_lt.le⟩, ⟨E.γc_pos.le, by linarith⟩,
    ⟨h3.le, by linarith⟩⟩

theorem BoundaryRegisterOverX.std_block {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} {E : BoundaryEarlyOverX Θ χ} {V : ℝ}
    (R : BoundaryRegisterOverX E V) :
    0 ≤ E.Λ ∧ 0 < E.Δ ∧ E.μ ≤ 1 / 100 ∧ E.τ ≤ 1 / 100 ∧ 100 * E.Δ * E.Λ ≤ 1 / 100 ∧ 0 ≤ V ∧
      0 < E.β 1 ∧ 0 < E.b ∧ E.e ≤ 1 / 10 ∧ 1 ≤ E.Δ ∧ 1000000 * E.Δ * E.Λ < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * E.Δ) + E.Δ / 3) ≤ R.Lmax ∧ E.e < 1 / 40 ∧
      1600 * (1000000 * E.Δ) ≤ E.T ∧
      E.σs ∈ Icc (0 : ℝ) 1 ∧ E.σc ∈ Icc (0 : ℝ) 1 ∧ E.γc ∈ Icc (0 : ℝ) 1 ∧
      E.εr ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := R.register_block
  obtain ⟨i1, i2, i3, i4⟩ := E.toBoundaryEarlyOver.icc
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, R.Lmax_ge_buf, E.e_lt, E.T_ge_Δ, i1, i2, i3,
    i4⟩

attribute [local instance] BoundaryStandingSequence.conn

end DifferentialGeometry.Geometry.Collapse

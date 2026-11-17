module

public import DifferentialGeometry.Analysis.Spectral.TraceHarnackAlgebra

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators

theorem hamilton_trace_from_quadratic_nonneg
    {ι : Type*} [Fintype ι]
    (R : ι → ι → ι → ι → Real)
    (P : ι → ι → ι → Real)
    (M : ι → ι → Real)
    (v dR : ι → Real)
    (hQ : ∀ (U : ι → ι → Real) (W : ι → Real),
      0 ≤ hamiltonQuadraticForm (fun a b c d => R a b d c) P M U W)
    (hPFirst : ∀ a, (∑ c, P c a c) = -(1 / 2 : Real) * dR a)
    (hPSecond : ∀ a, (∑ c, P a c c) = (1 / 2 : Real) * dR a)
    (hRFirst : ∀ a b c d, R a b c d = -R b a c d)
    (hRLast : ∀ a b c d, R a b c d = -R a b d c)
    (hRPair : ∀ a b c d, R a b c d = R c d a b) :
    0 ≤ (∑ a, M a a) + ∑ a, dR a * v a +
      ∑ a, ∑ b, Tensor.Contraction.ricciContraction R a b * v a * v b := by
  classical
  apply hamilton_trace_from_block_nonneg R P M v dR
  · intro r
    rw [hamiltonBlockPolarized_diag]
    exact hQ (fun a b => hamiltonTraceWedge v r a b)
      (hamiltonTraceWeight r)
  · exact hPFirst
  · exact hPSecond
  · exact hRFirst
  · exact hRLast
  · exact hRPair


end DifferentialGeometry.Analysis.Spectral

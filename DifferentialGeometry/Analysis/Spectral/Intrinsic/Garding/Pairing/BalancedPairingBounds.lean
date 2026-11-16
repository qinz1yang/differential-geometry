module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.ConnectionLaplacian
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.IteratedCovGradJetBounds

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

theorem iterL_pair_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (s a r : ℕ) (hr : r ≤ a) (A B : SmoothCcTensor g 0 s) :
    |tensorL2Inner (I := I) (M := M) g 0 s
        (oneMinusConnLapSmoothIter (I := I) g 0 s a A).toFun B.toFun| ≤
      ‖oneMinusConnLapSmoothIter (I := I) g 0 s (a - r) A‖ *
        ‖oneMinusConnLapSmoothIter (I := I) g 0 s r B‖ := by
  have hsplit : oneMinusConnLapSmoothIter (I := I) g 0 s a A =
      oneMinusConnLapSmoothIter (I := I) g 0 s r
        (oneMinusConnLapSmoothIter (I := I) g 0 s (a - r) A) := by
    rw [← oneMinusConnLapSmoothIter_add (I := I) (M := M) g 0 s r (a - r) A]
    congr 1
    omega
  rw [hsplit, oneMinusConnLapSmoothIter_l2Inner_selfAdjoint
    (I := I) (M := M) g 0 s r]
  exact termJet_abs_pairing_le (I := I) (M := M) g s _ _

end DifferentialGeometry.Analysis.Spectral

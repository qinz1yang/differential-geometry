module

public import DifferentialGeometry.Analysis.Integration.L2.Pairing.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.SobolevScaleSummability
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder

public section

section

open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem oneMinusConnLapSmooth_pair_h5_h3
    (g : SmoothRiemannianMetric I M)
    (T Y : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ *
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ := by
  classical
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T := oneMinusConnLapSmooth (I := I) g 0 2 LT
  let L3T := oneMinusConnLapSmooth (I := I) g 0 2 L2T
  let LY := oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hL2iter : L2T = oneMinusConnLapSmoothIter (I := I) g 0 2 2 T := by
    simp only [L2T, LT, oneMinusConnLapSmoothIter]
  have hL3iter : L3T = oneMinusConnLapSmoothIter (I := I) g 0 2 3 T := by
    simp only [L3T, L2T, LT, oneMinusConnLapSmoothIter]
  have hLYiter : LY = oneMinusConnLapSmoothIter (I := I) g 0 2 1 Y := by
    simp only [LY, oneMinusConnLapSmoothIter]
  have hinner :
      tensorL2Inner (I := I) (M := M) g 0 2 L3T.toFun LY.toFun =
        (inner ℝ
          (smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) L2T)
          (smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) LY) : ℝ) := by
    rw [tensorL2Inner_eq_tsum_l2Coeff_cross
      (I := I) (M := M) g 2 L3T LY,
      Tensor.SobolevScale.TensorHs.inner_def]
    refine tsum_congr (fun i => ?_)
    rw [smoothCcToTensorHs_coeff, smoothCcToTensorHs_coeff,
      hL2iter, hLYiter, hL3iter,
      tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
        (I := I) (M := M) g
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) T i 2,
      tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
        (I := I) (M := M) g
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) Y i 1,
      tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
        (I := I) (M := M) g
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) T i 3]
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_natCast]
    ring
  have hTnorm :
      ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) L2T‖ =
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ := by
    rw [norm_ccHs_eq_smoothHs]
    have h5 := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 3 T
    have h3 := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 1 LT
    have h5' :
        ‖smoothCcToTensorHs (I := I) (M := M) g (5 : ℝ) T‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) LT‖ := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using h5
    have h3' :
        ‖smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) LT‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) L2T‖ := by
      simpa only [L2T, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using h3
    exact (h5'.trans h3').symm
  have hYnorm :
      ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) LY‖ =
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ := by
    rw [norm_ccHs_eq_smoothHs]
    have h3 := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 1 Y
    have h3' :
        ‖smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) Y‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) LY‖ := by
      simpa only [LY, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using h3
    exact h3'.symm
  change |tensorL2Inner (I := I) (M := M) g 0 2 L3T.toFun LY.toFun| ≤ _
  rw [hinner, ← hTnorm, ← hYnorm]
  exact abs_real_inner_le_norm _ _
end DifferentialGeometry.Analysis.Spectral

end

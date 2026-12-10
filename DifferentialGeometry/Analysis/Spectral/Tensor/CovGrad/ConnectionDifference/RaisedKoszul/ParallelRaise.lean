module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Basic

public section



noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem operatorFieldComposition_zero_right (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ (0 : SmoothCcTensor g a b) = 0 := by
  have h := DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_add_right (I := I) (M := M) g a b c Φ 0 0
  rw [add_zero] at h
  have h0 : DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ 0 + (0 : SmoothCcTensor g a c) =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ 0 +
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ 0 := by
    rw [add_zero]; exact h
  exact (add_left_cancel h0).symm

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem iteratedCovGrad_eq_zero_of_covGrad_eq_zero (g : SmoothRiemannianMetric I M) (a b : ℕ)
    (W : SmoothCcTensor g a b)
    (hW : DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g a b W = 0) :
    ∀ k : ℕ, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g a b (k + 1) W = 0 := by
  intro k
  induction k with
  | zero =>
      rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero]
      exact hW
  | succ k ih =>
      rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, ih, DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_zero]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem iteratedCovGrad_operatorFieldCompose_of_covGrad_right_eq_zero
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b)
    (hW : DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g a b W = 0) (i : ℕ) :
    DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g a c i
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ W) =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b (c + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ) W := by
  classical
  rw [iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g a b c Φ W i]
  rw [Finset.sum_eq_single 0]
  · rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, operatorFieldApplicationLeibnizPsi_zero_right_eq]
    rfl
  · intro k _ hk0
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [iteratedCovGrad_eq_zero_of_covGrad_eq_zero (I := I) (M := M) g a b W hW k',
      operatorFieldComposition_zero_right]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul

end

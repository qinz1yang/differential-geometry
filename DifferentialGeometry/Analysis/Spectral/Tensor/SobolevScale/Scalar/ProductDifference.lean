module

public import DifferentialGeometry.Analysis.Sobolev.Multiplication

public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

theorem scalar_product_sub_hs_bound (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D T : SmoothCcTensor g 0 0,
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 A B - DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 D T)‖ ≤
        C * (‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) A‖ * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (B - T)‖ +
          ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (A - D)‖ * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) T‖) := by
  obtain ⟨C, hC, hbound⟩ := Sobolev.exists_norm_pointwiseMul_le_mul_norm g n hn
  refine ⟨C, hC, ?_⟩
  intro A B D T
  have heq : DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 A B - DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 D T =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 A (B - T) +
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (A - D) T := by
    rw [DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_sub_left]
    abel
  rw [heq, Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_add]
  calc
    _ ≤ ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 A (B - T))‖ +
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp g 0 0 0 (A - D) T)‖ :=
      norm_add_le _ _
    _ ≤ C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) A‖ * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (B - T)‖ +
        C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (A - D)‖ * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) T‖ :=
      add_le_add (hbound A (B - T)) (hbound (A - D) T)
    _ = _ := by ring

end DifferentialGeometry.Analysis.Spectral

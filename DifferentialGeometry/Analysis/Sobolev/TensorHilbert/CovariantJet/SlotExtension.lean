module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Calculus.CovariantDerivative.OperatorApplication
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant

public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
theorem covariantJetNormSq_slotExtendIter_three_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s 3 F) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 F := by
  let fr : ℝ := Module.finrank ℝ E
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  simp only [Calculus.CovariantDerivative.OperatorApplication.slotExtendIter, Nat.add_zero]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (r + 2) (s + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (r + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s F))) ≤
      fr * covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (r + 1) (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s F)) :=
        covariantJetNormSq_slotExtend_le (I := I) (M := M) g (r + 2) (s + 2) _
    _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s F)) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g (r + 1) (s + 1) _) hfr
    _ ≤ fr * (fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 F)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (covariantJetNormSq_slotExtend_le (I := I) (M := M) g r s F) hfr) hfr
    _ = fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 F := by ring

omit [I.Boundaryless] in
theorem covariantJetNormSq_slotExtendIter_two_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s 2 F) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 F := by
  let fr : ℝ := Module.finrank ℝ E
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  simp only [Calculus.CovariantDerivative.OperatorApplication.slotExtendIter, Nat.add_zero]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (r + 1) (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s F)) ≤
      fr * covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s F) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g (r + 1) (s + 1) _
    _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 F) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g r s F) hfr
    _ = fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 F := by ring

end DifferentialGeometry.Analysis.Sobolev

end

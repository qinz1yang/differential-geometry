module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Normed.Bilinear
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm

public section

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem operatorFieldComposition_sub
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g b c) (W₁ W₂ : SmoothCcTensor g a b) :
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ₁ W₁ -
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ₂ W₂ =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c (Φ₁ - Φ₂) W₁ +
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ₂ (W₁ - W₂) := by
  exact DifferentialGeometry.Analysis.Normed.NormedAlgebra.map_sub_map_sub_eq_add
    (fun Φ W => DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ W)
    (fun Φ₁ Φ₂ W => DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_sub_left (I := I) (M := M) g a b c Φ₁ Φ₂ W)
    (fun Φ W₁ W₂ => DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right (I := I) (M := M) g a b c Φ W₁ W₂)
    Φ₁ Φ₂ W₁ W₂

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_operatorFieldComposition_sub_le
    (g : SmoothRiemannianMetric I M) (m a b c : ℕ)
    (C Xd YT XU Yd : ℝ) (hC : 0 ≤ C)
    (ΦT ΦU : SmoothCcTensor g b c) (WT WU : SmoothCcTensor g a b)
    (happ : ∀ (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b),
      covariantJetNormSq (I := I) (M := M) g m
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ W) ≤
        C * covariantJetNormSq (I := I) (M := M) g m Φ *
          covariantJetNormSq (I := I) (M := M) g m W)
    (hΦd : covariantJetNormSq (I := I) (M := M) g m (ΦT - ΦU) ≤ Xd)
    (hWT : covariantJetNormSq (I := I) (M := M) g m WT ≤ YT)
    (hΦU : covariantJetNormSq (I := I) (M := M) g m ΦU ≤ XU)
    (hWd : covariantJetNormSq (I := I) (M := M) g m (WT - WU) ≤ Yd) :
    covariantJetNormSq (I := I) (M := M) g m
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c ΦT WT -
          DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c ΦU WU) ≤
      2 * (C * Xd * YT + C * XU * Yd) := by
  exact DifferentialGeometry.Analysis.Normed.NormedAlgebra.seminorm_bilinear_sub_le_two
    (B := fun Φ W => DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c Φ W)
    (PX := fun Φ => covariantJetNormSq (I := I) (M := M) g m Φ)
    (PY := fun W => covariantJetNormSq (I := I) (M := M) g m W)
    (PZ := fun S => covariantJetNormSq (I := I) (M := M) g m S)
    C Xd YT XU Yd
    (fun Φ => covariantJetNormSq_nonneg (I := I) (M := M) (m := m) g Φ)
    (fun W => covariantJetNormSq_nonneg (I := I) (M := M) (m := m) g W)
    (fun S V => covariantJetNormSq_add_le (I := I) (M := M) g m S V)
    hC happ ΦT ΦU WT WU
    (operatorFieldComposition_sub (I := I) (M := M) g a b c ΦT ΦU WT WU)
    hΦd hWT hΦU hWd

end DifferentialGeometry.Analysis.Sobolev

module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.CompositionJets

public section

section
noncomputable section


namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


theorem exists_norm_pointwiseMul_le_mul_norm
    (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S T : SmoothCcTensor g 0 0,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) S‖ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) T‖ := by
  obtain ⟨K, hK, hKle⟩ := operatorFieldComposition_jet_mul (I := I) (M := M) g 0 0 0
  obtain ⟨Cin, hCin, hCinle⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 0 n
  obtain ⟨Cout, hCout, hCoutle⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g 0 n
  refine ⟨Cout * (n + 1) * Real.sqrt (K n) * Cin ^ 2, by positivity, ?_⟩
  intro S T
  let N (U : SmoothCcTensor g 0 0) : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖
  let J (U : SmoothCcTensor g 0 0) : ℝ :=
    ∑ j ∈ Finset.range (n + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j U‖ ^ 2
  have hJ (U : SmoothCcTensor g 0 0) : J U ≤ (Cin * N U) ^ 2 := by
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => norm_nonneg _)) (hCinle U) 2)
  have hprod : J (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T) ≤
      (Real.sqrt (K n) * Cin ^ 2 * N S * N T) ^ 2 := by
    calc
      J (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T)
          ≤ K n * J S * J T := hKle n hn S T
      _ ≤ K n * (Cin * N S) ^ 2 * (Cin * N T) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hJ S) (hK n)) (hJ T)
          (Finset.sum_nonneg (fun j _ => sq_nonneg _))
          (mul_nonneg (hK n) (sq_nonneg _))
      _ = (Real.sqrt (K n) * Cin ^ 2 * N S * N T) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (hK n)]
        ring
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T)‖ ≤
        Real.sqrt (K n) * Cin ^ 2 * N S * N T := by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [N]; positivity)).mp
    exact (Finset.single_le_sum
      (f := fun k => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 k
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T)‖ ^ 2)
      (fun k _ => sq_nonneg _) hj).trans hprod
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T)‖) ≤
        (n + 1) * (Real.sqrt (K n) * Cin ^ 2 * N S * N T) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] using Finset.sum_le_sum hterm
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T)‖
        ≤ Cout * ∑ j ∈ Finset.range (n + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T)‖ := hCoutle _
    _ ≤ Cout * ((n + 1) * (Real.sqrt (K n) * Cin ^ 2 * N S * N T)) :=
      mul_le_mul_of_nonneg_left hsum hCout
    _ = Cout * (n + 1) * Real.sqrt (K n) * Cin ^ 2 * N S * N T := by ring

end DifferentialGeometry.Analysis.Sobolev
end
end

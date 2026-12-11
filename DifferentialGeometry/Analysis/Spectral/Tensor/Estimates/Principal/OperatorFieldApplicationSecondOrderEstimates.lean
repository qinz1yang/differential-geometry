module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds

public section

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

theorem operatorFieldApplication_h2_h2_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g 0 r) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 r j W‖ ^ 2) ≤ B ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r c Φ W)‖ ^ 2) ≤
          (C * A * B) ^ 2 := by
  obtain ⟨C, hC, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 0 r c
  refine ⟨C, hC, ?_⟩
  intro Φ W A B hA hB hΦ hW
  simpa only [OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using
    happ Φ W A B hA hB hΦ hW

theorem operatorFieldApplication_h2_h3_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g (s + 1) c) (U : SmoothCcTensor g 0 s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) c j Φ‖ ^ 2) ≤ A ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) c Φ
              (CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U))‖ ≤
          C * A * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (3 : ℝ) U‖ := by
  classical
  obtain ⟨Csp, hCsp, hsp⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g c 2
  obtain ⟨Cin, hCin, hin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g s 3
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldApplication_h2_h2_h2 (I := I) (M := M) hDim g (s + 1) c
  let C : ℝ := Csp * 3 * Capp * Cin
  refine ⟨C, by
    dsimp only [C]
    positivity, ?_⟩
  intro Φ U A hA hΦ
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (3 : ℝ) U‖
  let B : ℝ := Cin * N
  let W : SmoothCcTensor g 0 (s + 1) :=
    CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U
  let Y : SmoothCcTensor g 0 c :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) c Φ W
  let Q : ℝ := Capp * A * B
  have hN : 0 ≤ N := norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg hCin hN
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hCapp hA) hB
  have hJ :
      ∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s j U‖ ≤ B := by
    have h := hin U
    rw [show (((3 : ℕ) : ℝ)) = 3 by norm_num] at h
    simpa only [B, N, Nat.reduceAdd] using h
  have hWsum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j W‖ ≤ B := by
    calc
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j W‖ =
          ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s (1 + j) U‖ := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simpa only [W] using
                iteratedCovGrad_comp_norm (I := I) (M := M) g s 1 j U
      _ ≤ ∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s j U‖ := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero,
              zero_add, Nat.reduceAdd]
            nlinarith [
              norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 s 0 U)]
      _ ≤ B := hJ
  have hWsq :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j W‖ ^ 2) ≤ B ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j W‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg
          (fun j _ => norm_nonneg
            (CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j W))
      _ ≤ B ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg (fun j _ => norm_nonneg
          (CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j W)))
        hWsum 2
  have hYsq :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ^ 2) ≤ Q ^ 2 := by
    simpa only [Y, Q] using happ Φ W A B hA hB hΦ hWsq
  have hterm : ∀ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ≤ Q := by
    intro j hj
    have hsingle :
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ^ 2 ≤
          ∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c i Y‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun i => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c i Y‖ ^ 2)
        (fun i _ => sq_nonneg _) hj
    nlinarith [hsingle.trans hYsq,
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y)]
  have hYsum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ≤ 3 * Q := by
    calc
      _ ≤ ∑ _j ∈ Finset.range 3, Q :=
        Finset.sum_le_sum fun j hj => hterm j hj
      _ = 3 * Q := by norm_num
  have hspY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ) Y‖ ≤
        Csp * ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ := by
    have h := hsp Y
    rw [show (((2 : ℕ) : ℝ)) = 2 by norm_num] at h
    simpa only [Nat.reduceAdd] using h
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ) Y‖ ≤
    C * A * N
  calc
    _ ≤ Csp * ∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ := hspY
    _ ≤ Csp * (3 * Q) := mul_le_mul_of_nonneg_left hYsum hCsp
    _ = C * A * N := by
      dsimp only [C, Q, B]
      ring

theorem operatorFieldApplication_h2_h4_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g (s + 2) c) (U : SmoothCcTensor g 0 s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2) ≤ A ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ
              (CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 U))‖ ≤
          C * A * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (4 : ℝ) U‖ := by
  classical
  obtain ⟨Csp, hCsp, hsp⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g c 2
  obtain ⟨Cin, hCin, hin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g s 4
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldApplication_h2_h2_h2 (I := I) (M := M) hDim g (s + 2) c
  let C : ℝ := Csp * 3 * Capp * Cin
  refine ⟨C, by
    dsimp only [C]
    positivity, ?_⟩
  intro Φ U A hA hΦ
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (4 : ℝ) U‖
  let B : ℝ := Cin * N
  let W : SmoothCcTensor g 0 (s + 2) :=
    CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 U
  let Y : SmoothCcTensor g 0 c :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ W
  let Q : ℝ := Capp * A * B
  have hN : 0 ≤ N := norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg hCin hN
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hCapp hA) hB
  have hJ :
      ∑ j ∈ Finset.range 5,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s j U‖ ≤ B := by
    have hinU := hin U
    rw [show (((4 : ℕ) : ℝ)) = 4 by norm_num] at hinU
    simpa only [B, N, Nat.reduceAdd] using hinU
  have hWsum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) j W‖ ≤ B := by
    calc
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) j W‖ =
          ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s (2 + j) U‖ := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simpa only [W] using
                iteratedCovGrad_comp_norm (I := I) (M := M) g s 2 j U
      _ ≤ ∑ j ∈ Finset.range 5,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s j U‖ := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero,
              zero_add, Nat.reduceAdd]
            nlinarith [
              norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 s 0 U),
              norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U)]
      _ ≤ B := hJ
  have hWsq :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) j W‖ ^ 2) ≤ B ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) j W‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg
          (fun j _ => norm_nonneg
            (CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) j W))
      _ ≤ B ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg (fun j _ => norm_nonneg
          (CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) j W)))
        hWsum 2
  have hYsq :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ^ 2) ≤ Q ^ 2 := by
    simpa only [Y, Q] using happ Φ W A B hA hB hΦ hWsq
  have hterm : ∀ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ≤ Q := by
    intro j hj
    have hsingle :
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ^ 2 ≤
          ∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c i Y‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun i => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c i Y‖ ^ 2)
        (fun i _ => sq_nonneg _) hj
    nlinarith [hsingle.trans hYsq,
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y)]
  have hYsum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ ≤ 3 * Q := by
    calc
      _ ≤ ∑ _j ∈ Finset.range 3, Q :=
        Finset.sum_le_sum fun j hj => hterm j hj
      _ = 3 * Q := by norm_num
  have hspY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ) Y‖ ≤
        Csp * ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ := by
    have hsp' := hsp Y
    rw [show (((2 : ℕ) : ℝ)) = 2 by norm_num] at hsp'
    simpa only [Nat.reduceAdd] using hsp'
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ) Y‖ ≤
    C * A * N
  calc
    _ ≤ Csp * ∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 c j Y‖ := hspY
    _ ≤ Csp * (3 * Q) := mul_le_mul_of_nonneg_left hYsum hCsp
    _ = C * A * N := by
      dsimp only [C, Q, B]
      ring

end DifferentialGeometry.Analysis.Spectral

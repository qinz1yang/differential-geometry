module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem pure_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ =
      pureTrace (I := I) (M := M) g₀ g₁ 2 := by
  rfl

theorem exists_pureTrace_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (p : ℕ)
    (B : ℝ → ℝ) (hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R) :
    ∃ B' : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B' R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (R A D2 D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g (p + 1)
              (metricComparisonDifferenceEndomorphismField (I := I) g gT -
                metricComparisonDifferenceEndomorphismField (I := I) g gU)) ≤
          (B R * (D3 + D2 + A * D2)) ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3
            (pureTrace (I := I) (M := M) g gT p -
              pureTrace (I := I) (M := M) g gU p) ≤
          (B' R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_three_operatorFieldComposition_tame_bound
      (I := I) (M := M) hDim g (p + 2) (p + 2) p
  let F₁ : SmoothCcTensor g (p + 2) p := cometricDoubleTraceField (I := I) g p
  let J2 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F₁
  let J3 : ℝ := covariantJetNormSq (I := I) (M := M) g 3 F₁
  let Z : ℝ := C * (J3 + J2)
  let B' : ℝ → ℝ := fun R => Real.sqrt Z * B R
  have hJ2 : 0 ≤ J2 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F₁
  have hJ3 : 0 ≤ J3 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g F₁
  have hZ : 0 ≤ Z := mul_nonneg hC (add_nonneg hJ3 hJ2)
  refine ⟨B', ?_, ?_⟩
  · intro R hR
    exact mul_nonneg (Real.sqrt_nonneg _) (hB R hR)
  · intro gT gU R A D2 D3 hR hA hD2 hD3 hD
    let Λ := metricComparisonDifferenceEndomorphismField (I := I) g gT -
      metricComparisonDifferenceEndomorphismField (I := I) g gU
    let D : SmoothCcTensor g (p + 2) (p + 2) :=
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g (p + 1) Λ
    let Q : ℝ := D3 + D2 + A * D2
    have hQ : 0 ≤ Q :=
      add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)
    have hD3 : covariantJetNormSq (I := I) (M := M) g 3 D ≤ (B R * Q) ^ 2 := by
      simpa only [D, Λ, Q] using hD
    have hD2 : covariantJetNormSq (I := I) (M := M) g 2 D ≤ (B R * Q) ^ 2 :=
      (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) D).trans hD3
    have htrace :
        pureTrace (I := I) (M := M) g gT p -
            pureTrace (I := I) (M := M) g gU p =
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁ D := by
      rw [pureTrace_split (I := I) (M := M) g gT p,
        pureTrace_split (I := I) (M := M) g gU p]
      calc
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g (p + 1)
                (metricComparisonDifferenceEndomorphismField (I := I) g gT)) + F₁) -
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g (p + 1)
                (metricComparisonDifferenceEndomorphismField (I := I) g gU)) + F₁) =
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g (p + 1)
                (metricComparisonDifferenceEndomorphismField (I := I) g gT)) -
            OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g (p + 1)
                (metricComparisonDifferenceEndomorphismField (I := I) g gU)) := by abel
        _ = OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁ D := by
          rw [← OperatorField.ccOperatorFieldComp_sub_right]
          congr 1
          dsimp only [D, Λ]
          rw [slotInsertEndoCc_sub]
    rw [htrace]
    have hmain : covariantJetNormSq (I := I) (M := M) g 3
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁ D) ≤
          Z * (B R * Q) ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 3
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁ D) ≤
          C * (J3 * covariantJetNormSq (I := I) (M := M) g 2 D +
            J2 * covariantJetNormSq (I := I) (M := M) g 3 D) := by
              simpa only [J2, J3] using happ F₁ D
        _ ≤ C * (J3 * (B R * Q) ^ 2 + J2 * (B R * Q) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact add_le_add
            (mul_le_mul_of_nonneg_left hD2 hJ3)
            (mul_le_mul_of_nonneg_left hD3 hJ2)
        _ = Z * (B R * Q) ^ 2 := by
          simp only [Z]
          ring
    calc
      covariantJetNormSq (I := I) (M := M) g 3
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g (p + 2) (p + 2) p F₁ D) ≤
        Z * (B R * Q) ^ 2 := hmain
      _ = (B' R * Q) ^ 2 := by
        dsimp only [B']
        have hZsq : (Real.sqrt Z) ^ 2 = Z := Real.sq_sqrt hZ
        calc
          Z * (B R * Q) ^ 2 = (Real.sqrt Z) ^ 2 * (B R * Q) ^ 2 := by rw [hZsq]
          _ = (Real.sqrt Z * B R * Q) ^ 2 := by ring
      _ = (B' R * (D3 + D2 + A * D2)) ^ 2 := by
        simp only [Q]

end Spectral
end Analysis
end DifferentialGeometry

module

public import DifferentialGeometry.Geometry.Operator.Curvature.GradientSlot

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

noncomputable def curvatureContractionCoefficient
    (g : SmoothRiemannianMetric I M) (A : SmoothCcTensor g 4 2) :
    SmoothCcTensor g 2 2 :=
  (1 / 2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 A
    (gradSlotCurvCoeff (I := I) (M := M) g)

theorem operatorFieldApply_iteratedCovGrad_eq_curvatureContractionCoefficient_of_annihilates_symmetric_slots
    (g : SmoothRiemannianMetric I M) (A : SmoothCcTensor g 4 2)
    (hA : ∀ W : SmoothCcTensor g 0 4,
      (∀ (x : M) (u₀ u₁ u₂ u₃ : E),
        unitModel (I := I) (M := M) g 4 W x ![u₀, u₁, u₂, u₃] =
          unitModel (I := I) (M := M) g 4 W x ![u₁, u₀, u₂, u₃]) →
      operatorFieldApply (I := I) (M := M) g 4 2 A W = 0)
    (S : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 4 2 A
        (iteratedCovGrad (I := I) g 0 2 2 S) =
      operatorFieldApply (I := I) (M := M) g 2 2
        (curvatureContractionCoefficient (I := I) (M := M) g A) S := by
  classical
  let W : SmoothCcTensor g 0 4 := iteratedCovGrad (I := I) g 0 2 2 S
  let Wsw : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) W
  have hsplit : W = (1 / 2 : ℝ) • (W + Wsw) + (1 / 2 : ℝ) • (W - Wsw) := by
    have h : (1 / 2 : ℝ) • (W + Wsw) + (1 / 2 : ℝ) • (W - Wsw) =
        ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • W +
          ((1 / 2 : ℝ) - (1 / 2 : ℝ)) • Wsw := by
      rw [smul_add, smul_sub, add_smul, sub_smul]
      abel
    rw [h]
    norm_num
  have hsym : ∀ (x : M) (u₀ u₁ u₂ u₃ : E),
      unitModel (I := I) (M := M) g 4 (W + Wsw) x ![u₀, u₁, u₂, u₃] =
        unitModel (I := I) (M := M) g 4 (W + Wsw) x ![u₁, u₀, u₂, u₃] := by
    intro x u₀ u₁ u₂ u₃
    have hv : ∀ a b : E,
        (fun i => (![a, b, u₂, u₃] : Fin 4 → E)
          ((Equiv.swap (0 : Fin 4) 1) i)) = ![b, a, u₂, u₃] := by
      intro a b
      funext i
      fin_cases i <;> rfl
    rw [unitModel_add (I := I) (M := M) g 4 W Wsw x,
      add_apply, add_apply,
      domDomCongrSection_unitModel (I := I) g (Equiv.swap (0 : Fin 4) 1) W x,
      ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply,
      hv u₀ u₁, hv u₁ u₀]
    exact add_comm _ _
  have hkill : operatorFieldApply (I := I) (M := M) g 4 2 A
      ((1 / 2 : ℝ) • (W + Wsw)) = 0 := by
    rw [operatorFieldApplication_smul_right, hA (W + Wsw) hsym, smul_zero]
  calc
    operatorFieldApply (I := I) (M := M) g 4 2 A
        (iteratedCovGrad (I := I) g 0 2 2 S) =
        operatorFieldApply (I := I) (M := M) g 4 2 A W := rfl
    _ = operatorFieldApply (I := I) (M := M) g 4 2 A
          ((1 / 2 : ℝ) • (W + Wsw) + (1 / 2 : ℝ) • (W - Wsw)) := by
      conv_lhs => rw [hsplit]
    _ = operatorFieldApply (I := I) (M := M) g 4 2 A ((1 / 2 : ℝ) • (W + Wsw)) +
        operatorFieldApply (I := I) (M := M) g 4 2 A ((1 / 2 : ℝ) • (W - Wsw)) :=
      operatorFieldApplication_add_right (I := I) (M := M) g 4 2 A _ _
    _ = operatorFieldApply (I := I) (M := M) g 4 2 A ((1 / 2 : ℝ) • (W - Wsw)) := by
      rw [hkill, zero_add]
    _ = (1 / 2 : ℝ) • operatorFieldApply (I := I) (M := M) g 4 2 A (W - Wsw) :=
      operatorFieldApplication_smul_right (I := I) (M := M) g 4 2 (1 / 2 : ℝ) A _
    _ = (1 / 2 : ℝ) • operatorFieldApply (I := I) (M := M) g 4 2 A
        (ccOperatorFieldComp (I := I) (M := M) g 0 2 4
          (gradSlotCurvCoeff (I := I) (M := M) g) S) := by
      rw [gradSlotCurv_spec (I := I) (M := M) g S]
    _ = (1 / 2 : ℝ) • operatorFieldApply (I := I) (M := M) g 2 2
        (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 A
          (gradSlotCurvCoeff (I := I) (M := M) g)) S := by
      rw [operatorFieldComposition_zero_eq_operatorFieldApply,
        operatorFieldApply_assoc]
    _ = operatorFieldApply (I := I) (M := M) g 2 2
        ((1 / 2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g 2 4 2 A
          (gradSlotCurvCoeff (I := I) (M := M) g)) S := by
      rw [operatorFieldApplication_smul_left]
    _ = operatorFieldApply (I := I) (M := M) g 2 2
        (curvatureContractionCoefficient (I := I) (M := M) g A) S := by
      rw [curvatureContractionCoefficient]

theorem exists_curvatureContractionCoefficient_of_annihilates_symmetric_slots
    (g : SmoothRiemannianMetric I M) (A : SmoothCcTensor g 4 2)
    (hA : ∀ W : SmoothCcTensor g 0 4,
      (∀ (x : M) (u₀ u₁ u₂ u₃ : E),
        unitModel (I := I) (M := M) g 4 W x ![u₀, u₁, u₂, u₃] =
          unitModel (I := I) (M := M) g 4 W x ![u₁, u₀, u₂, u₃]) →
      operatorFieldApply (I := I) (M := M) g 4 2 A W = 0) :
    ∃ K : SmoothCcTensor g 2 2,
      ∀ S : SmoothCcTensor g 0 2,
        operatorFieldApply (I := I) (M := M) g 4 2 A
            (iteratedCovGrad (I := I) g 0 2 2 S) =
          operatorFieldApply (I := I) (M := M) g 2 2 K S :=
  ⟨curvatureContractionCoefficient (I := I) (M := M) g A,
    operatorFieldApply_iteratedCovGrad_eq_curvatureContractionCoefficient_of_annihilates_symmetric_slots
      (I := I) (M := M) g A hA⟩

end DifferentialGeometry.Geometry.Curvature

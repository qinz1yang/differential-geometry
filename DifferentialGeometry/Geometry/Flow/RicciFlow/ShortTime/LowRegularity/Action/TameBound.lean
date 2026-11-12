module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPerIndex
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.SecondOrderPerIndex

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.RicciFlow.IntrinsicSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem iteratedCovGrad_l2_window_mono
    (g : SmoothRiemannianMetric I M) {m n : ℕ} (hmn : m ≤ n)
    (T : SmoothCcTensor g 0 2) :
    Real.sqrt (∑ j ∈ Finset.range m,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
      Real.sqrt (∑ j ∈ Finset.range n,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hmn) (fun _ _ _ => sq_nonneg _))

theorem lower_scale_action_h2_tame_bound (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ Ctop Kr2 Kr1 Kmid : ℝ, 0 ≤ Ctop ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kmid ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
        {Cδ : ℝ} (hCδ : 0 ≤ Cδ)
        (hfib : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (2 + 2) 2 x
            ((lowerScaleActionCoefficients (I := I) (M := M) g g T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient.toSection x) ≤
            Cδ ^ 2)
        {X Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
        (h5 : Real.sqrt (∑ j ∈ Finset.range 5,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ X)
        (h4 : Real.sqrt (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ Y)
        (h3 : Real.sqrt (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ Z),
        ∑ q ∈ Finset.range 3,
            (‖iteratedCovGrad (I := I) g 0 2 q
                ((lowerScaleActionCoefficients (I := I) (M := M) g g T
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                    (I := I) (M := M) T)‖ +
              ‖iteratedCovGrad (I := I) g 0 2 q
                ((lowerScaleActionCoefficients (I := I) (M := M) g g T
                  (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction
                    (I := I) (M := M) T)‖) ≤
          (Ctop * Cδ + Kr2 * Z + Kr1 * Z) * X +
            Kmid * (1 + Cδ) * ((1 + Y) ^ 2 * (1 + Z) ^ 2) := by
  classical
  obtain ⟨Cqa, Ka, hCqa, hKa, ha2⟩ :=
    secondOrderAction_perIndex_linear_bound (I := I) (M := M) hDim g g
  obtain ⟨Cqb, Kb0, Kb1, hCqb, hKb0, hKb1, ha1⟩ :=
    firstOrderAction_perIndex_linear_bound (I := I) (M := M) hDim g
  have hRest : (0 : ℝ) ≤ Cqa 1 * Ka 1 + Cqa 2 * Ka 1 + Cqa 2 * Ka 2 +
      Cqb 0 * (2 * Kb0 0 + Kb1 0) +
      Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) +
      Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2) := by
    have t1 := mul_nonneg (hCqa 1) (hKa 1)
    have t2 := mul_nonneg (hCqa 2) (hKa 1)
    have t3 := mul_nonneg (hCqa 2) (hKa 2)
    have t4 := mul_nonneg (hCqb 0)
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hKb0 0)) (hKb1 0))
    have t5 := mul_nonneg (hCqb 1)
      (add_nonneg (add_nonneg (add_nonneg (hKb0 0) (hKb0 1)) (hKb1 0)) (hKb1 1))
    have t6 := mul_nonneg (hCqb 2)
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (hKb0 0) (hKb0 1)) (hKb0 2)) (hKb1 0)) (hKb1 1)) (hKb1 2))
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4) t5) t6
  refine ⟨Cqa 2, Cqa 2 * Ka 2, Cqb 2 * Kb1 1,
    Cqa 0 + Cqa 1 + (Cqa 1 * Ka 1 + Cqa 2 * Ka 1 + Cqa 2 * Ka 2 +
      Cqb 0 * (2 * Kb0 0 + Kb1 0) +
      Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) +
      Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2)),
    hCqa 2, mul_nonneg (hCqa 2) (hKa 2), mul_nonneg (hCqb 2) (hKb1 1),
    add_nonneg (add_nonneg (hCqa 0) (hCqa 1)) hRest, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ Cδ hCδ hfib X Y Z hY hZ h5 h4 h3
  have H20 := ha2 T hT hδ0 hδ_le hδg hδZ hCδ hfib 0
  have H21 := ha2 T hT hδ0 hδ_le hδg hδZ hCδ hfib 1
  have H22 := ha2 T hT hδ0 hδ_le hδg hδZ hCδ hfib 2
  have H10 := ha1 T hT hδ0 hδ_le hδg hδZ 0
  have H11 := ha1 T hT hδ0 hδ_le hδg hδZ 1
  have H12 := ha1 T hT hδ0 hδ_le hδg hδZ 2
  simp only [show (Finset.Icc 1 0 : Finset ℕ) = ∅ from rfl, Finset.sum_empty,
    add_zero] at H20
  simp only [show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl,
    Finset.sum_singleton] at H21
  simp only [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from rfl,
    Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)] at H22
  simp only [show (Finset.range 0 : Finset ℕ) = ∅ from rfl, Finset.sum_empty,
    zero_add] at H10 H11
  simp only [show (Finset.range 1 : Finset ℕ) = {0} from rfl,
    Finset.sum_singleton] at H11 H12
  simp only [show (Finset.range 2 : Finset ℕ) = {0, 1} from rfl,
    Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num)] at H12
  simp only [show (0 : ℕ) + 2 = 2 from rfl, show (0 : ℕ) + 3 = 3 from rfl,
    show (0 : ℕ) + 4 = 4 from rfl, show (1 : ℕ) + 4 = 5 from rfl,
    show (0 : ℕ) - 1 = 0 from rfl, show (1 : ℕ) - 0 = 1 from rfl,
    show (2 : ℕ) - 0 = 2 from rfl] at H20 H21 H22 H10 H11 H12
  set J2 : ℝ := Real.sqrt (∑ j ∈ Finset.range 2,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ2def
  set J3 : ℝ := Real.sqrt (∑ j ∈ Finset.range 3,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ3def
  set J4 : ℝ := Real.sqrt (∑ j ∈ Finset.range 4,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ4def
  set J5 : ℝ := Real.sqrt (∑ j ∈ Finset.range 5,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) with hJ5def
  have hJ2nn : (0 : ℝ) ≤ J2 := Real.sqrt_nonneg _
  have hJ3nn : (0 : ℝ) ≤ J3 := Real.sqrt_nonneg _
  have hJ4nn : (0 : ℝ) ≤ J4 := Real.sqrt_nonneg _
  have hJ5nn : (0 : ℝ) ≤ J5 := Real.sqrt_nonneg _
  have hJ23 : J2 ≤ J3 := by
    rw [hJ2def, hJ3def]; exact iteratedCovGrad_l2_window_mono (I := I) (M := M) g (by norm_num) T
  have hJ34 : J3 ≤ J4 := by
    rw [hJ3def, hJ4def]; exact iteratedCovGrad_l2_window_mono (I := I) (M := M) g (by norm_num) T
  have hJ2Z : J2 ≤ Z := le_trans hJ23 h3
  have hJ3Y : J3 ≤ Y := le_trans hJ34 h4
  have hXnn : (0 : ℝ) ≤ X := le_trans hJ5nn h5
  set P : ℝ := (1 + Y) ^ 2 * (1 + Z) ^ 2 with hPdef
  have hPnn : (0 : ℝ) ≤ P := by rw [hPdef]; positivity
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ :=
    DifferentialGeometry.Analysis.quadratic_product_bounds Y Z P hY hZ hPdef
  clear_value J2 J3 J4 J5 P
  clear hJ2def hJ3def hJ4def hJ5def hPdef
  have eZ : J3 ≤ P := le_trans h3 p1
  have eY : J4 ≤ P := le_trans h4 p2
  have e1 : (1 + J4) * J3 ≤ P :=
    le_trans (mul_le_mul (add_le_add le_rfl h4) h3 hJ3nn
      (add_nonneg zero_le_one hY)) p3
  have e2 : (1 + J4) * J4 ≤ P :=
    le_trans (mul_le_mul (add_le_add le_rfl h4) h4 hJ4nn
      (add_nonneg zero_le_one hY)) p4
  have e3 : (1 + J2) * J4 ≤ P :=
    le_trans (mul_le_mul (add_le_add le_rfl hJ2Z) h4 hJ4nn
      (add_nonneg zero_le_one hZ)) p5
  have e4 : (1 + J3) * J4 ≤ P :=
    le_trans (mul_le_mul (add_le_add le_rfl h3) h4 hJ4nn
      (add_nonneg zero_le_one hZ)) p5
  have eprod2 : (1 + J4) * (1 + J2) ≤ (1 + Y) * (1 + Z) :=
    mul_le_mul (add_le_add le_rfl h4) (add_le_add le_rfl hJ2Z)
      (add_nonneg zero_le_one hJ2nn) (add_nonneg zero_le_one hY)
  have eprod3 : (1 + J4) * (1 + J3) ≤ (1 + Y) * (1 + Z) :=
    mul_le_mul (add_le_add le_rfl h4) (add_le_add le_rfl h3)
      (add_nonneg zero_le_one hJ3nn) (add_nonneg zero_le_one hY)
  have eprod4 : (1 + J4) * (1 + J4) ≤ (1 + Y) * (1 + Y) :=
    mul_le_mul (add_le_add le_rfl h4) (add_le_add le_rfl h4)
      (add_nonneg zero_le_one hJ4nn) (add_nonneg zero_le_one hY)
  have hprodYZ : (0 : ℝ) ≤ (1 + Y) * (1 + Z) :=
    mul_nonneg (add_nonneg zero_le_one hY) (add_nonneg zero_le_one hZ)
  have hprodYY : (0 : ℝ) ≤ (1 + Y) * (1 + Y) :=
    mul_nonneg (add_nonneg zero_le_one hY) (add_nonneg zero_le_one hY)
  have e5 : (1 + J4) * (1 + J2) * J4 ≤ P :=
    le_trans (mul_le_mul eprod2 h4 hJ4nn hprodYZ) p7
  have e6 : (1 + J4) * (1 + J2) * J3 ≤ P :=
    le_trans (mul_le_mul eprod2 h3 hJ3nn hprodYZ) p8
  have e7 : (1 + J4) * (1 + J3) * J3 ≤ P :=
    le_trans (mul_le_mul eprod3 h3 hJ3nn hprodYZ) p8
  have e8 : (1 + J4) * (1 + J3) * J4 ≤ P :=
    le_trans (mul_le_mul eprod3 h4 hJ4nn hprodYZ) p7
  have e9 : (1 + J4) * (1 + J4) * J3 ≤ P :=
    le_trans (mul_le_mul eprod4 h3 hJ3nn hprodYY) p6
  have e10 : (1 + J5) * J3 ≤ Z * X + P := by
    calc (1 + J5) * J3 ≤ (1 + X) * Z :=
          mul_le_mul (add_le_add le_rfl h5) h3 hJ3nn
            (add_nonneg zero_le_one hXnn)
      _ = Z * X + Z := by ring
      _ ≤ Z * X + P := add_le_add le_rfl p1
  have b20 : ‖iteratedCovGrad (I := I) g 0 2 0
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction (I := I) (M := M) T)‖ ≤
      Cqa 0 * Cδ * P := by
    refine le_trans H20 ?_
    calc Cqa 0 * (Cδ * J3) ≤ Cqa 0 * (Cδ * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eZ hCδ) (hCqa 0)
      _ = Cqa 0 * Cδ * P := by ring
  have b21 : ‖iteratedCovGrad (I := I) g 0 2 1
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction (I := I) (M := M) T)‖ ≤
      (Cqa 1 * Cδ + Cqa 1 * Ka 1) * P := by
    refine le_trans H21 ?_
    have hin : Cδ * J4 + Ka 1 * (1 + J4) * J3 ≤ Cδ * P + Ka 1 * P := by
      have t1 : Cδ * J4 ≤ Cδ * P := mul_le_mul_of_nonneg_left eY hCδ
      have t2 : Ka 1 * ((1 + J4) * J3) ≤ Ka 1 * P :=
        mul_le_mul_of_nonneg_left e1 (hKa 1)
      simpa only [mul_assoc] using add_le_add t1 t2
    calc Cqa 1 * (Cδ * J4 + Ka 1 * (1 + J4) * J3)
        ≤ Cqa 1 * (Cδ * P + Ka 1 * P) := mul_le_mul_of_nonneg_left hin (hCqa 1)
      _ = (Cqa 1 * Cδ + Cqa 1 * Ka 1) * P := by ring
  have b22 : ‖iteratedCovGrad (I := I) g 0 2 2
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction (I := I) (M := M) T)‖ ≤
      Cqa 2 * Cδ * X + Cqa 2 * Ka 2 * Z * X +
        (Cqa 2 * Ka 1 + Cqa 2 * Ka 2) * P := by
    refine le_trans H22 ?_
    have hin : Cδ * J5 + (Ka 1 * (1 + J4) * J4 + Ka 2 * (1 + J5) * J3) ≤
        Cδ * X + (Ka 1 * P + Ka 2 * (Z * X + P)) := by
      have t1 : Cδ * J5 ≤ Cδ * X := mul_le_mul_of_nonneg_left h5 hCδ
      have t2 : Ka 1 * ((1 + J4) * J4) ≤ Ka 1 * P :=
        mul_le_mul_of_nonneg_left e2 (hKa 1)
      have t3 : Ka 2 * ((1 + J5) * J3) ≤ Ka 2 * (Z * X + P) :=
        mul_le_mul_of_nonneg_left e10 (hKa 2)
      simpa only [mul_assoc] using add_le_add t1 (add_le_add t2 t3)
    calc Cqa 2 * (Cδ * J5 + (Ka 1 * (1 + J4) * J4 + Ka 2 * (1 + J5) * J3))
        ≤ Cqa 2 * (Cδ * X + (Ka 1 * P + Ka 2 * (Z * X + P))) :=
          mul_le_mul_of_nonneg_left hin (hCqa 2)
      _ = Cqa 2 * Cδ * X + Cqa 2 * Ka 2 * Z * X +
            (Cqa 2 * Ka 1 + Cqa 2 * Ka 2) * P := by ring
  have b10 : ‖iteratedCovGrad (I := I) g 0 2 0
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction (I := I) (M := M) T)‖ ≤
      Cqb 0 * (2 * Kb0 0 + Kb1 0) * P := by
    refine le_trans H10 ?_
    have hin : Kb0 0 * (1 + J4) * (1 + J2) * J4 +
        Kb0 0 * (1 + J4) * (1 + J2) * J3 + Kb1 0 * (1 + J2) * J4 ≤
        Kb0 0 * P + Kb0 0 * P + Kb1 0 * P := by
      have t1 : Kb0 0 * ((1 + J4) * (1 + J2) * J4) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e5 (hKb0 0)
      have t2 : Kb0 0 * ((1 + J4) * (1 + J2) * J3) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e6 (hKb0 0)
      have t3 : Kb1 0 * ((1 + J2) * J4) ≤ Kb1 0 * P :=
        mul_le_mul_of_nonneg_left e3 (hKb1 0)
      simpa only [mul_assoc] using add_le_add (add_le_add t1 t2) t3
    calc Cqb 0 * (Kb0 0 * (1 + J4) * (1 + J2) * J4 +
            Kb0 0 * (1 + J4) * (1 + J2) * J3 + Kb1 0 * (1 + J2) * J4)
        ≤ Cqb 0 * (Kb0 0 * P + Kb0 0 * P + Kb1 0 * P) :=
          mul_le_mul_of_nonneg_left hin (hCqb 0)
      _ = Cqb 0 * (2 * Kb0 0 + Kb1 0) * P := by ring
  have b11 : ‖iteratedCovGrad (I := I) g 0 2 1
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction (I := I) (M := M) T)‖ ≤
      Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) * P := by
    refine le_trans H11 ?_
    have hin : Kb0 0 * (1 + J4) * (1 + J2) * J4 +
        Kb0 1 * (1 + J4) * (1 + J3) * J3 +
        (Kb1 0 * (1 + J4) * J3 + Kb1 1 * (1 + J3) * J4) ≤
        Kb0 0 * P + Kb0 1 * P + (Kb1 0 * P + Kb1 1 * P) := by
      have t1 : Kb0 0 * ((1 + J4) * (1 + J2) * J4) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e5 (hKb0 0)
      have t2 : Kb0 1 * ((1 + J4) * (1 + J3) * J3) ≤ Kb0 1 * P :=
        mul_le_mul_of_nonneg_left e7 (hKb0 1)
      have t3 : Kb1 0 * ((1 + J4) * J3) ≤ Kb1 0 * P :=
        mul_le_mul_of_nonneg_left e1 (hKb1 0)
      have t4 : Kb1 1 * ((1 + J3) * J4) ≤ Kb1 1 * P :=
        mul_le_mul_of_nonneg_left e4 (hKb1 1)
      simpa only [mul_assoc] using add_le_add (add_le_add t1 t2) (add_le_add t3 t4)
    calc Cqb 1 * (Kb0 0 * (1 + J4) * (1 + J2) * J4 +
            Kb0 1 * (1 + J4) * (1 + J3) * J3 +
            (Kb1 0 * (1 + J4) * J3 + Kb1 1 * (1 + J3) * J4))
        ≤ Cqb 1 * (Kb0 0 * P + Kb0 1 * P + (Kb1 0 * P + Kb1 1 * P)) :=
          mul_le_mul_of_nonneg_left hin (hCqb 1)
      _ = Cqb 1 * (Kb0 0 + Kb0 1 + Kb1 0 + Kb1 1) * P := by ring
  have b12 : ‖iteratedCovGrad (I := I) g 0 2 2
      ((lowerScaleActionCoefficients (I := I) (M := M) g g T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).firstOrderAction (I := I) (M := M) T)‖ ≤
      Cqb 2 * Kb1 1 * Z * X +
        Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2) * P := by
    refine le_trans H12 ?_
    have hin : Kb0 0 * (1 + J4) * (1 + J4) * J3 +
        Kb0 1 * (1 + J4) * (1 + J3) * J4 +
        Kb0 2 * (1 + J4) * (1 + J4) * J3 +
        (Kb1 0 * (1 + J4) * J4 + Kb1 1 * (1 + J5) * J3 +
          Kb1 2 * (1 + J4) * J4) ≤
        Kb0 0 * P + Kb0 1 * P + Kb0 2 * P +
          (Kb1 0 * P + Kb1 1 * (Z * X + P) + Kb1 2 * P) := by
      have t1 : Kb0 0 * ((1 + J4) * (1 + J4) * J3) ≤ Kb0 0 * P :=
        mul_le_mul_of_nonneg_left e9 (hKb0 0)
      have t2 : Kb0 1 * ((1 + J4) * (1 + J3) * J4) ≤ Kb0 1 * P :=
        mul_le_mul_of_nonneg_left e8 (hKb0 1)
      have t3 : Kb0 2 * ((1 + J4) * (1 + J4) * J3) ≤ Kb0 2 * P :=
        mul_le_mul_of_nonneg_left e9 (hKb0 2)
      have t4 : Kb1 0 * ((1 + J4) * J4) ≤ Kb1 0 * P :=
        mul_le_mul_of_nonneg_left e2 (hKb1 0)
      have t5 : Kb1 1 * ((1 + J5) * J3) ≤ Kb1 1 * (Z * X + P) :=
        mul_le_mul_of_nonneg_left e10 (hKb1 1)
      have t6 : Kb1 2 * ((1 + J4) * J4) ≤ Kb1 2 * P :=
        mul_le_mul_of_nonneg_left e2 (hKb1 2)
      simpa only [mul_assoc] using add_le_add
        (add_le_add (add_le_add t1 t2) t3) (add_le_add (add_le_add t4 t5) t6)
    calc Cqb 2 * (Kb0 0 * (1 + J4) * (1 + J4) * J3 +
            Kb0 1 * (1 + J4) * (1 + J3) * J4 +
            Kb0 2 * (1 + J4) * (1 + J4) * J3 +
            (Kb1 0 * (1 + J4) * J4 + Kb1 1 * (1 + J5) * J3 +
              Kb1 2 * (1 + J4) * J4))
        ≤ Cqb 2 * (Kb0 0 * P + Kb0 1 * P + Kb0 2 * P +
            (Kb1 0 * P + Kb1 1 * (Z * X + P) + Kb1 2 * P)) :=
          mul_le_mul_of_nonneg_left hin (hCqb 2)
      _ = Cqb 2 * Kb1 1 * Z * X +
            Cqb 2 * (Kb0 0 + Kb0 1 + Kb0 2 + Kb1 0 + Kb1 1 + Kb1 2) * P := by
          ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  refine (add_le_add (add_le_add (add_le_add b20 b10) (add_le_add b21 b11))
    (add_le_add b22 b12)).trans ?_
  linarith only [
    mul_nonneg (add_nonneg (hCqa 0) (hCqa 1)) hPnn,
    mul_nonneg hRest hPnn, mul_nonneg (mul_nonneg hRest hCδ) hPnn]

end Spectral
end Analysis
end DifferentialGeometry

end

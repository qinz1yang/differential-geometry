module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Carleson.Rough
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Spaces

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V F G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [BorelSpace V] [NormedSpace ℝ G] in
theorem eLpNorm_two_sq (d : ℝ × V → G) (μ : Measure (ℝ × V))
    (hd : AEStronglyMeasurable d μ) :
    eLpNorm d 2 μ ^ 2 = ∫⁻ z, ENNReal.ofReal (‖d z‖ ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hd]
  have hpow :
      (∫⁻ z, ‖d z‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) =
        ∫⁻ z, ENNReal.ofReal (‖d z‖ ^ 2) ∂μ := by
    refine lintegral_congr ?_
    intro z
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [hpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [MeasurableSpace V] [BorelSpace V] in
omit [FiniteDimensional ℝ V] in
theorem kochLammL2_inv_sq {R : ℝ} (hR : 0 < R) :
    (kochLammL2Scale (V := V) R)⁻¹ ^ 2 =
      ENNReal.ofReal (R ^ Module.finrank ℝ V) := by
  let a : ℝ := (Module.finrank ℝ V : ℝ) / 2
  have hneg :
      Real.rpow R (-a) = (Real.rpow R a)⁻¹ :=
    Real.rpow_neg hR.le _
  have hpos : 0 < Real.rpow R a := Real.rpow_pos_of_pos hR _
  have hof :
      ENNReal.ofReal ((Real.rpow R a)⁻¹) =
        (ENNReal.ofReal (Real.rpow R a))⁻¹ :=
    ENNReal.ofReal_inv_of_pos hpos
  rw [kochLammL2Scale, kochLammL2ScaleR, kochLammDim]
  rw [show -((Module.finrank ℝ V : ℝ)) / 2 =
      -((Module.finrank ℝ V : ℝ) / 2) by ring]
  change
    (ENNReal.ofReal (Real.rpow R (-a)))⁻¹ ^ 2 =
      ENNReal.ofReal (R ^ Module.finrank ℝ V)
  rw [hneg, hof, inv_inv]
  have hpow :
      (ENNReal.ofReal (Real.rpow R a)) ^ 2 =
        ENNReal.ofReal ((Real.rpow R a) ^ 2) :=
    (ENNReal.ofReal_pow hpos.le 2).symm
  rw [hpow]
  congr 1
  calc
    (Real.rpow R a) ^ 2 = Real.rpow (Real.rpow R a) (2 : ℝ) :=
      (Real.rpow_natCast (Real.rpow R a) 2).symm
    _ = Real.rpow R (a * 2) := (Real.rpow_mul hR.le a 2).symm
    _ = Real.rpow R (Module.finrank ℝ V : ℝ) := by
      congr 1
      dsimp [a]
      ring
    _ = R ^ Module.finrank ℝ V :=
      Real.rpow_natCast R (Module.finrank ℝ V)

omit [NormedSpace ℝ G] in
theorem kochLammSourceOne_gradientCarlesonBound {T : ℝ} {A₂ Aₚ : ℝ≥0}
    {f : ℝ × V → G} (h : KochLammSourceOne T A₂ Aₚ f) :
    GradientCarlesonBound T ((A₂ : ℝ≥0∞) ^ 2) f := by
  refine ⟨?_, ?_⟩
  · simpa [kochLammVolume, Euclidean.kochLammVolume] using h.ae
  · intro x R hR hRT
    have hb := h.local_l2 x R hR hRT
    have hs0 : kochLammL2Scale (V := V) R ≠ 0 :=
      (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hR (-kochLammDim V / 2))).ne'
    have hsT : kochLammL2Scale (V := V) R ≠ ∞ := ENNReal.ofReal_ne_top
    have hi := (ENNReal.mul_le_iff_le_inv hs0 hsT).mp hb
    have hi' :
        eLpNorm f 2
            ((Euclidean.kochLammVolume : Measure (ℝ × V)).restrict (Euclidean.kochLammCylinder x R)) ≤
          (A₂ : ℝ≥0∞) * (kochLammL2Scale (V := V) R)⁻¹ := by
      simpa [kochLammVolume, Euclidean.kochLammVolume, kochLammCylinder, Euclidean.kochLammCylinder, mul_comm] using hi
    have hf : AEStronglyMeasurable f (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
      simpa [kochLammVolume, Euclidean.kochLammVolume] using h.ae
    calc
      gradientCarlesonMass f x R =
          eLpNorm f 2
            ((Euclidean.kochLammVolume : Measure (ℝ × V)).restrict (Euclidean.kochLammCylinder x R)) ^ 2 := by
              rw [eLpNorm_two_sq f _ hf.restrict]
              rfl
      _ ≤ ((A₂ : ℝ≥0∞) * (kochLammL2Scale (V := V) R)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hi' 2
      _ = (A₂ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (R ^ Module.finrank ℝ V) := by
        rw [mul_pow, kochLammL2_inv_sq (V := V) hR]

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem KochLammPath.gradientCarlesonBound {T : ℝ} {A₀ A₂ Aₚ : ℝ≥0}
    {u : ℝ × V → F} {d : ℝ × V → G} (h : KochLammPath T A₀ A₂ Aₚ u d) :
    GradientCarlesonBound T ((A₂ : ℝ≥0∞) ^ 2) d := by
  refine ⟨?_, ?_⟩
  · simpa [kochLammVolume, Euclidean.kochLammVolume] using h.grad_ae
  · intro x R hR hRT
    have hb := h.grad_l2 x R hR hRT
    have hs0 : kochLammL2Scale (V := V) R ≠ 0 :=
      (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hR (-kochLammDim V / 2))).ne'
    have hsT : kochLammL2Scale (V := V) R ≠ ∞ := ENNReal.ofReal_ne_top
    have hi := (ENNReal.mul_le_iff_le_inv hs0 hsT).mp hb
    have hi' :
        eLpNorm d 2
            ((Euclidean.kochLammVolume : Measure (ℝ × V)).restrict (Euclidean.kochLammCylinder x R)) ≤
          (A₂ : ℝ≥0∞) * (kochLammL2Scale (V := V) R)⁻¹ := by
      simpa [kochLammVolume, Euclidean.kochLammVolume, kochLammCylinder, Euclidean.kochLammCylinder, mul_comm] using hi
    have hd : AEStronglyMeasurable d (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
      simpa [kochLammVolume, Euclidean.kochLammVolume] using h.grad_ae
    calc
      gradientCarlesonMass d x R =
          eLpNorm d 2
            ((Euclidean.kochLammVolume : Measure (ℝ × V)).restrict (Euclidean.kochLammCylinder x R)) ^ 2 := by
              rw [eLpNorm_two_sq d _ hd.restrict]
              rfl
      _ ≤ ((A₂ : ℝ≥0∞) * (kochLammL2Scale (V := V) R)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hi' 2
      _ = (A₂ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (R ^ Module.finrank ℝ V) := by
        rw [mul_pow, kochLammL2_inv_sq (V := V) hR]

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end

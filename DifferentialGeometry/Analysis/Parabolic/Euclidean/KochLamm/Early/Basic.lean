module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.EarlyTime.Global
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Spaces

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace V]
  [BorelSpace V]
  [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem kochLammL1Scale_inv {R : ℝ} (hR : 0 < R) :
    (kochLammL1Scale (V := V) R)⁻¹ =
      ENNReal.ofReal (R ^ Module.finrank ℝ V) := by
  simp [kochLammL1Scale, kochLammL1ScaleR, kochLammDim, Real.rpow_neg hR.le,
    Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hR _)]

omit [NormedSpace ℝ F]
  [CompleteSpace F]
  [Nontrivial V] in
theorem kochLammSourceZero_sourceCarlesonBound {T : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) :
    SourceCarlesonBound T (A₁ : ℝ≥0∞) f := by
  refine ⟨?_, ?_⟩
  · simpa [kochLammVolume, Euclidean.kochLammVolume] using h.ae
  · intro x R hR hRT
    have hb := h.local_l1 x R hR hRT
    have hs0 : kochLammL1Scale (V := V) R ≠ 0 := by
      exact (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hR (-kochLammDim V))).ne'
    have hsT : kochLammL1Scale (V := V) R ≠ ∞ := ENNReal.ofReal_ne_top
    have hi := (ENNReal.mul_le_iff_le_inv hs0 hsT).mp hb
    rw [kochLammL1Scale_inv (V := V) hR] at hi
    rw [eLpNorm_one_eq_lintegral_enorm h.ae.restrict] at hi
    simpa [sourceCarlesonMass, Euclidean.kochLammCylinder, kochLammCylinder, Euclidean.kochLammVolume, kochLammVolume, mul_comm,
      ofReal_norm] using hi

omit [CompleteSpace F] in
theorem KochLammSourceZero.earlyHeat_norm {T t : ℝ} {A₁ A_q : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceZero T A₁ A_q f) :
    ‖heatEarly0 t f x‖ₑ ≤ earlyHeatC V * (A₁ : ℝ≥0∞) :=
  heatEarly0_norm ht htT f x (kochLammSourceZero_sourceCarlesonBound h)

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end

import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.TimeDependentForcing
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Classical

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem local_unique_strongPair_of_lipschitzOn_closedBall
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T R H P : ℝ} {S : Set X} (hzero : (0 : X) ∈ S)
    (hR : 0 ≤ R) (_hH : 0 ≤ H) (hP : 0 ≤ P)
    (K : X →L[ℝ] Z) (Pproj L : X →L[ℝ] Y)
    (N : ℝ → S → Y) (A B C : ℝ≥0)
    (hN : ∀ᵐ t ∂(timeMeasure T), ∀ v w : S,
      ‖N t v - N t w‖ ≤
        (A : ℝ) * R * ‖(v : X) - (w : X)‖ +
          (B : ℝ) * ‖K ((v : X) - w)‖ +
          (C : ℝ) * (‖(v : X)‖ + ‖(w : X)‖) * ‖K ((v : X) - w)‖)
    (M : timeL2 Y T →L[ℝ] timeL2 X T)
    (hM : ∀ F, ‖M F‖ ≤ H * ‖F‖)
    (hpoint : ∀ F, ∀ᵐ t ∂(timeMeasure T), ‖K (M F t)‖ ≤ P * ‖F‖)
    (u₁ u₂ : timeH1 Y T) (field₁ field₂ : timeL2 X T)
    (force₁ force₂ : timeL2 Y T)
    (htrace : timeH1.trace0 _ T u₁ = timeH1.trace0 _ T u₂)
    (_hlink₁ : Pproj.compLpL 2 (timeMeasure T) field₁ = u₁.toFunL2)
    (_hlink₂ : Pproj.compLpL 2 (timeMeasure T) field₂ = u₂.toFunL2)
    (hpde₁ : timeH1.timeDeriv _ T u₁ = L.compLpL 2 (timeMeasure T) field₁ + force₁)
    (hpde₂ : timeH1.timeDeriv _ T u₂ = L.compLpL 2 (timeMeasure T) field₂ + force₂)
    (hstate₁ : ∀ᵐ t ∂(timeMeasure T), field₁ t ∈ S)
    (hstate₂ : ∀ᵐ t ∂(timeMeasure T), field₂ t ∈ S)
    (hforce₁ : force₁ =ᵐ[timeMeasure T] fun t => N t (aeSetLift hzero field₁ t))
    (hforce₂ : force₂ =ᵐ[timeMeasure T] fun t => N t (aeSetLift hzero field₂ t))
    (hresponse : field₁ - field₂ = M (force₁ - force₂))
    (hsmall : (A : ℝ) * R * H + (B : ℝ) * Real.sqrt T * P +
      (C : ℝ) * P * (‖field₁‖ + ‖field₂‖) < 1) :
    force₁ = force₂ ∧ field₁ = field₂ ∧ u₁ = u₂ := by
  have hforce : force₁ = force₂ := forcing_eq_of_tame hzero hR hP K M hM hpoint N A B C hN
    force₁ force₂ field₁ field₂ hresponse hstate₁ hstate₂ hforce₁ hforce₂ hsmall
  have hfield : field₁ = field₂ := by
    apply sub_eq_zero.mp
    rw [hresponse, hforce, sub_self, map_zero]
  have hu : u₁ = u₂ := by
    apply timeH1.ext
    · exact htrace
    · change timeH1.timeDeriv _ T u₁ = timeH1.timeDeriv _ T u₂
      rw [hpde₁, hpde₂, hfield, hforce]
  exact ⟨hforce, hfield, hu⟩

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

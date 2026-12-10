module

public import DifferentialGeometry.Geometry.Exponential.LocalAddition.Coordinates.VerticalInverse
public import DifferentialGeometry.Analysis.Calculus.SecondDerivative.SectionRecovery

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Exponential.LocalAddition.SecondDerivative

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

noncomputable def secondDerivativeRemainder
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : E → E) (z a b : E) : E :=
  fderiv ℝ (fderiv ℝ (Coordinates.targetCoordinates (I := I) g p)) (z, v z)
    (a, fderiv ℝ v z a) (b, fderiv ℝ v z b)

theorem secondDerivative_section_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : E → E) (z a b : E)
    (hF : ContDiffAt ℝ 2 (Coordinates.targetCoordinates (I := I) g p) (z, v z))
    (hv : ContDiffAt ℝ 2 v z) :
    fderiv ℝ
        (fderiv ℝ (fun x => Coordinates.targetCoordinates (I := I) g p (x, v x))) z a b =
      partialFDeriv₂ (Coordinates.targetCoordinates (I := I) g p) z (v z)
          (fderiv ℝ (fderiv ℝ v) z a b) +
        secondDerivativeRemainder (I := I) g p v z a b := by
  simpa only [secondDerivativeRemainder] using
    sectionCompD2 (Coordinates.targetCoordinates (I := I) g p) v z a b hF hv

theorem inverse_partialFDeriv₂_secondDerivative_sub_remainder
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : E → E) (z a b : E)
    (hF : ContDiffAt ℝ 2 (Coordinates.targetCoordinates (I := I) g p) (z, v z))
    (hv : ContDiffAt ℝ 2 v z)
    (hJ : (partialFDeriv₂
      (Coordinates.targetCoordinates (I := I) g p) z (v z)).IsInvertible) :
    (partialFDeriv₂ (Coordinates.targetCoordinates (I := I) g p) z (v z)).inverse
        (fderiv ℝ
            (fderiv ℝ (fun x => Coordinates.targetCoordinates (I := I) g p (x, v x))) z a b -
          secondDerivativeRemainder (I := I) g p v z a b) =
      fderiv ℝ (fderiv ℝ v) z a b := by
  obtain ⟨r, hr, hrec⟩ :=
    DifferentialGeometry.Analysis.exists_secondDerivative_recovery_on_ball
      (F := Coordinates.targetCoordinates (I := I) g p) (p := z) (x := v z) hF hJ
  have hz : (z, v z) ∈ Metric.closedBall (z, v z) r :=
    Metric.mem_closedBall_self (le_of_lt hr)
  simpa only [secondDerivativeRemainder] using hrec v z a b hz hF hv

theorem exists_secondDerivative_recovery_on_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r > 0,
      IsCompact (Metric.closedBall (Coordinates.zeroCoordinates (I := I) p) r) ∧
      ContinuousOn
        (fun w : E × E =>
          (partialFDeriv₂
            (Coordinates.targetCoordinates (I := I) g p) w.1 w.2).inverse)
        (Metric.closedBall (Coordinates.zeroCoordinates (I := I) p) r) ∧
      ∀ (v : E → E) (z a b : E),
        (z, v z) ∈ Metric.closedBall (Coordinates.zeroCoordinates (I := I) p) r →
        ContDiffAt ℝ 2 (Coordinates.targetCoordinates (I := I) g p) (z, v z) →
        ContDiffAt ℝ 2 v z →
        (partialFDeriv₂ (Coordinates.targetCoordinates (I := I) g p) z (v z)).inverse
            (fderiv ℝ
                (fderiv ℝ
                  (fun x => Coordinates.targetCoordinates (I := I) g p (x, v x))) z a b -
              secondDerivativeRemainder (I := I) g p v z a b) =
          fderiv ℝ (fderiv ℝ v) z a b := by
  obtain ⟨r, hr, hcompact, hinv, hcont⟩ :=
    Coordinates.exists_partialFDeriv₂_targetCoordinates_inverse_on_closedBall (I := I) g p
  refine ⟨r, hr, hcompact, hcont, ?_⟩
  intro v z a b hz hF hv
  have hJ : (partialFDeriv₂ (Coordinates.targetCoordinates (I := I) g p) z (v z)).IsInvertible :=
    hinv (z, v z) hz
  obtain ⟨r', hr', hrec⟩ :=
    DifferentialGeometry.Analysis.exists_secondDerivative_recovery_on_ball
      (F := Coordinates.targetCoordinates (I := I) g p) (p := z) (x := v z) hF hJ
  have hz' : (z, v z) ∈ Metric.closedBall (z, v z) r' :=
    Metric.mem_closedBall_self (le_of_lt hr')
  simpa only [secondDerivativeRemainder] using hrec v z a b hz' hF hv

end DifferentialGeometry.Geometry.Exponential.LocalAddition.SecondDerivative

end

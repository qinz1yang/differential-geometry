module

public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Topology.Manifold.OpenTarget

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Measure

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]

theorem parametricJacobian_subtypeVal (g : SmoothRiemannianMetric I Q)
    (U : TopologicalSpace.Opens Q) (u : ℂ → U) (s : Set ℂ) (z : ℂ)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) s z) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    parametricJacobian (g.restrictOpen U) u s z =
      parametricJacobian g (Subtype.val ∘ u) s z := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  by_cases hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u s z
  · have hv : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I (Subtype.val ∘ u) s z :=
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U) u s z).mpr hu
    have hd := DifferentialGeometry.Topology.mfderivWithin_subtypeVal_comp (J := I) U u s z hu hs
    simp only [parametricJacobian, ite_eq_left hu, ite_eq_left hv]
    rw [hd]
    rfl
  · have hv : ¬ MDifferentiableWithinAt 𝓘(ℝ, ℂ) I (Subtype.val ∘ u) s z :=
      fun h => hu
        ((ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U) u s z).mp h)
    simp only [parametricJacobian, ite_eq_right hu, ite_eq_right hv]

end DifferentialGeometry.Geometry

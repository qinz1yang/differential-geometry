module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Reaction.RicciUpperReaction
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Reaction.PositiveRicciReaction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem ricciUpperBoundReactAt_eq_two_mul_of_ricciDiag
    (g : SmoothRiemannianMetric I M) (x : M)
    (Ric : Tensor02At (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (r1 r2 r3 : ℝ)
    (hdiag : ∀ i j : Fin 3,
      Ric (vec2 (I := I) (basis i) (basis j)) =
        ricciDiag3 r1 r2 r3 i j) :
    ricciUpperBoundReactAt g
        (((1 / 2 : ℝ) * metricTracePair0SAt g Ric) •
          metricTensorField g x - Ric)
        (vec2 (I := I) (basis 0) (basis 0)) =
      2 * (r1 - r2) * (r1 - r3) := by
  classical
  let A : Tensor02At (I := I) (M := M) x :=
    ((1 / 2 : ℝ) * metricTracePair0SAt g Ric) •
      metricTensorField g x - Ric
  have htraceA :
      metricTracePair0SAt g A =
        (1 / 2 : ℝ) * metricTracePair0SAt g Ric := by
    dsimp only [A]
    rw [metricTracePair0SAt_sub, metricTracePair0SAt_smul,
      Analysis.Parabolic.metricTrace_metric3 basis horth]
    ring
  have hrecover :
      metricTracePair0SAt g A • metricTensorField g x - A = Ric := by
    rw [htraceA]
    dsimp only [A]
    abel
  have hcomponents :
      (fun i j : Fin 3 =>
        Ric (vec2 (I := I) (basis i) (basis j))) =
          ricciDiag3 r1 r2 r3 := by
    funext i j
    exact hdiag i j
  have hRm :
      (fun a b c d : Fin 3 =>
        Analysis.Parabolic.rm04OfRic3At g Ric
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) =
        Analysis.Parabolic.standardRmOfRic3 (ricciDiag3 r1 r2 r3) := by
    funext a b c d
    rw [Analysis.Parabolic.rm04OfRic3At_comp_orthonormal basis horth Ric a b c d,
      hcomponents]
  have hnorm := Analysis.Parabolic.ricciNorm3_comp_orthonormal basis horth Ric
  rw [hcomponents] at hnorm
  have htrace := Analysis.Parabolic.metricTrace_comp_orthonormal basis horth Ric
  rw [hcomponents] at htrace
  have hreaction :=
    Analysis.Parabolic.ricciReaction3At_comp_orthonormal basis horth Ric 0 0
  rw [hRm, hcomponents] at hreaction
  have hmetric :
      metricTensorField g x
        (vec2 (I := I) (basis 0) (basis 0)) = 1 := by
    simpa [metricTensorField_apply, vec2,
      DifferentialGeometry.Geometry.Curvature.vec2, delta3]
      using horth 0 0
  change ricciUpperBoundReactAt g A
    (vec2 (I := I) (basis 0) (basis 0)) = _
  dsimp only [ricciUpperBoundReactAt]
  rw [hrecover]
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply]
  rw [hnorm, htrace, hreaction, hmetric, hdiag 0 0]
  norm_num [Analysis.Parabolic.ricciNorm3, Analysis.Parabolic.ricciScal3, Analysis.Parabolic.ricciPresReact, Analysis.Parabolic.ricciSq3,
    Analysis.Parabolic.standardRmOfRic3, ricciDiag3, delta3, Fin.sum_univ_three,
    show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  ring

end DifferentialGeometry.Geometry.Curvature

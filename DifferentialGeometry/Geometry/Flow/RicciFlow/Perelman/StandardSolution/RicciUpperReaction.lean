module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Reaction.RicciUpperReaction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.NonnegativeCurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.PositiveRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic

public section

open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private theorem raw_reaction_of_realization
    (N : Tensor02ReactionAt (I := I) (M := M))
    (t : ℝ) (g : SmoothRiemannianMetric I M)
    (A : RawTwoTensorField (I := I) (M := M)) (x : M)
    (hbilin : TwoTensorBilinearAt (I := I) (M := M) A x)
    (hsymm : TwoTensorSymmetricAt (I := I) (M := M) A x)
    (B : Tensor02At (I := I) (M := M) x)
    (hB : Tensor02RealizesRawAt (I := I) (M := M) A x B)
    (v w : TangentSpace I x) :
    DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm N t g A x v w =
      N t g x B (vec2 (I := I) v w) := by
  have hBsym :
      Tensor02RealizesRawAt (I := I) (M := M)
        (rawSym2 (I := I) (M := M) A) x B := by
    intro u z
    rw [rawSym2_eq_of_symm hsymm]
    exact hB u z
  have hreal :=
    tensor02OfRawAt_realizes (I := I) (M := M)
      (rawSym2 (I := I) (M := M) A) x
      (rawSym2_bilin (I := I) (M := M) hbilin)
  have hident := tensor02_realizes_ext hreal hBsym
  rw [DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_eval_of_bilin
    N t g A x hbilin v w, hident]

theorem ricci_upper_bound_reaction_in_eigenframe
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.metric t) x basis)
    (r1 r2 r3 : ℝ)
    (hdiag : ∀ i j : Fin 3,
      S.ricciAt t x (vec2 (I := I) (basis i) (basis j)) =
        ricciDiag3 r1 r2 r3 i j) :
    ricciUpperBoundReact (I := I) (M := M)
        t (S.metric t)
        (twoTensorSecToFamily (I := I) (M := M)
          (ricciUpperBoundSec S) t)
        x (basis 0) (basis 0) =
      2 * (r1 - r2) * (r1 - r3) := by
  have hraw :
      ricciUpperBoundReact (I := I) (M := M)
          t (S.metric t)
          (twoTensorSecToFamily (I := I) (M := M)
            (ricciUpperBoundSec S) t)
          x (basis 0) (basis 0) =
        ricciUpperBoundReactAt (S.metric t)
          (ricciUpperBoundSec S t x)
          (vec2 (I := I) (basis 0) (basis 0)) := by
    apply raw_reaction_of_realization
      (fun _t g _x A => ricciUpperBoundReactAt g A)
      t (S.metric t)
      (twoTensorSecToFamily (I := I) (M := M)
        (ricciUpperBoundSec S) t)
      x
      (twoTensorSecToFamily_bilin
        (I := I) (M := M) (ricciUpperBoundSec S) t x)
      ((ricci_upper_bound_sec_symm S Set.univ)
        t (Set.mem_univ t) x)
      (ricciUpperBoundSec S t x)
    intro v w
    rfl
  have hA :
      ricciUpperBoundSec S t x =
        (((1 / 2 : ℝ) *
          metricTracePair0SAt (S.metric t) (S.ricciAt t x)) •
            metricTensorField (S.metric t) x - S.ricciAt t x) := by
    rw [ricci_upper_bound_sec_at_point, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply]
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  rw [hraw, hA]
  exact ricciUpperBoundReactAt_eq_two_mul_of_ricciDiag
    (S.metric t) x (S.ricciAt t x) basis horth r1 r2 r3 hdiag

theorem exists_ordered_ricci_frame_upper_bound_reaction
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    ∃ basis : Module.Basis (Fin 3) ℝ (TangentSpace I x),
      ∃ r1 r2 r3 : ℝ,
        OrthonormalBasisAt (I := I) (S.metric t) x basis ∧
        r2 ≤ r1 ∧ r3 ≤ r2 ∧
        (∀ i j : Fin 3,
          S.ricciAt t x (vec2 (I := I) (basis i) (basis j)) =
            ricciDiag3 r1 r2 r3 i j) ∧
        ricciUpperBoundReact (I := I) (M := M)
            t (S.metric t)
            (twoTensorSecToFamily (I := I) (M := M)
              (ricciUpperBoundSec S) t)
            x (basis 0) (basis 0) =
          2 * (r1 - r2) * (r1 - r3) ∧
        0 ≤ ricciUpperBoundReact (I := I) (M := M)
          t (S.metric t)
          (twoTensorSecToFamily (I := I) (M := M)
            (ricciUpperBoundSec S) t)
          x (basis 0) (basis 0) := by
  have hsymm : RicciSymAt (I := I) (S.ricciAt t x) := by
    intro v w
    exact S.ricciAt_symm t x v w
  obtain ⟨basis, r1, r2, r3, horth, h21, h32, hdiag⟩ :=
    ricciEigen3_ordered (S.metric t) (S.ricciAt t x) hdim hsymm
  have hcomponents : ∀ i j : Fin 3,
      S.ricciAt t x (vec2 (I := I) (basis i) (basis j)) =
        ricciDiag3 r1 r2 r3 i j := by
    intro i j
    simpa only [ricciCompAt_apply] using hdiag.2 i j
  have heq := ricci_upper_bound_reaction_in_eigenframe
    S t x basis horth r1 r2 r3 hcomponents
  refine ⟨basis, r1, r2, r3, horth, h21, h32, hcomponents, heq, ?_⟩
  rw [heq]
  exact mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr h21))
    (sub_nonneg.mpr (h32.trans h21))

end DifferentialGeometry.RicciFlow

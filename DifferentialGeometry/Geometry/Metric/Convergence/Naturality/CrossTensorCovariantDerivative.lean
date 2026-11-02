import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.Pullback

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

section Slots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance tensorJetSlotsC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance tensorJetSlotsC2 : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (by decide)

private theorem tensorJet_succ_smooth_slots
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (a : ℕ) (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (V : Fin (a + 2) → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    covDerivOfField g A (a + 1) x (Fin.cons (X x) (fun q => V q x)) =
      mvfderiv (I := I) (fun y => covDerivOfField g A a y (fun q => V q y)) x (X x) -
        ∑ p : Fin (a + 2), covDerivOfField g A a x
          (Function.update (fun q => V q x) p
            ((leviCivitaConnectionOfMetric g) (fun y => V p y) x (X x))) := by
  rw [covDerivOfField_succ, metricCovDerivStep_apply, totalNabla0SFun_apply_section]
  exact nabla0SFun_eval_smooth_slots (leviCivitaConnectionOfMetric g) X V
    (covDerivOfField g A a) x

end Slots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private local instance tensorJetSourceC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance tensorJetSourceC2 : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance tensorJetTargetC1 : IsManifold J 1 N :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance tensorJetTargetC2 : IsManifold J 2 N :=
  IsManifold.of_le (n := ∞) (by decide)

theorem covDerivOfField_pullbackCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (B : Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (hAB : ∀ x : M, ∀ v : Fin 2 → TangentSpace I x,
      A x v = B (Phi x) (fun q => mfderiv I J Phi x (v q))) :
    ∀ a : ℕ, ∀ x : M, ∀ v : Fin (a + 2) → TangentSpace I x,
      covDerivOfField (DifferentialGeometry.Diffeomorph.pullbackMetricCross g Phi) A a x v =
        covDerivOfField g B a (Phi x) (fun q => mfderiv I J Phi x (v q)) := by
  exact DifferentialGeometry.Geometry.Connection.covDerivOfField_pullbackMetricCross
    g Phi A B hAB

theorem tensor02CovDerivNormWith_pullbackCross [SigmaCompactSpace M]
    (gcov gnorm : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (B : Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (hAB : ∀ x : M, ∀ v : Fin 2 → TangentSpace I x,
      A x v = B (Phi x) (fun q => mfderiv I J Phi x (v q))) (a : ℕ) (x : M) :
    tensor02CovDerivNormWith a A
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross gcov Phi)
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross gnorm Phi) x =
      tensor02CovDerivNormWith a B gcov gnorm (Phi x) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
    (DifferentialGeometry.Diffeomorph.pullbackMetricCross gnorm Phi) x
  unfold tensor02CovDerivNormWith
  rw [tensor02_cov_deriv_eq_cov_deriv_of_field, tensor02_cov_deriv_eq_cov_deriv_of_field]
  congr 1
  exact normSq0S_pullbackCross_eval_of_orthonormal gnorm Phi x (a + 2) basis hON
    _ _ (covDerivOfField_pullbackCross gcov Phi A B hAB a x)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

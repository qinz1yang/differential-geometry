module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pointwise
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm

@[expose] public section

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

noncomputable def curvCovDerivStep
    (g : SmoothRiemannianMetric I M) (a : Nat)
    (A :
      Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 4)) :
    Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 5) := by
  haveI : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  haveI : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  haveI : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  let cov := DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := M) g
  let hcov := DifferentialGeometry.Geometry.Curvature.metricCov_smooth (I := I) (M := M) g
  let hreg :=
    Tensor0SBundle.totalNabla0S_regularity (E := E) (H := H)
      (I := I) (M := M) (a + 4) cov hcov A
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, cov, hcov, hreg]
    using
      Tensor0SBundle.totalNabla0S (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (a + 4) cov A hreg

noncomputable def curvCovDeriv
    (g : SmoothRiemannianMetric I M) :
    (k : Nat) ->
      Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (k + 4) :=
  Nat.rec
    (motive := fun k : Nat =>
      Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (k + 4))
    (by
      haveI : IsManifold I 1 M :=
        IsManifold.of_le (I := I) (M := M) (n := ∞)
          (by decide : (1 : WithTop ℕ∞) ≤ ∞)
      haveI : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
        change IsManifold I ∞ M
        infer_instance
      exact DifferentialGeometry.Geometry.Curvature.metricRm04 (I := I) (M := M) g)
    (fun k A =>
      by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          curvCovDerivStep (I := I) g k A)

omit [SigmaCompactSpace M] in
theorem curvCovDeriv_succ
    (g : SmoothRiemannianMetric I M) (k : Nat) :
    curvCovDeriv (I := I) (M := M) g (k + 1) =
      curvCovDerivStep (I := I) g k
        (curvCovDeriv (I := I) (M := M) g k) :=
  rfl

private def curvEquiv : (m : Nat) → Fin (4 + m) ≃ Fin (m + 4)
  | 0 => Equiv.refl _
  | (m + 1) => frontExtendEquiv (curvEquiv m)

omit [SigmaCompactSpace M] in
private theorem curv_apply_iterCov
    (g : SmoothRiemannianMetric I M) :
    ∀ (m : Nat) (x : M) (v : Fin (m + 4) → TangentSpace I x),
      curvCovDeriv (I := I) (M := M) g m x v =
        (ContinuousMultilinearMap.domDomCongr (curvEquiv m)
          ((iterCov (I := I) g 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04
              (I := I) (M := M) g) m) x)) v := by
  intro m
  induction m with
  | zero =>
      intro x v
      rfl
  | succ m ih =>
      intro x v
      have hfield :
          curvCovDeriv (I := I) (M := M) g m =
            MultilinearSection.domDomCongr
              (𝕜 := Real) (F := E) (IB := I) (E := TangentSpace I)
              (∞ : WithTop ℕ∞) (curvEquiv m)
              (iterCov (I := I) g 4
                (DifferentialGeometry.Geometry.Curvature.metricRm04
                  (I := I) (M := M) g) m) := by
        refine DFunLike.ext _ _ (fun y => ?_)
        refine ContinuousMultilinearMap.ext (fun w => ?_)
        exact ih y w
      have hstep :
          curvCovDerivStep (I := I) g m
              (curvCovDeriv (I := I) (M := M) g m) =
            covStep (I := I) g (m + 4)
              (curvCovDeriv (I := I) (M := M) g m) := by
        refine DFunLike.ext _ _ (fun y => ?_)
        rw [covStep_apply]
        rfl
      calc
        curvCovDeriv (I := I) (M := M) g (m + 1) x v =
            curvCovDerivStep (I := I) g m
              (curvCovDeriv (I := I) (M := M) g m) x v :=
          congrArg (fun A => A x v)
            (curvCovDeriv_succ (I := I) (M := M) g m)
        _ = covStep (I := I) g (m + 4)
              (curvCovDeriv (I := I) (M := M) g m) x v :=
          congrArg (fun A => A x v) hstep
        _ = covStep (I := I) g (m + 4)
              (MultilinearSection.domDomCongr
                (𝕜 := Real) (F := E) (IB := I) (E := TangentSpace I)
                (∞ : WithTop ℕ∞) (curvEquiv m)
                (iterCov (I := I) g 4
                  (DifferentialGeometry.Geometry.Curvature.metricRm04
                    (I := I) (M := M) g) m)) x v :=
          congrArg (fun A => covStep (I := I) g (m + 4) A x v) hfield
        _ = (MultilinearSection.domDomCongr
              (𝕜 := Real) (F := E) (IB := I) (E := TangentSpace I)
              (∞ : WithTop ℕ∞) (frontExtendEquiv (curvEquiv m))
              (covStep (I := I) g (4 + m)
                (iterCov (I := I) g 4
                  (DifferentialGeometry.Geometry.Curvature.metricRm04
                    (I := I) (M := M) g) m))) x v :=
          congrArg (fun A => A x v)
            (covStep_domDomCongr (I := I) g (curvEquiv m) _)
        _ = (ContinuousMultilinearMap.domDomCongr (curvEquiv (m + 1))
              ((iterCov (I := I) g 4
                (DifferentialGeometry.Geometry.Curvature.metricRm04
                  (I := I) (M := M) g) (m + 1)) x)) v := by
          rfl

omit [SigmaCompactSpace M] in
theorem curvCovDeriv_normSq_eq
    (g : SmoothRiemannianMetric I M) (m : Nat) (x : M) :
    normSq0S (I := I) g x (m + 4) (curvCovDeriv (I := I) (M := M) g m x) =
      normSq0S (I := I) g x (4 + m)
        ((iterCov (I := I) g 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04
            (I := I) (M := M) g) m) x) := by
  classical
  have hfiber :
      curvCovDeriv (I := I) (M := M) g m x =
        ContinuousMultilinearMap.domDomCongr (curvEquiv m)
          ((iterCov (I := I) g 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04
              (I := I) (M := M) g) m) x) := by
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    exact curv_apply_iterCov (I := I) (M := M) g m x v
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv :
      MetricInverseInBasis (I := I) g x basis
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h' i j
  rw [hfiber]
  exact normSq0S_domDomCongr (I := I) g x basis hinv (curvEquiv m)
    ((iterCov (I := I) g 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04
        (I := I) (M := M) g) m) x)

section PointwiseCurvature

variable [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless]

omit [SigmaCompactSpace M] [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem curvZero_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    curvCovDeriv (I := I) (M := M) g 0 x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) =
      g.inner x W
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          x X Y Z) := by
  rw [show curvCovDeriv (I := I) (M := M) g 0 =
      DifferentialGeometry.Geometry.Curvature.metricRm04 (I := I) (M := M) g from rfl]
  rw [DifferentialGeometry.Geometry.Curvature.metricRm04_apply]
  change
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
        g
        (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := M) g)
        (DifferentialGeometry.Geometry.Curvature.metricCov_smooth
          (I := I) (M := M) g) x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) =
      _
  rw [DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_const]
  let :
      CovariantDerivative.ContMDiffCovariantDerivative
        (DifferentialGeometry.Geometry.Curvature.metricCov
          (I := I) (M := M) g) ∞ :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative
      (I := I) (M := M) g
  rw [DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
    (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := M) g)
    (DifferentialGeometry.Geometry.Curvature.metricCov_smooth
      (I := I) (M := M) g) x X Y Z]
  rfl

omit [SigmaCompactSpace M] [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem curvOne_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (D X Y Z W : TangentSpace I x) :
    curvCovDeriv (I := I) (M := M) g 1 x
        (DifferentialGeometry.Geometry.Curvature.vec5 (I := I) D X Y Z W) =
      g.inner x W
        (DifferentialGeometry.Geometry.Curvature.nablaRiemannOp
          (I := I) g x D X Y Z) := by
  simpa [curvCovDeriv, curvCovDerivStep,
    DifferentialGeometry.Geometry.Curvature.metricCov,
    DifferentialGeometry.Geometry.Curvature.metricRm04] using
    (DifferentialGeometry.Geometry.Curvature.nablaRm04_apply
      (I := I) g x D X Y Z W)

end PointwiseCurvature

noncomputable def curvDerivNormSq
    (k : Nat) (g : SmoothRiemannianMetric I M) (x : M) : Real :=
  Tensor0SBundle.normSq0S (I := I) g x (k + 4)
    (curvCovDeriv (I := I) (M := M) g k x)

noncomputable def curvDerivNorm
    (k : Nat) (g : SmoothRiemannianMetric I M) (x : M) : Real :=
  Real.sqrt (curvDerivNormSq (I := I) (M := M) k g x)

omit [SigmaCompactSpace M] in
theorem curv_apply_le
    (g : SmoothRiemannianMetric I M) (k : Nat) (x : M)
    (v : Fin (k + 4) -> TangentSpace I x) :
    |curvCovDeriv (I := I) (M := M) g k x v| <=
      curvDerivNorm (I := I) (M := M) k g x *
        ∏ a : Fin (k + 4), Real.sqrt (g.inner x (v a) (v a)) := by
  simpa [curvDerivNorm, curvDerivNormSq] using
    (Tensor0SBundle.abs_apply_le_sqrt_normSq_mul_prod (I := I) g x (k + 4)
      (curvCovDeriv (I := I) (M := M) g k x) v)

end CheegerGromovCompactness
end DifferentialGeometry

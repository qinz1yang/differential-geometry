module

public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.Pullback
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Sections
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

theorem ricCovTower_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (s : ℕ) (x : M)
    (slots : Fin (2 + s) → TangentSpace I x) :
    Bounds.ricCovTower (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) s x slots
      = Bounds.ricCovTower (I := I) g g s (Φ x)
          (fun q => mfderiv I I (Φ : M → N) x (slots q)) := by
  classical
  let gpb : SmoothRiemannianMetric I M := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ
  have hinnerM : ∀ (h : SmoothRiemannianMetric I M) (y : M)
      (X Y Z W : TangentSpace I y),
      metricRm04StandardAt (I := I) h y X Y Z W =
        h.inner y W (riemannOp (cov := leviCivitaConnection (I := I) h) y X Y Z) := by
    intro h y X Y Z W
    rw [metricRm04StandardAt_apply,
      show metricRm04At (I := I) h y =
          riemannCurvature04At h (metricCov (I := I) h) (metricCov_smooth (I := I) h) y from rfl,
      riemannCurvature04At_apply_const]
    have : CovariantDerivative.ContMDiffCovariantDerivative (metricCov (I := I) h) ∞ :=
      leviCivitaConnection_contMDiffCovariantDerivative h
    rw [connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov (I := I) h)
        (metricCov_smooth (I := I) h) y X Y Z,
      show riemannOp (cov := metricCov (I := I) h) y X Y Z =
          riemannOp (cov := leviCivitaConnection (I := I) h) y X Y Z from rfl]
  have hinnerN : ∀ (h : SmoothRiemannianMetric I N) (y : N)
      (X Y Z W : TangentSpace I y),
      metricRm04StandardAt (I := I) h y X Y Z W =
        h.inner y W (riemannOp (cov := leviCivitaConnection (I := I) h) y X Y Z) := by
    intro h y X Y Z W
    rw [metricRm04StandardAt_apply,
      show metricRm04At (I := I) h y =
          riemannCurvature04At h (metricCov (I := I) h) (metricCov_smooth (I := I) h) y from rfl,
      riemannCurvature04At_apply_const]
    have : CovariantDerivative.ContMDiffCovariantDerivative (metricCov (I := I) h) ∞ :=
      leviCivitaConnection_contMDiffCovariantDerivative h
    rw [connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov (I := I) h)
        (metricCov_smooth (I := I) h) y X Y Z,
      show riemannOp (cov := metricCov (I := I) h) y X Y Z =
          riemannOp (cov := leviCivitaConnection (I := I) h) y X Y Z from rfl]
  have hsecM : ∀ (h : SmoothRiemannianMetric I M) (y : M) (v w : TangentSpace I y),
      CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnection (I := I) h)
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) h) y (vec2 v w)
        = ricciTensor (I := I) h y v w := by
    intro h y v w
    rw [CovariantDerivative.ricciSection_apply]
    exact metricRicciAt_apply_eq_ricciTensor (I := I) h y v w
  have hsecN : ∀ (h : SmoothRiemannianMetric I N) (y : N) (v w : TangentSpace I y),
      CovariantDerivative.ricciSection (I := I) (M := N)
          (leviCivitaConnection (I := I) h)
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) h) y (vec2 v w)
        = ricciTensor (I := I) h y v w := by
    intro h y v w
    rw [CovariantDerivative.ricciSection_apply]
    exact metricRicciAt_apply_eq_ricciTensor (I := I) h y v w
  have hAB : ∀ (y : M) (v : Fin 2 → TangentSpace I y),
      CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnection (I := I) gpb)
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) gpb) y v
        = CovariantDerivative.ricciSection (I := I) (M := N)
            (leviCivitaConnection (I := I) g)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g) (Φ y)
            (fun q : Fin 2 => mfderiv I I (Φ : M → N) y (v q)) := by
    intro y v
    have hL := hsecM gpb y (v 0) (v 1)
    have hR := hsecN g (Φ y) (mfderiv I I (Φ : M → N) y (v 0))
      (mfderiv I I (Φ : M → N) y (v 1))
    have hpb : ricciTensor (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)
        y (v 0) (v 1) =
        ricciTensor (I := I) g (Φ y)
          (mfderiv I I (Φ : M → N) y (v 0))
          (mfderiv I I (Φ : M → N) y (v 1)) := by
      obtain ⟨B, hB⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) y
      have hB' : ∀ i j, g.inner (Φ y)
            (mfderiv I I (Φ : M → N) y (B i))
            (mfderiv I I (Φ : M → N) y (B j)) =
          if i = j then (1 : ℝ) else 0 := by
        intro i j
        rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I) g Φ y (B i) (B j)]
        exact hB i j
      rw [ricciTensor_eq_orthonormal_trace (I := I)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) y (v 0) (v 1)
            (fun i => B i) hB,
          ricciTensor_eq_orthonormal_trace (I := I) g (Φ y)
            (mfderiv I I (Φ : M → N) y (v 0))
            (mfderiv I I (Φ : M → N) y (v 1))
            (fun i => mfderiv I I (Φ : M → N) y (B i)) hB']
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [(DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ).symm y
            (riemannOp (cov := leviCivitaConnection (I := I)
              (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)) y (B i) (v 0) (v 1)) (B i),
          ← hinnerM (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) y (B i) (v 0) (v 1) (B i),
          metricRm04Standard_pullback (I := I) g Φ y (B i) (v 0) (v 1) (B i),
          hinnerN g (Φ y) (mfderiv I I (Φ : M → N) y (B i))
            (mfderiv I I (Φ : M → N) y (v 0))
            (mfderiv I I (Φ : M → N) y (v 1))
            (mfderiv I I (Φ : M → N) y (B i)),
          g.symm (Φ y) (mfderiv I I (Φ : M → N) y (B i))
            (riemannOp (cov := leviCivitaConnection (I := I) g) (Φ y)
              (mfderiv I I (Φ : M → N) y (B i))
              (mfderiv I I (Φ : M → N) y (v 0))
              (mfderiv I I (Φ : M → N) y (v 1)))]
    rw [show vec2 (I := I) (v 0) (v 1) = v from by
      funext i; fin_cases i <;> rfl] at hL
    rw [show vec2 (I := I) (mfderiv I I (Φ : M → N) y (v 0))
              (mfderiv I I (Φ : M → N) y (v 1))
            = (fun q : Fin 2 => mfderiv I I (Φ : M → N) y (v q)) from by
      funext i; fin_cases i <;> rfl] at hR
    rw [hL, hpb, ← hR]
  have hpb := covDerivOfField_pullbackMetricCross (I := I) (J := I) g Φ
    (CovariantDerivative.ricciSection (I := I) (M := M)
      (leviCivitaConnection (I := I) gpb)
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) gpb))
    (CovariantDerivative.ricciSection (I := I) (M := N)
      (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g))
    hAB s x (slots ∘ (acEquiv s).symm)
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric (I := I) g Φ] at hpb
  rw [covDerivOfField_apply_eq_iterCov, covDerivOfField_apply_eq_iterCov] at hpb
  have e1 : (slots ∘ ⇑(acEquiv s).symm) ∘ ⇑(acEquiv s) = slots := by
    funext i; simp [Function.comp, Equiv.symm_apply_apply]
  have e2 : (fun q => mfderiv I I (Φ : M → N) x ((slots ∘ ⇑(acEquiv s).symm) q))
        ∘ ⇑(acEquiv s)
      = fun q => mfderiv I I (Φ : M → N) x (slots q) := by
    funext i; simp [Function.comp, Equiv.symm_apply_apply]
  rw [e1, e2] at hpb
  exact hpb

end DifferentialGeometry.Geometry.Curvature

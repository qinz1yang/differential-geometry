module

public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Manifold Topology ContDiff ENNReal

open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.CheegerGromovCompactness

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
    ricCovTower (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ)
        (Diffeomorph.pullbackMetric (I := I) g Φ) s x slots
      = ricCovTower (I := I) g g s (Φ x)
          (fun q => mfderiv I I (Φ : M → N) x (slots q)) := by
  have hpb := covDerivOfField_pullback (I := I) g Φ
    (CovariantDerivative.ricciSection (I := I)
      (leviCivitaConnection (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ))
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I)
        (Diffeomorph.pullbackMetric (I := I) g Φ)))
    (CovariantDerivative.ricciSection (I := I)
      (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g))
    (ricciSection_pullback (I := I) g Φ) s x (slots ∘ (acEquiv s).symm)
  rw [covDerivOfField_apply_eq_iterCov, covDerivOfField_apply_eq_iterCov] at hpb
  have e1 : (slots ∘ ⇑(acEquiv s).symm) ∘ ⇑(acEquiv s) = slots := by
    funext i; simp [Function.comp, Equiv.symm_apply_apply]
  have e2 : (fun q => mfderiv I I (Φ : M → N) x ((slots ∘ ⇑(acEquiv s).symm) q))
        ∘ ⇑(acEquiv s)
      = fun q => mfderiv I I (Φ : M → N) x (slots q) := by
    funext i; simp [Function.comp, Equiv.symm_apply_apply]
  rw [e1, e2] at hpb
  exact hpb

end Curvature
end Geometry
end DifferentialGeometry

namespace DifferentialGeometry
namespace CheegerGromovCompactness

theorem ricCovTower_normSq0S_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (s : ℕ) (x : M) :
    Tensor0SBundle.normSq0S (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ) x (2 + s)
        (ricCovTower (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ)
          (Diffeomorph.pullbackMetric (I := I) g Φ) s x)
      = Tensor0SBundle.normSq0S (I := I) g (Φ x) (2 + s)
          (ricCovTower (I := I) g g s (Φ x)) := by
  obtain ⟨B, hB⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (Diffeomorph.pullbackMetric (I := I) g Φ) x
  exact normSq0S_pullback_eval_of_orthonormal (I := I) g Φ x (2 + s) B hB
    (ricCovTower (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ)
      (Diffeomorph.pullbackMetric (I := I) g Φ) s x)
    (ricCovTower (I := I) g g s (Φ x))
    (fun slots => ricCovTower_pullback (I := I) g Φ s x slots)

end CheegerGromovCompactness
end DifferentialGeometry

end

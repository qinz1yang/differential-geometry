module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section


noncomputable section

open Set Function Filter Bundle Manifold
open scoped Manifold Topology ContDiff ENNReal


namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]


omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem movingShiBoundOn_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (gSeq : ℕ → ℝ → SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (U : Set N) (β ψ : ℝ) (Nord : ℕ) (KShi : ℝ) (V : Set M)
    (hV : ∀ x ∈ V, Φ x ∈ U)
    (hShi : Bounds.Ricci.MovingShiBoundOn (I := I) U β ψ gSeq Nord KShi) :
    Bounds.Ricci.MovingShiBoundOn (I := I) V β ψ
      (fun i t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ) Nord KShi := by
  intro s hs i t ht x hx
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricCovTower_normSq0S_pullback (I := I) (gSeq i t) Φ s x]
  exact hShi s hs i t ht (Φ x) (hV x hx)


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi

end

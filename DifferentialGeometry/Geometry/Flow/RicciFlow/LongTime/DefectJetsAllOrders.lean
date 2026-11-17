module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DefectJetsLandau
public import DifferentialGeometry.Analysis.Estimates.DiscreteLandau

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

section Concrete

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
theorem defectJet_small_all_orders {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (h : SmoothRiemannianMetric I M)
    (R : Set ℝ) (hR : ∀ r ∈ R, 0 < r) (K : ℕ → Set M) (hKm : ∀ j, K (j + 1) ⊆ K j) (N : ℕ)
    {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hstep : ∀ j, j < N → ∀ r ∈ R, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      (∀ x ∈ K j, Real.sqrt (normSq0S h x (j + 2) (defectJet S h j r x)) ≤ α) →
      (∀ x ∈ K j, Real.sqrt (normSq0S h x (j + 2 + 2) (defectJet S h (j + 2) r x)) ≤ β) →
      ∀ x ∈ K (j + 1),
        Real.sqrt (normSq0S h x (j + 1 + 2) (defectJet S h (j + 1) r x)) ≤
          C * (Real.sqrt (α * β) + α))
    (hcrude : ∀ j ≤ N + 1, ∀ r ∈ R, ∀ x ∈ K 0,
      Real.sqrt (normSq0S h x (j + 2) (defectJet S h j r x)) ≤ B * r)
    (η : ℝ) (hη : 0 < η) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ((∀ r ∈ R, ∀ x ∈ K 0, Real.sqrt (normSq0S h x (0 + 2) (defectJet S h 0 r x)) ≤ η₀ * r) →
      ∀ j ≤ N, ∀ x ∈ K N, ∀ r ∈ R,
        Real.sqrt (normSq0S h x (j + 2) (defectJet S h j r x)) ≤ η * r) :=
  DifferentialGeometry.Analysis.landau_small_all (fun j r x => Real.sqrt (normSq0S h x (j + 2) (defectJet S h j r x)))
    R hR K hKm N hC hB hstep hcrude η hη

end Concrete

end DifferentialGeometry.RicciFlow.LongTime

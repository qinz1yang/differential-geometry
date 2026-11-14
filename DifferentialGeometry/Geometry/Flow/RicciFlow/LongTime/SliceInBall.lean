module

public import DifferentialGeometry.Geometry.Hyperbolic.IsotopyBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_slice_in_ball (H : FiniteVolumeHyperbolicModel.{u}) {T : ℝ} (hT : 0 < T)
    (ρ : ℕ → ℝ) (hρm : Monotone ρ) (hρ : Tendsto ρ atTop atTop)
    (Ω : TopologicalSpace.Opens (ℝ × H.Carrier))
    (hΩ : ∀ m : ℕ, ∃ τ : ℝ, ∀ t, τ < t →
      riemannianBallOf H.metric H.basepoint m ⊆ sourceSlice Ω t) :
    ∃ Ω'' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω'' ≤ Ω ∧
      (∀ m : ℕ, ∃ τ : ℝ, ∀ t, τ < t →
        riemannianBallOf H.metric H.basepoint m ⊆ sourceSlice Ω'' t) ∧
      ∀ t, T ≤ t → (sourceSlice Ω'' t : Set H.Carrier) ⊆
        riemannianBallOf H.metric H.basepoint (ρ (dyadicIndex T t)) := by
  let Ub : ℕ → TopologicalSpace.Opens H.Carrier := fun j =>
    ⟨riemannianBallOf H.metric H.basepoint (ρ j), isOpen_riemannianBallOf H _⟩
  let Ωe := exhaustionSpaceTime Ub (fun j => dyadicTime T j)
  refine ⟨Ω ⊓ Ωe, inf_le_left, ?_, ?_⟩
  · intro m
    obtain ⟨τ, hτ⟩ := hΩ m
    obtain ⟨N, hN⟩ := exists_exhaustionIndex hρ m
    refine ⟨max τ (dyadicTime T N), fun t ht p hp => ?_⟩
    refine ⟨hτ t ((le_max_left _ _).trans_lt ht) hp, ?_⟩
    exact exhaustionSpaceTime_contains Ub (fun j => dyadicTime T j) N
      ((le_max_right _ _).trans_lt ht)
      (riemannianBallOf_mono _ _ (hN N le_rfl) hp)
  · intro t ht p hp
    have hp2 : (t, p) ∈ ⋃ n, Ioi (dyadicTime T n) ×ˢ (Ub n : Set H.Carrier) := hp.2
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp2
    exact riemannianBallOf_mono _ _ (hρm (le_dyadicIndex hT j hj.1.le)) hj.2

end DifferentialGeometry.RicciFlow.LongTime

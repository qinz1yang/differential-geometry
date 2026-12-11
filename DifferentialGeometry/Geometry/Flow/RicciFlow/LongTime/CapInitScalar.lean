module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialWindowBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Curvature.ScalarPullback
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold Manifold
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem window_init_scalar :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ}
        {m : ℕ} {ζ : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (D : ℝ) (hDD : D ≤ Dbig),
        ζ ≤ ε₁ → 2 ≤ m → ∀ z : StaticCap.standardCapWindow D, ‖z.val‖ < D →
          1 / 2 ≤ metricScalarAt (w.windowMetric.restrictOpenOfSubset
            (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from
              fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1)))) z := by
  obtain ⟨ε₁, hε₁, hb⟩ := Surgery.StandardCap.exists_uniform_window_scalar_lower_bound
  refine ⟨ε₁, hε₁, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w D hDD hζ hm z hz
  rw [metricScalarAt_restrictOpenOfSubset]
  exact hb w hζ hm _ (by simpa using hz.trans_le hDD)

theorem incoming_comp_isLocalDiffeo {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    (H : EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (Ξ : M → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞs : IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Ξ)
    (hΞ : IsLocalDiffeomorph Background.ThreeModel Background.ThreeModel ∞ Ξ) :
    IsLocalDiffeomorph Background.ThreeModel Background.ThreeModel ∞ (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) ∧
      Function.Injective (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) :=
  ⟨isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) hΞ,
    (H.backwardSurvivorIncomingMap_injective first last hle G).comp hΞs.isEmbedding.injective⟩

end DifferentialGeometry.RicciFlow.LongTime

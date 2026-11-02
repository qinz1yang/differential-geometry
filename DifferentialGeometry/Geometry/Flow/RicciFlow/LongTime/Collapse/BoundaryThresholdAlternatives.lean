import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindingsIdx
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceAssignment
import DifferentialGeometry.Geometry.Collapse.BoundaryStandingSequenceMonotonicity
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevelThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundarySequenceAssignment

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence.conn

theorem exists_standing_tail_with_boundaryMemberOutput_and_curvature_bounds (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ hδ₁ : δ₁ ≤ (bdryThresholds K hK A hA).δStar,
      ∀ (E : BoundaryEarlyChoices K hK A hA) (S : BoundaryStandingSequence K A δ₁),
      ∃ V : ℝ, ∃ R : BoundaryRegisterOver E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
        Nonempty (BoundaryMemberOutput (S.mono hδ₁) n R) ∧
        ∀ p : (S.W n).Carrier,
          ENNReal.ofReal (2 * n * firstVolumeScale (S.g n) p (n : ℝ)⁻¹) <
              curvatureRadius (S.g n) p ∧
          ∀ {C w : ℝ}, C < n → (n : ℝ)⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
            ∀ k ≤ K, ∀ q ∈ riemannianBallOf (S.g n) p (C * firstVolumeScale (S.g n) p w),
              curvatureDerivativeNorm (S.g n) k q ≤
                boundaryDerivativeConstant A K C w *
                  (firstVolumeScale (S.g n) p w ^ (k + 2))⁻¹ := by
  obtain ⟨δS, hδS, h4⟩ := standing_inequality_and_derivative_bounds_succ.{0}
  have hΘ := (bdryThresholds K hK A hA).δStar_pos
  refine ⟨min (bdryThresholds K hK A hA).δStar δS, lt_min hΘ hδS, min_le_left _ _,
    fun E S => ?_⟩
  obtain ⟨V, R, n₀, hR⟩ := exists_boundarySequenceAssignment E (S.mono (min_le_left _ _))
  have hstd := h4 S.δ₀_pos (S.δ₀_le.trans (min_le_right _ _)) K (by omega) A S.W S.g S.B S.coll
    S.der
  refine ⟨V, R, max n₀ 3, fun n hn => ⟨hR n (le_of_max_le_left hn), fun p => ?_⟩⟩
  exact hstd n (le_of_max_le_right hn) p

theorem good_threshold_or_counterexample_sequence (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w)
    (Good : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
      NearlyCuspidalBoundary W g K w → Prop) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          Good W g w₀ B) ∨
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ hδ₁ : δ₁ ≤ (bdryThresholds K hK A hA).δStar,
      ∃ S : BoundaryStandingSequence K A δ₁, S.δ₀ = δ₁ ∧
        (∀ n, ¬ Good (S.W n) (S.g n) (boundaryCounterexampleRatio S.δ₀ (n + 1)) (S.B n)) ∧
        ∀ E : BoundaryEarlyChoices K hK A hA,
        ∃ V : ℝ, ∃ R : BoundaryRegisterOver E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
          Nonempty (BoundaryMemberOutput (S.mono hδ₁) n R) ∧
          ∀ p : (S.W n).Carrier,
            ENNReal.ofReal (2 * n * firstVolumeScale (S.g n) p (n : ℝ)⁻¹) <
                curvatureRadius (S.g n) p ∧
            ∀ {C w : ℝ}, C < n → (n : ℝ)⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
              ∀ k ≤ K, ∀ q ∈ riemannianBallOf (S.g n) p (C * firstVolumeScale (S.g n) p w),
                curvatureDerivativeNorm (S.g n) k q ≤
                  boundaryDerivativeConstant A K C w *
                    (firstVolumeScale (S.g n) p w ^ (k + 2))⁻¹ := by
  by_cases hthr : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          Good W g w₀ B
  · exact Or.inl hthr
  · right
    obtain ⟨δ₁, hδ₁, hδ₁Θ, hbind⟩ := exists_standing_tail_with_boundaryMemberOutput_and_curvature_bounds K hK A hA
    obtain ⟨W, hW, g, B, hseq⟩ :=
      exists_boundary_counterexample_sequence_of_no_threshold.{0} K A hδ₁ Good hthr
    let S : BoundaryStandingSequence K A δ₁ :=
      ⟨δ₁, hδ₁, le_rfl, W, hW, g, B, fun n => (hseq n).1, fun n => (hseq n).2.1⟩
    exact ⟨δ₁, hδ₁, hδ₁Θ, S, rfl, fun n => (hseq n).2.2, fun E => hbind E S⟩

theorem graph_threshold_or_counterexample_sequence (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) ∨
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ hδ₁ : δ₁ ≤ (bdryThresholds K hK A hA).δStar,
      ∃ S : BoundaryStandingSequence K A δ₁, S.δ₀ = δ₁ ∧
        (∀ n, ¬ ∃ G : RawGraphPresentation (S.W n), ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i) ∧
        ∀ E : BoundaryEarlyChoices K hK A hA,
        ∃ V : ℝ, ∃ R : BoundaryRegisterOver E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
          Nonempty (BoundaryMemberOutput (S.mono hδ₁) n R) ∧
          ∀ p : (S.W n).Carrier,
            ENNReal.ofReal (2 * n * firstVolumeScale (S.g n) p (n : ℝ)⁻¹) <
                curvatureRadius (S.g n) p ∧
            ∀ {C w : ℝ}, C < n → (n : ℝ)⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
              ∀ k ≤ K, ∀ q ∈ riemannianBallOf (S.g n) p (C * firstVolumeScale (S.g n) p w),
                curvatureDerivativeNorm (S.g n) k q ≤
                  boundaryDerivativeConstant A K C w *
                    (firstVolumeScale (S.g n) p w ^ (k + 2))⁻¹ :=
  good_threshold_or_counterexample_sequence K hK A hA fun W _ _ B =>
    ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = B.component i

theorem graph_threshold_or_counterexample_tail_member (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) ∨
    ∃ δ₁ : ℝ, ∃ hδ₁ : δ₁ ≤ (bdryThresholds K hK A hA).δStar,
      ∃ S : BoundaryStandingSequence K A δ₁,
        ∀ E : BoundaryEarlyChoices K hK A hA,
        ∃ V : ℝ, ∃ R : BoundaryRegisterOver E V, ∃ n : ℕ,
          (¬ ∃ G : RawGraphPresentation (S.W n), ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i) ∧
          Nonempty (BoundaryMemberOutput (S.mono hδ₁) n R) := by
  rcases graph_threshold_or_counterexample_sequence K hK A hA with h | ⟨δ₁, -, hδ₁, S, -, hng, hS⟩
  · exact Or.inl h
  · refine Or.inr ⟨δ₁, hδ₁, S, fun E => ?_⟩
    obtain ⟨V, R, n₀, hn⟩ := hS E
    exact ⟨V, R, n₀, hng n₀, (hn n₀ le_rfl).1⟩

end DifferentialGeometry.Geometry.Collapse

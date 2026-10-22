import DifferentialGeometry.Geometry.Collapse.BoundarySequenceAssignmentBSTD1
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindingsIdx
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence_BSTD1.conn

def BoundaryStandingSequence_BSTD1.mono_BBS {K : ℕ} {A : ℝ → ℝ} {δ₁ δ₂ : ℝ}
    (S : BoundaryStandingSequence_BSTD1 K A δ₁) (h : δ₁ ≤ δ₂) :
    BoundaryStandingSequence_BSTD1 K A δ₂ :=
  { S with δ₀_le := S.δ₀_le.trans h }

theorem bbr02_standing_tail_BBS (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ hδ₁ : δ₁ ≤ (bdryThresholds_BSTD1 K hK A hA).δStar,
      ∀ (E : BoundaryEarlyChoices_BSTD1 K hK A hA) (S : BoundaryStandingSequence_BSTD1 K A δ₁),
      ∃ V : ℝ, ∃ R : BoundaryRegisterOver_BSTD1 E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
        Nonempty (BoundaryMemberOutput_BSTD1 (S.mono_BBS hδ₁) n R) ∧
        ∀ p : (S.W n).Carrier,
          ENNReal.ofReal (2 * n * firstVolumeScale (S.g n) p (n : ℝ)⁻¹) <
              curvatureRadius (S.g n) p ∧
          ∀ {C w : ℝ}, C < n → (n : ℝ)⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
            ∀ k ≤ K, ∀ q ∈ riemannianBallOf (S.g n) p (C * firstVolumeScale (S.g n) p w),
              curvatureDerivativeNorm (S.g n) k q ≤
                boundaryDerivativeConstant A K C w *
                  (firstVolumeScale (S.g n) p w ^ (k + 2))⁻¹ := by
  obtain ⟨δS, hδS, h4⟩ := bsa04_row_counterexample_IDX.{0}
  have hΘ := (bdryThresholds_BSTD1 K hK A hA).δStar_pos
  refine ⟨min (bdryThresholds_BSTD1 K hK A hA).δStar δS, lt_min hΘ hδS, min_le_left _ _,
    fun E S => ?_⟩
  obtain ⟨V, R, n₀, hR⟩ := exists_boundarySequenceAssignment_BSTD1 E (S.mono_BBS (min_le_left _ _))
  have hstd := h4 S.δ₀_pos (S.δ₀_le.trans (min_le_right _ _)) K (by omega) A S.W S.g S.B S.coll
    S.der
  refine ⟨V, R, max n₀ 3, fun n hn => ⟨hR n (le_of_max_le_left hn), fun p => ?_⟩⟩
  exact hstd n (le_of_max_le_right hn) p

theorem bbr03_reduction_BBS (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w)
    (Good : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
      NearlyCuspidalBoundary W g K w → Prop) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          Good W g w₀ B) ∨
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ hδ₁ : δ₁ ≤ (bdryThresholds_BSTD1 K hK A hA).δStar,
      ∃ S : BoundaryStandingSequence_BSTD1 K A δ₁, S.δ₀ = δ₁ ∧
        (∀ n, ¬ Good (S.W n) (S.g n) (boundaryCounterexampleRatio S.δ₀ (n + 1)) (S.B n)) ∧
        ∀ E : BoundaryEarlyChoices_BSTD1 K hK A hA,
        ∃ V : ℝ, ∃ R : BoundaryRegisterOver_BSTD1 E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
          Nonempty (BoundaryMemberOutput_BSTD1 (S.mono_BBS hδ₁) n R) ∧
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
    obtain ⟨δ₁, hδ₁, hδ₁Θ, hbind⟩ := bbr02_standing_tail_BBS K hK A hA
    obtain ⟨W, hW, g, B, hseq⟩ :=
      exists_boundary_counterexample_sequence_of_no_threshold.{0} K A hδ₁ Good hthr
    let S : BoundaryStandingSequence_BSTD1 K A δ₁ :=
      ⟨δ₁, hδ₁, le_rfl, W, hW, g, B, fun n => (hseq n).1, fun n => (hseq n).2.1⟩
    exact ⟨δ₁, hδ₁, hδ₁Θ, S, rfl, fun n => (hseq n).2.2, fun E => hbind E S⟩

theorem bbr03_reduction_graph_BBS (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) ∨
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ hδ₁ : δ₁ ≤ (bdryThresholds_BSTD1 K hK A hA).δStar,
      ∃ S : BoundaryStandingSequence_BSTD1 K A δ₁, S.δ₀ = δ₁ ∧
        (∀ n, ¬ ∃ G : RawGraphPresentation (S.W n), ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i) ∧
        ∀ E : BoundaryEarlyChoices_BSTD1 K hK A hA,
        ∃ V : ℝ, ∃ R : BoundaryRegisterOver_BSTD1 E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
          Nonempty (BoundaryMemberOutput_BSTD1 (S.mono_BBS hδ₁) n R) ∧
          ∀ p : (S.W n).Carrier,
            ENNReal.ofReal (2 * n * firstVolumeScale (S.g n) p (n : ℝ)⁻¹) <
                curvatureRadius (S.g n) p ∧
            ∀ {C w : ℝ}, C < n → (n : ℝ)⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
              ∀ k ≤ K, ∀ q ∈ riemannianBallOf (S.g n) p (C * firstVolumeScale (S.g n) p w),
                curvatureDerivativeNorm (S.g n) k q ≤
                  boundaryDerivativeConstant A K C w *
                    (firstVolumeScale (S.g n) p w ^ (k + 2))⁻¹ :=
  bbr03_reduction_BBS K hK A hA fun W _ _ B =>
    ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = B.component i

theorem bbr03_one_tail_member_BBS (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) ∨
    ∃ δ₁ : ℝ, ∃ hδ₁ : δ₁ ≤ (bdryThresholds_BSTD1 K hK A hA).δStar,
      ∃ S : BoundaryStandingSequence_BSTD1 K A δ₁,
        ∀ E : BoundaryEarlyChoices_BSTD1 K hK A hA,
        ∃ V : ℝ, ∃ R : BoundaryRegisterOver_BSTD1 E V, ∃ n : ℕ,
          (¬ ∃ G : RawGraphPresentation (S.W n), ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i) ∧
          Nonempty (BoundaryMemberOutput_BSTD1 (S.mono_BBS hδ₁) n R) := by
  rcases bbr03_reduction_graph_BBS K hK A hA with h | ⟨δ₁, -, hδ₁, S, -, hng, hS⟩
  · exact Or.inl h
  · refine Or.inr ⟨δ₁, hδ₁, S, fun E => ?_⟩
    obtain ⟨V, R, n₀, hn⟩ := hS E
    exact ⟨V, R, n₀, hng n₀, (hn n₀ le_rfl).1⟩

end DifferentialGeometry.Geometry.Collapse

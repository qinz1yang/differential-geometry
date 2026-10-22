import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyStagedBSTD1
import DifferentialGeometry.Geometry.Collapse.BoundaryStaticProductBranchBBS
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInst

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence_BSTD1.conn

theorem bbr02_graph_doubleCusp_BBS (K : ℕ) (hK : 10 ≤ K) :
    ∃ A : ℝ → ℝ, ∃ hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w,
      Nonempty (BoundaryEarlyChoices_BSTD1 K hK A hA) ∧
      ∃ S : BoundaryStandingSequence_BSTD1 K A (bdryThresholds_BSTD1 K hK A hA).δStar,
        (∀ n, (S.B n).count = 2) ∧
        ∀ E : BoundaryEarlyChoices_BSTD1 K hK A hA,
        ∃ V : ℝ, ∃ _ : BoundaryRegisterOver_BSTD1 E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
          ∃ G : RawGraphPresentation (S.W n), ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i := by
  obtain ⟨A, hApos, hseq⟩ := exists_doubleCusp_standing_sequence_INST.{0} K
  have hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w := fun w _ _ => hApos w
  have hδ := (bdryThresholds_BSTD1 K hK A hA).δStar_pos
  obtain ⟨a, ha, B, hc, hvol, hder⟩ := hseq
    (fun n => boundaryCounterexampleRatio (bdryThresholds_BSTD1 K hK A hA).δStar (n + 1))
    (fun n => boundaryCounterexampleRatio_pos hδ (Nat.le_add_left 1 n))
  let S : BoundaryStandingSequence_BSTD1 K A (bdryThresholds_BSTD1 K hK A hA).δStar :=
    ⟨_, hδ, le_rfl, fun _ => annulusCircleCarrier.{0},
      fun _ => connectedSpace_productSet (Or.inl rfl), fun n => doubleCuspMetric.{0} (a n) (ha n),
      B, hvol, hder⟩
  have hE : Nonempty (BoundaryEarlyChoices_BSTD1 K hK A hA) := by
    let t : C14Tol :=
      { γT := 1
        θs := 1 / 2
        θe := 1 / 2
        θ2 := 1 / 2
        Cρ := 1
        e₁ := 1
        C₁ := 1
        γT_pos := one_pos
        γT_le := le_rfl
        θs_pos := by norm_num
        θs_lt := by norm_num
        θe_pos := by norm_num
        θe_lt := by norm_num
        θ2_pos := by norm_num
        θ2_lt := by norm_num
        Cρ_pos := one_pos
        e₁_pos := one_pos
        C₁_pos := one_pos }
    obtain ⟨E, -⟩ := exists_boundaryEarlyChoices_staged_BSTD1 K hK A hA t (fun _ => 1)
      (fun _ => one_pos) 0 le_rfl 1 le_rfl (tcp01SupportBound + 1) le_rfl
      C14StagedRequestsSTG.trivial
    exact ⟨E⟩
  refine ⟨A, hA, hE, S, hc, fun E => ?_⟩
  refine Exists.elim (bbr02_graph_or_separated_BBS E S) ?_
  intro V hV
  refine Exists.elim hV ?_
  intro R hR
  refine Exists.elim hR ?_
  intro n₀ htail
  exact ⟨V, R, n₀, fun n hn =>
    (htail n hn).elim id fun _ =>
      exists_labelledRawGraphPresentation_of_torusProduct_BBS (S.B n)
        annulusCircleCarrierDiffeomorphTorusInterval.{0}.symm⟩

end DifferentialGeometry.Geometry.Collapse

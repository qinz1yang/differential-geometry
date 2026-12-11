module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StageRowAndCutCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainGate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutFiniteComponents
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecomposition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz)
  (hT : Collapse.ClosedStrategyBelow T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : Collapse.SmoothStageBases S) (hK : 5 ≤ K)

theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.corner_rank_and_descent (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr))
    (rims : JunctionRimFacts (S.stagesAtZ hT hεr A).A (S.stagesAtZ hT hεr A).cut
      (S.rows3At hT hεr A hK hNb hcw Htail)) :
    ∀ e, ∃ Kr : CornerRank (S.facesAt3 hT hεr A hK hNb hcw Htail).facts rims e,
      Nonempty (CornerDescended Kr) := fun e => by
  obtain ⟨b, U, heU, hb, hbreg, hCU, hN⟩ := S.edge_end_has_local_model hT hεr A hK hNb hcw Htail e
  exact CutRows.cornerRankDescended_of_prim
    (S.zero_piece_boundary_slim_relInt hT hεr A (S.zeroDomainExit hεr)) e
    (S.cornerDescentAtSlimExit hT hεr A hK _ _ _ rfl
      (S.facesAt3 hT hεr A hK hNb hcw Htail).facts rims e) b U heU hb hbreg hCU hN

open Classical in
def _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.cornerCutFacts (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr))
    (rims : JunctionRimFacts (S.stagesAtZ hT hεr A).A (S.stagesAtZ hT hεr A).cut
      (S.rows3At hT hεr A hK hNb hcw Htail)) :
    CornerCutFacts (S.facesAt3 hT hεr A hK hNb hcw Htail).facts rims where
  descent := fun e => S.cornerDescentAtSlimExit hT hεr A hK _ _ _ rfl
    (S.facesAt3 hT hεr A hK hNb hcw Htail).facts rims e
  rank := fun e => (S.corner_rank_and_descent hT hεr A hK hNb hcw Htail rims e).choose
  descended := fun e => (S.corner_rank_and_descent hT hεr A hK hNb hcw Htail rims e).choose_spec.some

def _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.junctionRimFacts (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr)) :
    JunctionRimFacts (S.stagesAtZ hT hεr A).A (S.stagesAtZ hT hεr A).cut
      (S.rows3At hT hεr A hK hNb hcw Htail) :=
  Classical.choice (S.exists_rims_of_faces3 hT hεr A hK
    (S.edgeExitAtZ hT hNb hcw hεr A Htail)
    (S.finalExitAtZ hT hNb hcw hεr A Htail
      (S.cut_M₃_eq_circleRegion hT hεr A (S.zeroDomainExit hεr) hNb hcw))
    hNb hcw (S.rows3At hT hεr A hK hNb hcw Htail) rfl
    (S.facesAt3 hT hεr A hK hNb hcw Htail).facts
    (S.edge_end_has_local_model hT hεr A hK hNb hcw Htail))

def _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.stageCutGeometry (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr)) :
    CutGeometry (S.stagesAtZ hT hεr A).A (S.stagesAtZ hT hεr A).cut where
  rows := S.rows3At hT hεr A hK hNb hcw Htail
  cover := S.cut_cover_facts hT hεr A (S.zeroDomainExit hεr)
    (S.goodCut_edgeSet_eq hT hεr hNb hcw)
  faces := (S.facesAt3 hT hεr A hK hNb hcw Htail).facts
  rims := S.junctionRimFacts hT hεr A hK hNb hcw Htail
  corners := S.cornerCutFacts hT hεr A hK hNb hcw Htail
    (S.junctionRimFacts hT hεr A hK hNb hcw Htail)

theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.circle_base_and_M₃_finite_decompositions (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr)) :
    (∃ (m : ℕ) (Bc : Fin m → Set (S.rows3At hT hεr A hK hNb hcw Htail).circle.Base),
      (∀ i, IsCompact (Bc i)) ∧ (∀ i, IsConnected (Bc i)) ∧ Pairwise (Disjoint on Bc) ∧
      (S.rows3At hT hεr A hK hNb hcw Htail).circle.cbase = ⋃ i, Bc i) ∧
    (∃ (m : ℕ) (Bm : Fin m → Set W.Carrier), (∀ i, IsCompact (Bm i)) ∧
      (∀ i, IsConnected (Bm i)) ∧ Pairwise (Disjoint on Bm) ∧
      (S.stagesAtZ hT hεr A).cut.M₃ = ⋃ i, Bm i) :=
  (S.stageCutGeometry hT hεr A hK hNb hcw Htail).finite_lists

include A hK in
theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.finite_M₃_decomposition (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr)) :
    ∃ (m : ℕ) (Bm : Fin m → Set M.X), (∀ i, IsCompact (Bm i)) ∧ (∀ i, IsConnected (Bm i)) ∧
      Pairwise (Disjoint on Bm) ∧ (S.goodCut hT hεr).M₃ = ⋃ i, Bm i := by
  obtain ⟨m, Bm, hc, hco, hd, hu⟩ :=
    (S.circle_base_and_M₃_finite_decompositions hT hεr A hK hNb hcw Htail).2
  have hψ : Continuous (M.ψ.symm : W.Carrier → M.X) := M.ψ.symm.continuous
  refine ⟨m, fun i => (M.ψ.symm : W.Carrier → M.X) '' Bm i, fun i => (hc i).image hψ,
    fun i => (hco i).image _ hψ.continuousOn, fun i i' hii' => ?_, ?_⟩
  · exact (Set.disjoint_image_iff M.ψ.symm.injective).2 (hd hii')
  · rw [← image_iUnion, ← hu, S.cut_M₃_eq_image hT hεr A (S.zeroDomainExit hεr) hNb hcw]
    ext x
    constructor
    · intro hx
      exact ⟨M.ψ x, ⟨x, hx, rfl⟩, M.ψ.symm_apply_apply x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy

include A hK in
theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.finite_C₁_decomposition (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr)) :
    ∃ (m : ℕ) (Bc : Fin m → Set S.blockSpace), (∀ i, IsCompact (Bc i)) ∧
      (∀ i, IsConnected (Bc i)) ∧ Pairwise (Disjoint on Bc) ∧
      (S.goodCut hT hεr).C₁ = ⋃ i, Bc i := by
  obtain ⟨m, Bc, hc, hco, hd, hu⟩ :=
    (S.circle_base_and_M₃_finite_decompositions hT hεr A hK hNb hcw Htail).1
  let j : (S.rows3At hT hεr A hK hNb hcw Htail).circle.Base → S.blockSpace :=
    fun c => (S.stagesAtZ hT hεr A).ιcircle c.1
  have hjc : Continuous j := (S.stagesAtZ hT hεr A).circle_ident.emb.continuous.comp
    continuous_subtype_val
  have hji : Injective j := (S.stagesAtZ hT hεr A).circle_ident.emb.injective.comp
    Subtype.val_injective
  refine ⟨m, fun i => j '' Bc i, fun i => (hc i).image hjc,
    fun i => (hco i).image _ hjc.continuousOn, fun i i' hii' => ?_, ?_⟩
  · exact (Set.disjoint_image_iff hji).2 (hd hii')
  · rw [← image_iUnion, ← hu]
    have hC := (S.stagesAtZ hT hεr A).cut_C₁
    have hsub := (S.stagesAtZ hT hεr A).cut.C₁_sub
    rw [← hC]
    ext x
    constructor
    · rintro ⟨c, hc1, rfl⟩
      exact ⟨⟨c, hsub hc1⟩, hc1, rfl⟩
    · rintro ⟨c, hc1, rfl⟩
      exact ⟨c.1, hc1, rfl⟩

end At

theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.stage_row_closed_rows_and_finite_decomposition (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz)
    (N : Collapse.ClosedRowsNumerics R εr) (hK : 5 ≤ K) (A : Collapse.SmoothStageBases S)
    (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt)) :
    type_of% (S.stage_row_and_cut_cover N hK A Htail) ∧
      (∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
        Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
        Nonempty (StrongCertificate W (Geometrization.GraphPresentation.BoundaryTori.empty W))) ∧
      (∃ (m : ℕ) (Bc : Fin m → Set S.blockSpace), (∀ i, IsCompact (Bc i)) ∧
        (∀ i, IsConnected (Bc i)) ∧ Pairwise (Disjoint on Bc) ∧
        (S.goodCut N.strategy_below N.eps_lt).C₁ = ⋃ i, Bc i) ∧
      (∃ (m : ℕ) (Bm : Fin m → Set M.X), (∀ i, IsCompact (Bm i)) ∧
        (∀ i, IsConnected (Bm i)) ∧ Pairwise (Disjoint on Bm) ∧
        (S.goodCut N.strategy_below N.eps_lt).M₃ = ⋃ i, Bm i) :=
  ⟨S.stage_row_and_cut_cover N hK A Htail,
    S.closed_rows_and_certificate N.strategy_below N.eps_lt A hK N.nb_eq N.cw_eq Htail,
    S.finite_C₁_decomposition N.strategy_below N.eps_lt A hK N.nb_eq N.cw_eq Htail,
    S.finite_M₃_decomposition N.strategy_below N.eps_lt A hK N.nb_eq N.cw_eq Htail⟩

end ClosedChainOrientedRowsSource

theorem exists_register_with_finite_decomposition (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : Collapse.ClosedRowsNumerics R εr, ∃ Hm :
              Collapse.ClosedCutDecompositionFactsForAllChoices S, ∀ (Ab : Collapse.SmoothStageBases S),
              type_of% (S.stage_row_and_cut_cover N (le_trans (by norm_num) hK) Ab
                (Hm.facts _)) ∧
              (∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)))) ∧
              (∃ (m' : ℕ) (Bc : Fin m' → Set S.blockSpace), (∀ i, IsCompact (Bc i)) ∧
                (∀ i, IsConnected (Bc i)) ∧ Pairwise (Disjoint on Bc) ∧
                (S.goodCut N.strategy_below N.eps_lt).C₁ = ⋃ i, Bc i) ∧
              (∃ (m' : ℕ) (Bm : Fin m' → Set M.X), (∀ i, IsCompact (Bm i)) ∧
                (∀ i, IsConnected (Bm i)) ∧ Pairwise (Disjoint on Bm) ∧
                (S.goodCut N.strategy_below N.eps_lt).M₃ = ⋃ i, Bm i) :=
  (register_yields_fdcFacts K hK A hA Wseq gseq hf hg).imp fun T hT R =>
    (hT.2.2.2 R).imp fun εr h1 => h1.imp fun δ h2 => h2.imp fun Λz h3 =>
      ⟨h3.1, h3.2.1, h3.2.2.imp fun n hn m hm => (hn m hm).imp fun M h4 =>
        ⟨h4.1, fun x₀ => (h4.2 x₀).imp fun S h5 =>
          ⟨h5.1, h5.2.1.elim fun N => ⟨N, h5.2.2, fun Ab =>
            S.stage_row_closed_rows_and_finite_decomposition N (le_trans (by norm_num) hK) Ab
              (h5.2.2.facts _)⟩⟩⟩⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

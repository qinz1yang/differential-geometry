module

public import DifferentialGeometry.Geometry.Collapse.SmoothCompactOneDomainComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits
public import DifferentialGeometry.Geometry.Collapse.SlimEndGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimExitEnds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitChoiceWithFreeEnds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)

theorem exists_slimEnd_of_arcEnd (k : Fin (S.chain.slimD₃ hεr).m) (b : Bool) :
    ∃ e : (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
        (S.slimExitAt3 B hT hεr A hK).disjoint).End,
      e.1.2 = b ∧
      ((S.stagesAtZ B hT hεr A).comp
        ((S.slimExitAt3 B hT hεr A hK).componentEquiv e.1.1)).1 =
          (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
      (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
        (S.slimExitAt3 B hT hεr A hK).disjoint).endSet e =
          M.ψ '' (S.chain.slimMap ⁻¹'
            {(S.chain.slimD₃ hεr).arc k (iccEnd b)}) ∧
      ((slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
        (S.slimExitAt3 B hT hεr A hK).disjoint).endKind e = none ↔
          (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) := by
  obtain ⟨harc, -⟩ := S.slimExitOf3_rel3 B hT hεr (S.zeroDomainExit hεr)
    (S.stagesAtZ B hT hεr A) hK
  obtain ⟨jx, hjx, h⟩ := harc k
  rcases h with ⟨a, ha, -, hsl, -, hiff⟩ | ⟨a, ha, -, hsl, -, hiff⟩
  · have hI := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.slimPieceExit_isInterval ((S.slimExitAt3 B hT hεr A hK).exit jx)
      (Or.inl ⟨a, ha⟩)
    have hd := slimPieceExit_slice_endKind ((S.slimExitAt3 B hT hεr A hK).exit jx)
      (fun b => M.ψ '' (S.chain.slimMap ⁻¹' {(S.chain.slimD₃ hεr).arc k (iccEnd b)}))
      (fun b => (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints)
      (Or.inl ⟨a, ha, hsl, hiff⟩) b hI
    exact ⟨⟨(jx, b), hI⟩, rfl, hjx,
      (((S.slimExitAt3 B hT hεr A hK).exit jx).image_end_eq b hI).trans hd.1, hd.2⟩
  · have hI := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.slimPieceExit_isInterval ((S.slimExitAt3 B hT hεr A hK).exit jx)
      (Or.inr ⟨a, ha⟩)
    have hd := slimPieceExit_slice_endKind ((S.slimExitAt3 B hT hεr A hK).exit jx)
      (fun b => M.ψ '' (S.chain.slimMap ⁻¹' {(S.chain.slimD₃ hεr).arc k (iccEnd b)}))
      (fun b => (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints)
      (Or.inr ⟨a, ha, hsl, hiff⟩) b hI
    exact ⟨⟨(jx, b), hI⟩, rfl, hjx,
      (((S.slimExitAt3 B hT hεr A hK).exit jx).image_end_eq b hI).trans hd.1, hd.2⟩

theorem exists_newEnd_of_arcEnd (k : Fin (S.chain.slimD₃ hεr).m) (b : Bool)
    (hfree : (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) :
    ∃ en : (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
        (S.slimExitAt3 B hT hεr A hK).disjoint).NewEnd,
      en.1.1.2 = b ∧
      ((S.stagesAtZ B hT hεr A).comp
        ((S.slimExitAt3 B hT hεr A hK).componentEquiv en.1.1.1)).1 =
          (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
      (slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
        (S.slimExitAt3 B hT hεr A hK).disjoint).endSet en.1 =
          M.ψ '' (S.chain.slimMap ⁻¹'
            {(S.chain.slimD₃ hεr).arc k (iccEnd b)}) := by
  obtain ⟨e, hb, hc, hset, hiff⟩ := S.exists_slimEnd_of_arcEnd B hT hεr A hK k b
  exact ⟨⟨e, hiff.mpr hfree⟩, hb, hc, hset⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

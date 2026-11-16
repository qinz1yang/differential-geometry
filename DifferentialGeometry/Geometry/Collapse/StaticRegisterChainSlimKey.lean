module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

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
  (hεr : εr < 1 / 2)

theorem slimPiece_eq_preimage :
    S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier =
      S.chain.slimMap ⁻¹' (S.goodCut B hT hεr).D₃.carrier :=
  ((S.goodCut B hT hεr).slimSet_eq).symm

theorem slimPiece_frontier_facts :
    S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier ∩
        frontier S.chain.zeroUnion =
      S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
        S.chain.slimFacePoints) ∧
    frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) =
      S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).D₃.carrier \ Subtype.val ''
        interior (Subtype.val ⁻¹' (S.goodCut B hT hεr).D₃.carrier :
          Set S.chain.slimBs)) := by
  have h := S.chain.slim_piece_facts hεr (S.goodCut B hT hεr).K₃
    (S.goodCut B hT hεr).D₃ (S.goodCut B hT hεr).D₃_eq (S.goodCut B hT hεr).K₃_req
    (S.goodCut B hT hεr).K₃_faces (S.goodCut_D₃_reg B hT hεr)
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem relFrontier_iff_arcEnd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Bs : Set H} {D : SmoothCompactOneDomain Bs} {y : H} :
    y ∈ D.carrier \ Subtype.val '' interior (Subtype.val ⁻¹' D.carrier : Set Bs) ↔
      ∃ (k : Fin D.m) (b : Bool), y = D.arc k (iccEnd b) := by
  rw [D.relFrontier_eq]
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    rcases hk with rfl | rfl
    · exact ⟨k, false, by simp [iccEnd]⟩
    · exact ⟨k, true, by simp [iccEnd]⟩
  · rintro ⟨k, b, rfl⟩
    refine mem_iUnion.2 ⟨k, ?_⟩
    cases b
    · exact Or.inl (by simp [iccEnd])
    · exact Or.inr (by simp [iccEnd])

theorem M₂_frontier_facts :
    frontier (S.goodCut B hT hεr).M₂ =
      (frontier (interior S.chain.zeroUnion)ᶜ \
          S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) ∪
        (frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) \
          frontier (interior S.chain.zeroUnion)ᶜ) ∧
    S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier ∩
        (S.goodCut B hT hεr).M₂ =
      frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) \
        frontier (interior S.chain.zeroUnion)ᶜ := by
  have hreg' : (S.goodCut B hT hεr).K₃.carrier ∩ S.chain.slimC3 ⊆
      closure (Subtype.val '' interior (Subtype.val ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
        S.chain.slimC3) : Set S.chain.slimBs)) :=
    (S.goodCut B hT hεr).D₃_eq ▸ S.goodCut_D₃_reg B hT hεr
  obtain ⟨-, -, -, -, -, -, hM⟩ := S.chain.slimPiece_spec hεr
    (S.goodCut B hT hεr).K₃.isCompact_carrier (S.goodCut B hT hεr).K₃.subset_base
    (subset_union_right.trans (S.goodCut B hT hεr).K₃_req) hreg'
  obtain ⟨-, -, hfr, -, hsm, -⟩ := hM
  exact ⟨hfr, hsm⟩

theorem frontier_M₁_eq_zero (hεr : εr < 1 / 2) :
    frontier (interior S.chain.zeroUnion)ᶜ = frontier S.chain.zeroUnion :=
  Subset.antisymm (by rw [frontier_compl]; exact frontier_interior_subset)
    (S.chain.slim_zero_domain hεr).2

theorem facePoint_arcEnd {x : M.X}
    (hxS : x ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier)
    (hxZ : x ∈ frontier S.chain.zeroUnion) :
    ∃ (k : Fin (S.chain.slimD₃ hεr).m) (b : Bool),
      S.chain.slimMap x = (S.chain.slimD₃ hεr).arc k (iccEnd b) ∧
        S.chain.slimMap x ∈ S.chain.slimFacePoints := by
  have h1 := (S.slimPiece_frontier_facts B hT hεr).1
  have hx : x ∈ S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
      S.chain.slimFacePoints) := h1 ▸ ⟨hxS, hxZ⟩
  obtain ⟨hK, hF⟩ := hx
  have hD : S.chain.slimMap x ∈ (S.goodCut B hT hεr).D₃.carrier := by
    have h2 : x ∈ S.chain.slimMap ⁻¹' (S.goodCut B hT hεr).D₃.carrier :=
      (S.slimPiece_eq_preimage B hT hεr) ▸ hxS
    exact h2
  have hrel : S.chain.slimMap x ∈ Subtype.val '' interior (Subtype.val ⁻¹'
      (S.goodCut B hT hεr).K₃.carrier : Set S.chain.slimBs) := by
    by_contra hn
    exact disjoint_left.1 (S.goodCut B hT hεr).K₃_faces ⟨hK, hn⟩ hF
  have hb : S.chain.slimMap x ∈ (S.goodCut B hT hεr).D₃.carrier \ Subtype.val ''
      interior (Subtype.val ⁻¹' (S.goodCut B hT hεr).D₃.carrier :
        Set S.chain.slimBs) := by
    rw [S.goodCut_D₃_bdry B hT hεr]
    exact Or.inr ⟨hrel, hF⟩
  obtain ⟨k, b, hkb⟩ := (relFrontier_iff_arcEnd (D := S.chain.slimD₃ hεr)).1 hb
  exact ⟨k, b, hkb, hF⟩

theorem frontier_slim_arcEnd {x : M.X}
    (hx : x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier)) :
    ∃ (k : Fin (S.chain.slimD₃ hεr).m) (b : Bool),
      S.chain.slimMap x = (S.chain.slimD₃ hεr).arc k (iccEnd b) := by
  rw [(S.slimPiece_frontier_facts B hT hεr).2] at hx
  exact (relFrontier_iff_arcEnd (D := S.chain.slimD₃ hεr)).1 hx

theorem mem_frontier_slim_of_arcEnd {x : M.X} (k : Fin (S.chain.slimD₃ hεr).m)
    (b : Bool)
    (hx : S.chain.slimMap x = (S.chain.slimD₃ hεr).arc k (iccEnd b)) :
    x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) ∧
      x ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier := by
  have hb := (relFrontier_iff_arcEnd (D := S.chain.slimD₃ hεr)).2 ⟨k, b, hx⟩
  refine ⟨?_, ?_⟩
  · rw [(S.slimPiece_frontier_facts B hT hεr).2]
    exact hb
  · have h2 : x ∈ S.chain.slimMap ⁻¹' (S.goodCut B hT hεr).D₃.carrier := hb.1
    exact (S.slimPiece_eq_preimage B hT hεr).symm ▸ h2

theorem facePoint_of_frontier_slim {x : M.X}
    (hxS : x ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier)
    (hxM : x ∈ frontier (interior S.chain.zeroUnion)ᶜ) :
    S.chain.slimMap x ∈ S.chain.slimFacePoints := by
  have h1 := (S.slimPiece_frontier_facts B hT hεr).1
  have hx : x ∈ S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
      S.chain.slimFacePoints) := h1 ▸ ⟨hxS, (S.frontier_M₁_eq_zero hεr) ▸ hxM⟩
  exact hx.2

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

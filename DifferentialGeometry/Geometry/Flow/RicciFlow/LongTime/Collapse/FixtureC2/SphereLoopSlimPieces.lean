import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopStageSlim
import DifferentialGeometry.Geometry.Fibration.StageChainPieces
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopSlimPieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainPieces
import DifferentialGeometry.Geometry.Fibration.ReplacementExclusions

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithAdjustmentBound

variable {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_pieces_nonempty
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) (hΔ : 0 < Δ) {j : X} (hj : j ∈ P.slim.centres)
    (h0 : P.zero.centres = ∅) :
    ∃ (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
      (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
      (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      (hKF : Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints)
      (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
      (hdD : D₃.carrier \ Subtype.val '' interior
          (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
        ((K₃.carrier \ Subtype.val '' interior
              (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
            Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
          (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
            C.slimFacePoints)),
      type_of% (C.slim_pieces hεr hK K₃ D₃ hD hKs hKF hDreg hdD) ∧
      j ∈ C.slimPiece K₃.carrier ∧ C.slimMap j ∈ K₃.carrier ∧
      0 < D₃.m + D₃.l := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, hDreg, hdD⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  refine ⟨K₃, D₃, hD, hKs, hKF, hDreg, hdD, ?_⟩
  have hpc := C.slim_pieces hεr hK K₃ D₃ hD hKs hKF hDreg hdD
  refine ⟨hpc, ?_⟩
  have hjc : j ∈ P.toLocalChartFamily.slim.centres := hj
  have hjS : j ∈ slimSlabCover P.toLocalChartAtlas := by
    refine mem_iUnion.mpr ⟨⟨j, (Set.Finite.mem_toFinset _).mpr hjc⟩, ?_, ?_⟩
    · exact mem_ball_self (by have := hρ j; positivity)
    · rw [_root_.DifferentialGeometry.Geometry.Collapse.SlimCentre.coord_self, abs_zero]
      positivity
  have hE : C.zeroUnion = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨k, -⟩ := mem_iUnion.mp hx
    have hk : k.1 ∈ P.zero.centres := (Set.Finite.mem_toFinset _).mp k.2
    exact (Set.eq_empty_iff_forall_notMem.mp h0) _ hk
  have hjI : j ∈ (interior C.zeroUnion)ᶜ := by
    rw [hE, interior_empty, compl_empty]
    exact mem_univ j
  obtain ⟨-, hSeq, -, -, -, hslab, -, -, -, -, -, -, -, -, hdec, -⟩ := hpc
  have hjP : j ∈ C.slimPiece K₃.carrier := hslab ⟨hjS, hjI⟩
  refine ⟨hjP, (hSeq ▸ hjP).2, ?_⟩
  by_contra hlt
  have hm : D₃.m = 0 := by omega
  have hl : D₃.l = 0 := by omega
  rw [hdec] at hjP
  rcases hjP with h | h
  · obtain ⟨k, -⟩ := mem_iUnion.mp h
    exact absurd k.2 (by omega)
  · obtain ⟨k, -⟩ := mem_iUnion.mp h
    exact absurd k.2 (by omega)

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse

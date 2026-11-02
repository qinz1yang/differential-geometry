import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
import DifferentialGeometry.Geometry.Fibration.StageChainEdgeCompactDomain
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MonodromyOrientation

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

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem relInt_inter {Y : Type*} [TopologicalSpace Y] {Bs : Set Y} (K C : Set Y) :
    Subtype.val '' interior (Subtype.val ⁻¹' (K ∩ C) : Set Bs) =
      Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs) ∩
        Subtype.val '' interior (Subtype.val ⁻¹' C : Set Bs) := by
  rw [preimage_inter, interior_inter, image_inter Subtype.val_injective]

theorem relInt_subset {Y : Type*} [TopologicalSpace Y] {Bs : Set Y} (K : Set Y) :
    Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs) ⊆ K := by
  rintro _ ⟨b, hb, rfl⟩
  exact interior_subset (s := Subtype.val ⁻¹' K) hb

private theorem regular_image_from_frontier_OCL {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {Bs : Set Y} {D : Set Y}
    {P : Set X} {f : X → Y} (hf : Continuous f) (hP : P = f ⁻¹' D)
    (hcl : closure (interior P) = P) (himg : f '' P = D)
    (hfr : frontier P = f ⁻¹' (D \ Subtype.val '' interior
      (Subtype.val ⁻¹' D : Set Bs))) :
    D ⊆ closure (Subtype.val '' interior (Subtype.val ⁻¹' D : Set Bs)) := by
  intro y hy
  rw [← himg] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  rw [← hcl] at hp
  refine closure_mono ?_ (image_closure_subset_closure_image hf (mem_image_of_mem _ hp))
  rintro _ ⟨q, hq, rfl⟩
  have hqP := interior_subset hq
  rw [hP] at hqP
  by_contra hn
  have hqf : q ∈ frontier P := hfr.symm ▸ ⟨hqP, hn⟩
  exact disjoint_left.mp disjoint_interior_frontier hq hqf

private theorem relInt_inter_boundary_OCL {Y : Type*} [TopologicalSpace Y]
    {Bs K C F : Set Y} (hFC : F ⊆ C)
    (hbd : C \ Subtype.val '' interior (Subtype.val ⁻¹' C : Set Bs) = F)
    (hKs : F ⊆ Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs)) :
    (K ∩ C) \ Subtype.val '' interior (Subtype.val ⁻¹' (K ∩ C) : Set Bs) =
      ((K \ Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs)) ∩
        Subtype.val '' interior (Subtype.val ⁻¹' C : Set Bs)) ∪
      (Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs) ∩ F) := by
  rw [relInt_inter]
  ext y
  constructor
  · rintro ⟨⟨hyK, hyC⟩, hn⟩
    by_cases hyiC : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C : Set Bs)
    · exact Or.inl ⟨⟨hyK, fun hyiK => hn ⟨hyiK, hyiC⟩⟩, hyiC⟩
    · have hyF : y ∈ F := hbd ▸ ⟨hyC, hyiC⟩
      exact Or.inr ⟨hKs hyF, hyF⟩
  · rintro (⟨⟨hyK, hyniK⟩, hyiC⟩ | ⟨hyiK, hyF⟩)
    · exact ⟨⟨hyK, relInt_subset _ hyiC⟩, fun h => hyniK h.1⟩
    · refine ⟨⟨relInt_subset _ hyiK, hFC hyF⟩, fun h => ?_⟩
      exact (show y ∈ C \ Subtype.val '' interior
        (Subtype.val ⁻¹' C : Set Bs) from hbd.symm ▸ hyF).2 h.2

private theorem range_subset_of_frontier_saturation_OCL {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace X]
    {f : X → Y} {s t : Set Y} (hf : Continuous f) (hsub : range f ⊆ t)
    (hsat : (t ∩ frontier s).Nonempty → t ⊆ s)
    {x' : Y} (hx' : x' ∈ range f) (hx's : x' ∈ s) : range f ⊆ s := by
  by_cases hfr : (range f ∩ frontier s).Nonempty
  · obtain ⟨z, hz, hzf⟩ := hfr
    exact fun _ hy => hsat ⟨z, hsub hz, hzf⟩ (hsub hy)
  · intro x hx
    by_contra hn
    obtain ⟨a, ha⟩ := hx'
    obtain ⟨b, hb⟩ := hx
    letI : Nonempty X := ⟨a⟩
    have hne : (frontier (f ⁻¹' s)).Nonempty := by
      refine nonempty_frontier_iff.mpr ⟨⟨a, ?_⟩, fun h => hn ?_⟩
      · rw [mem_preimage, ha]
        exact hx's
      · have hbm : b ∈ f ⁻¹' s := by
          rw [h]
          exact mem_univ b
        rw [← hb]
        exact hbm
    obtain ⟨z, hz⟩ := hne
    exact hfr ⟨f z, mem_range_self z, hf.frontier_preimage_subset _ hz⟩

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem continuous_slimMap (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Continuous S.chain.slimMap :=
  (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 2).starProjection.continuous.comp
    S.chain.toChain.stage_smooth.2.2.continuous

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem goodCut_D₃_reg :
    (S.goodCut B hT hεr).D₃.carrier ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (S.goodCut B hT hεr).D₃.carrier : Set S.chain.slimBs)) := by
  have h := (S.chain.exists_slim_piece_decomposition hεr).choose_spec.choose_spec
  exact regular_image_from_frontier_OCL S.continuous_slimMap
    h.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1

theorem goodCut_D₃_bdry :
    (S.goodCut B hT hεr).D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' (S.goodCut B hT hεr).D₃.carrier : Set S.chain.slimBs) =
      (((S.goodCut B hT hεr).K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' (S.goodCut B hT hεr).K₃.carrier : Set S.chain.slimBs)) ∩
          Subtype.val '' interior
            (Subtype.val ⁻¹' S.chain.slimC3 : Set S.chain.slimBs)) ∪
        (Subtype.val '' interior
            (Subtype.val ⁻¹' (S.goodCut B hT hεr).K₃.carrier : Set S.chain.slimBs) ∩
          S.chain.slimFacePoints) := by
  have h := S.chain.slim_boundary_eq hεr
  exact (congrArg (fun D => D \ Subtype.val '' interior
      (Subtype.val ⁻¹' D : Set S.chain.slimBs))
      (S.goodCut B hT hεr).D₃_eq).trans
    (relInt_inter_boundary_OCL h.1 h.2
      (fun _ hy => (S.goodCut B hT hεr).K₃_req (Or.inr hy)))

theorem goodCut_edge_saturated (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    {x x' : M.X} (hx' : x' ∈ (S.goodCut B hT hεr).edgeSet)
    (hq : S.chain.toStageChainWithPlanes.cutQ 1 x = S.chain.toStageChainWithPlanes.cutQ 1 x')
    (hh : S.toE.toRowsSource.height x ≤ R.edgeLevel) :
    x ∈ (S.goodCut B hT hεr).M₂ := by
  have hreg := S.chain.toStageChainWithPlanes.edgeRegion_eq_sublevel
  have hx'2 := (congrArg (fun A : Set M.X => x' ∈ A) hreg).mp hx'.2
  obtain ⟨⟨hW, hrat⟩, hh'⟩ := hx'2
  have hw : S.chain.toStageChainWithPlanes.cutQ 1 x' ∈ (S.goodCut B hT hεr).edgeBaseOpen :=
    (S.goodCut B hT hεr).edgeBaseOpen_sub ⟨x', hx', rfl⟩
  obtain ⟨φ, hφ, hr, -⟩ := S.goodCut_edge_disk B hT hNb hcw hεr hw
  have hh'' : S.toE.toRowsSource.height x' ≤ R.edgeLevel := by
    rw [S.height_eq]
    exact hh'
  have hxs : x ∈ range φ :=
    (congrArg (fun A : Set M.X => x ∈ A) hr).mpr ⟨hq, hh⟩
  have hx's : x' ∈ range φ :=
    (congrArg (fun A : Set M.X => x' ∈ A) hr).mpr ⟨rfl, hh''⟩
  let cc : S.chain.toStageChainWithPlanes.edgeBaseOpens := ⟨⟨_, hW⟩, hrat⟩
  have hsub : range φ ⊆ Subtype.val '' {y : S.chain.toStageChainWithPlanes.edgeSource |
      S.chain.toStageChainWithPlanes.edgeProj y = cc ∧
        S.chain.toStageChainWithPlanes.edgeHeight y ≤ 4 * R.later.excl.Δ} := by
    intro y hy
    have hy' := (congrArg (fun A : Set M.X => y ∈ A) hr).mp hy
    have h2 := hy'.2
    rw [S.height_eq] at h2
    exact (congrArg (fun A : Set M.X => y ∈ A)
      (S.chain.toStageChainWithPlanes.edgeDisk_eq R.two_le_Δ cc)).mpr ⟨hy'.1, h2⟩
  obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec hεr
  have hsat := S.chain.edgeDisk_face_saturated hεr R.two_le_Δ
    (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr) hD hKs hKF
    (S.goodCut_D₃_reg B hT hεr) (S.goodCut_D₃_bdry B hT hεr) cc
  letI : PreconnectedSpace (ClosedCell 2) := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.closedCell_two_preconnectedSpace
  exact range_subset_of_frontier_saturation_OCL hφ.isEmbedding.continuous
    hsub hsat hx's hx'.1 hxs

theorem goodCut_edgeSet_eq (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
        (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel}) := by
  have hreg := S.chain.toStageChainWithPlanes.edgeRegion_eq_sublevel
  ext x
  constructor
  · intro hx
    have hx2 := hx.2
    rw [hreg] at hx2
    have hC : S.chain.toStageChainWithPlanes.cutQ 1 x ∈ (S.goodCut B hT hεr).C₂ := ⟨x, hx, rfl⟩
    have hh : S.toE.toRowsSource.height x ≤ R.edgeLevel := by
      rw [S.height_eq]
      exact hx2.2
    exact ⟨S.goodCut_edge_local B hT hεr ((S.goodCut B hT hεr).edgeBaseOpen_sub hC) hh,
      hC, hh⟩
  · rintro ⟨-, ⟨x', hx', hq⟩, hh⟩
    refine ⟨S.goodCut_edge_saturated B hT hεr hNb hcw hx' hq.symm hh, ?_⟩
    have hx'2 := hx'.2
    rw [hreg] at hx'2 ⊢
    have h2 : S.toE.toRowsSource.height x ≤ R.edgeLevel := hh
    rw [S.height_eq] at h2
    refine ⟨?_, h2⟩
    rw [mem_preimage, ← hq]
    exact hx'2.1

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

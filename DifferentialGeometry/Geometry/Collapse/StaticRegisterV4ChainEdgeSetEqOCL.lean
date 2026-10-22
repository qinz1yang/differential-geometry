import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEdgeFactsAtOCL
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdgeCompactDomainEFE
import DifferentialGeometry.Geometry.Fibration.ActualStageChainSlimPieceFaces

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem closedCell_two_preconnectedSpace_OCL : PreconnectedSpace (ClosedCell 2) := by
  have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set _) := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
  exact Subtype.preconnectedSpace hconv.isPreconnected

theorem relInt_inter_OCL {Y : Type*} [TopologicalSpace Y] {Bs : Set Y} (K C : Set Y) :
    Subtype.val '' interior (Subtype.val ⁻¹' (K ∩ C) : Set Bs) =
      Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs) ∩
        Subtype.val '' interior (Subtype.val ⁻¹' C : Set Bs) := by
  rw [preimage_inter, interior_inter, image_inter Subtype.val_injective]

theorem relInt_subset_OCL {Y : Type*} [TopologicalSpace Y] {Bs : Set Y} (K : Set Y) :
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
  rw [relInt_inter_OCL]
  ext y
  constructor
  · rintro ⟨⟨hyK, hyC⟩, hn⟩
    by_cases hyiC : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C : Set Bs)
    · exact Or.inl ⟨⟨hyK, fun hyiK => hn ⟨hyiK, hyiC⟩⟩, hyiC⟩
    · have hyF : y ∈ F := hbd ▸ ⟨hyC, hyiC⟩
      exact Or.inr ⟨hKs hyF, hyF⟩
  · rintro (⟨⟨hyK, hyniK⟩, hyiC⟩ | ⟨hyiK, hyF⟩)
    · exact ⟨⟨hyK, relInt_subset_OCL _ hyiC⟩, fun h => hyniK h.1⟩
    · refine ⟨⟨relInt_subset_OCL _ hyiK, hFC hyF⟩, fun h => ?_⟩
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

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem continuous_slimMap_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    Continuous S.chain.slimMap_ZSP35 :=
  (gafStageQ S.F.family.toLocalChartPacketsC14.toLocalChartFamily
    S.F.family.toLocalChartPacketsC14.zero 2).starProjection.continuous.comp
    S.chain.toChain.stage_smooth.2.2.continuous

section At

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2)

theorem goodCut_D₃_reg_OCL :
    (S.goodCut_OCL B hT hεr).D₃.carrier ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (S.goodCut_OCL B hT hεr).D₃.carrier : Set S.chain.slimBs_ZSP35)) := by
  have h := (S.chain.zsp0405_row_ZSP35 hεr).choose_spec.choose_spec
  exact regular_image_from_frontier_OCL S.continuous_slimMap_OCL
    h.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1

theorem goodCut_D₃_bdry_OCL :
    (S.goodCut_OCL B hT hεr).D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' (S.goodCut_OCL B hT hεr).D₃.carrier : Set S.chain.slimBs_ZSP35) =
      (((S.goodCut_OCL B hT hεr).K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' (S.goodCut_OCL B hT hεr).K₃.carrier : Set S.chain.slimBs_ZSP35)) ∩
          Subtype.val '' interior
            (Subtype.val ⁻¹' S.chain.slimC3_ZSP35 : Set S.chain.slimBs_ZSP35)) ∪
        (Subtype.val '' interior
            (Subtype.val ⁻¹' (S.goodCut_OCL B hT hεr).K₃.carrier : Set S.chain.slimBs_ZSP35) ∩
          S.chain.slimFacePoints_ZSP35) := by
  have h := S.chain.zsp03_slim_boundary_eq_ZSP35 hεr
  exact (congrArg (fun D => D \ Subtype.val '' interior
      (Subtype.val ⁻¹' D : Set S.chain.slimBs_ZSP35))
      (S.goodCut_OCL B hT hεr).D₃_eq).trans
    (relInt_inter_boundary_OCL h.1 h.2
      (fun _ hy => (S.goodCut_OCL B hT hεr).K₃_req (Or.inr hy)))

theorem goodCut_edge_saturated_OCL (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C)
    {x x' : M.X} (hx' : x' ∈ (S.goodCut_OCL B hT hεr).edgeSet)
    (hq : S.chain.toGaf02ChainE.cutQ_R74 1 x = S.chain.toGaf02ChainE.cutQ_R74 1 x')
    (hh : S.toE_RGC.toRowsSource_RGC.height x ≤ R.edgeLevel_R74) :
    x ∈ (S.goodCut_OCL B hT hεr).M₂ := by
  have hreg := S.chain.toGaf02ChainE.edgeRegion_eq_sublevel_R74
  have hx'2 := (congrArg (fun A : Set M.X => x' ∈ A) hreg).mp hx'.2
  obtain ⟨⟨hW, hrat⟩, hh'⟩ := hx'2
  have hw : S.chain.toGaf02ChainE.cutQ_R74 1 x' ∈ (S.goodCut_OCL B hT hεr).edgeBaseOpen :=
    (S.goodCut_OCL B hT hεr).edgeBaseOpen_sub ⟨x', hx', rfl⟩
  obtain ⟨φ, hφ, hr, -⟩ := S.goodCut_edge_disk_OCL B hT hNb hcw hεr hw
  have hh'' : S.toE_RGC.toRowsSource_RGC.height x' ≤ R.edgeLevel_R74 := by
    rw [S.height_eq_OCL]
    exact hh'
  have hxs : x ∈ range φ :=
    (congrArg (fun A : Set M.X => x ∈ A) hr).mpr ⟨hq, hh⟩
  have hx's : x' ∈ range φ :=
    (congrArg (fun A : Set M.X => x' ∈ A) hr).mpr ⟨rfl, hh''⟩
  let cc : S.chain.toGaf02ChainE.edgeBaseOpens_EFE := ⟨⟨_, hW⟩, hrat⟩
  have hsub : range φ ⊆ Subtype.val '' {y : S.chain.toGaf02ChainE.edgeSource_EFE |
      S.chain.toGaf02ChainE.edgeProj_EFE y = cc ∧
        S.chain.toGaf02ChainE.edgeHeight_EFE y ≤ 4 * R.later.excl.Δ} := by
    intro y hy
    have hy' := (congrArg (fun A : Set M.X => y ∈ A) hr).mp hy
    have h2 := hy'.2
    rw [S.height_eq_OCL] at h2
    exact (congrArg (fun A : Set M.X => y ∈ A)
      (S.chain.toGaf02ChainE.edgeDisk_eq_EFE R.two_le_Δ_EDP23 cc)).mpr ⟨hy'.1, h2⟩
  obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec_OCL hεr
  have hsat := S.chain.edgeDisk_face_saturated_EFE hεr R.two_le_Δ_EDP23
    (S.chain.slimK₃_OCL hεr) (S.chain.slimD₃_OCL hεr) hD hKs hKF
    (S.goodCut_D₃_reg_OCL B hT hεr) (S.goodCut_D₃_bdry_OCL B hT hεr) cc
  letI : PreconnectedSpace (ClosedCell 2) := closedCell_two_preconnectedSpace_OCL
  exact range_subset_of_frontier_saturation_OCL hφ.isEmbedding.continuous
    hsub hsat hx's hx'.1 hxs

theorem goodCut_edgeSet_eq_OCL (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C) :
    (S.goodCut_OCL B hT hεr).edgeSet =
      gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1 ∩
        (S.chain.toGaf02ChainE.cutQ_R74 1 ⁻¹' (S.goodCut_OCL B hT hεr).C₂ ∩
          {p | S.toE_RGC.toRowsSource_RGC.height p ≤ R.edgeLevel_R74}) := by
  have hreg := S.chain.toGaf02ChainE.edgeRegion_eq_sublevel_R74
  ext x
  constructor
  · intro hx
    have hx2 := hx.2
    rw [hreg] at hx2
    have hC : S.chain.toGaf02ChainE.cutQ_R74 1 x ∈ (S.goodCut_OCL B hT hεr).C₂ := ⟨x, hx, rfl⟩
    have hh : S.toE_RGC.toRowsSource_RGC.height x ≤ R.edgeLevel_R74 := by
      rw [S.height_eq_OCL]
      exact hx2.2
    exact ⟨S.goodCut_edge_local_OCL B hT hεr ((S.goodCut_OCL B hT hεr).edgeBaseOpen_sub hC) hh,
      hC, hh⟩
  · rintro ⟨-, ⟨x', hx', hq⟩, hh⟩
    refine ⟨S.goodCut_edge_saturated_OCL B hT hεr hNb hcw hx' hq.symm hh, ?_⟩
    have hx'2 := hx'.2
    rw [hreg] at hx'2 ⊢
    have h2 : S.toE_RGC.toRowsSource_RGC.height x ≤ R.edgeLevel_R74 := hh
    rw [S.height_eq_OCL] at h2
    refine ⟨?_, h2⟩
    rw [mem_preimage, ← hq]
    exact hx'2.1

end At

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse

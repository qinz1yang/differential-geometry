module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFaceSets
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFrontier
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance facesCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance faces_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

def hdisk : Set Wc.Carrier :=
  {p | sphereSecondRe p = 4 / 5 ∧ RadialBand.height p ≤ -(7 / 8 : ℝ)}

theorem mem_edgeParent_of_sphereSecondRe_le_and_height_le {p : Wc.Carrier} (hu : sphereSecondRe p ≤ 4 / 5)
    (hh : RadialBand.height p ≤ -(7 / 8 : ℝ)) : p ∈ edgeParent := by
  have hs : ‖sphereFirst p.val‖ ^ 2 ≤ 1 / 16 := by
    rw [height_eq_of_first] at hh
    linarith
  have hn := norm_sphereFirst_sq_add p.val
  have hk : kap < ‖sphereSecond p.val‖ := by
    have h0 := norm_nonneg (sphereSecond p.val)
    norm_num [kap]
    nlinarith
  refine ⟨by linarith, ?_⟩
  have : (sphereSecond p.val).re ≤ 4 / 5 := hu
  change (sphereSecond p.val).re < ‖sphereSecond p.val‖
  norm_num [kap] at hk
  linarith

theorem fibreSet_sub_hdisk {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) : fibreSet τ ⊆ hdisk := by
  rintro y ⟨hy, ht, hs⟩
  refine ⟨(tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths hy).1 (by rw [ht]; exact hτ), ?_⟩
  rw [height_eq_of_first]
  linarith

theorem hdisk_sub_fibreSet {y : Wc.Carrier} (hy : y ∈ hdisk) :
    ∃ τ : ℝ, (τ = 0 ∨ τ = 1) ∧ y ∈ fibreSet τ := by
  have hp : y ∈ edgeParent := mem_edgeParent_of_sphereSecondRe_le_and_height_le hy.1.le hy.2
  refine ⟨tOf (sphereSecond y.val), (tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths hp).2 hy.1, hp, rfl, ?_⟩
  have h := hy.2
  rw [height_eq_of_first] at h
  linarith

def coordE (c : Base1) : ℝ := (c.val : EuclideanSpace ℝ (Fin 1)) 0

theorem rows_disk (c : rows.edge.Base) :
    rows.edge.disk c = fibreSet (coordE c) :=
  disk_eq ballZeroDomainsL c

theorem rows_residualSet_ball :
    rows.slimPieces.residualSet ballRes = {p | sphereSecondRe p = 4 / 5} :=
  residualSet_ball

theorem rows_residualSet_cusp :
    rows.slimPieces.residualSet cuspRes = {p | RadialBand.height p = -(1 / 4 : ℝ)} :=
  residualSet_cusp

theorem edgeEnd_val (e : rows.edge.EdgeEnd) :
    coordE e.1 = 0 ∨ coordE e.1 = 1 := by
  have h : e.1 ∈ frontier (Subtype.val ⁻¹' edgeC2 : Set Base1) := e.2
  rw [frontier_cbase] at h
  exact h

def endAt (τ : ℝ) (hτ : τ = 0 ∨ τ = 1) : rows.edge.EdgeEnd :=
  ⟨⟨EuclideanSpace.single (0 : Fin 1) τ, trivial⟩, by
    change (⟨EuclideanSpace.single (0 : Fin 1) τ, trivial⟩ : Base1) ∈
      frontier (Subtype.val ⁻¹' edgeC2 : Set Base1)
    rw [frontier_cbase]
    simpa using hτ⟩

theorem horizontalDisks : rows.edge.horizontalDisks = hdisk := by
  unfold EdgeBundle.horizontalDisks
  ext y
  constructor
  · intro hy
    obtain ⟨e, he⟩ := mem_iUnion.1 hy
    exact fibreSet_sub_hdisk (edgeEnd_val e) ((Set.ext_iff.1 (rows_disk e.1) y).1 he)
  · intro hy
    obtain ⟨τ, hτ, hmem⟩ := hdisk_sub_fibreSet hy
    refine mem_iUnion.2 ⟨endAt τ hτ, ?_⟩
    refine (Set.ext_iff.1 (rows_disk (endAt τ hτ).1) y).2 ?_
    change y ∈ fibreSet (EuclideanSpace.single (0 : Fin 1) τ 0)
    simpa using hmem

theorem relInt_hdisk :
    Topology.relInterior slimPieces.residualBoundary hdisk =
      {p | p ∈ slimPieces.residualBoundary ∧ sphereSecondRe p = 4 / 5 ∧
        RadialBand.height p < -(7 / 8 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxD' : x ∈ Subtype.val ⁻¹' hdisk := interior_subset hx
    have hxD : x.val ∈ hdisk := hxD'
    refine ⟨x.2, hxD.1, ?_⟩
    by_contra hlt
    have heq : RadialBand.height x.val = -(7 / 8 : ℝ) := le_antisymm hxD.2 (not_lt.mp hlt)
    have hfreq := frequently_sphere_above_level hxD.1 heq
    obtain ⟨V, hV, hVsub⟩ := (mem_nhds_subtype slimPieces.residualBoundary x _).1
      (isOpen_interior.mem_nhds hx)
    obtain ⟨y, ⟨hyu, hyh⟩, hyV⟩ := (hfreq.and_eventually hV).exists
    have hyA : y ∈ slimPieces.residualBoundary :=
      (Set.ext_iff.1 slimPieces_boundary_eq y).2 (Or.inl hyu)
    have h1 := interior_subset (hVsub (show (⟨y, hyA⟩ : slimPieces.residualBoundary) ∈ _ from hyV))
    have h2 : RadialBand.height y ≤ -(7 / 8 : ℝ) := h1.2
    linarith
  · rintro ⟨hA, hu, hlt⟩
    refine ⟨⟨p, hA⟩, ?_, rfl⟩
    refine mem_interior.2 ⟨{x : slimPieces.residualBoundary |
      RadialBand.height x.val < -(7 / 8 : ℝ)}, ?_, ?_, hlt⟩
    · intro x hx
      have hxA : x.val ∈ ({p | sphereSecondRe p = 4 / 5} ∪ {p | RadialBand.height p = -(1 / 4 : ℝ)} :
          Set Wc.Carrier) := (Set.ext_iff.1 slimPieces_boundary_eq x.val).1 x.2
      rcases hxA with hxu | hxc
      · exact ⟨hxu, hx.le⟩
      · exfalso
        have : RadialBand.height x.val = -(1 / 4 : ℝ) := hxc
        have hx' : RadialBand.height x.val < -(7 / 8 : ℝ) := hx
        linarith
    · exact isOpen_lt (RadialBand.height_continuous.comp continuous_subtype_val) continuous_const

def faces : JunctionFaceFacts (stageGeometry ballZeroDomainsL)
    (cutChoice ballZeroDomainsL) rows where
  horizontal _ := ballRes
  horizontal_disk e := by
    intro y hy
    have h1 : y ∈ fibreSet (coordE e.1) := (Set.ext_iff.1 (rows_disk e.1) y).1 hy
    exact (Set.ext_iff.1 rows_residualSet_ball y).2
      (fibreSet_sub_hdisk (edgeEnd_val e) h1).1
  edge_faces F := by
    rcases res_cases F with rfl | rfl
    · rw [rows_residualSet_ball, edgeSet_eq]
      ext p
      constructor
      · rintro ⟨⟨_, hh⟩, hu⟩
        have hp : p ∈ rows.edge.horizontalDisks := by
          rw [horizontalDisks]
          exact ⟨hu, hh⟩
        obtain ⟨e, he⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨rfl, he⟩⟩
      · intro hp
        obtain ⟨e, hp⟩ := mem_iUnion.1 hp
        obtain ⟨-, hp⟩ := mem_iUnion.1 hp
        have hq : p ∈ rows.edge.horizontalDisks := mem_iUnion.2 ⟨e, hp⟩
        rw [horizontalDisks] at hq
        exact ⟨⟨hq.1.le, hq.2⟩, hq.1⟩
    · rw [rows_residualSet_cusp, edgeSet_eq]
      ext p
      constructor
      · rintro ⟨⟨_, h3⟩, h2⟩
        have h2' : RadialBand.height p = -(1 / 4 : ℝ) := h2
        have h3' : RadialBand.height p ≤ -(7 / 8 : ℝ) := h3
        linarith
      · intro hp
        obtain ⟨e, hp⟩ := mem_iUnion.1 hp
        obtain ⟨h, -⟩ := mem_iUnion.1 hp
        exact (ballRes_ne_cuspRes h).elim
  frontier_M2 := frontier_regionTwo_eq_sphereSecondRe_level_union_height_level.trans slimPieces_boundary_eq.symm
  region_boundary := by
    change (cutChoice ballZeroDomainsL).M₃ ∩ slimPieces.residualBoundary =
      slimPieces.residualBoundary \ Topology.relInterior slimPieces.residualBoundary
        rows.edge.horizontalDisks
    rw [regionThree_eq_sphereSecondRe_le_and_height_mem_Icc, horizontalDisks, relInt_hdisk]
    ext p
    constructor
    · rintro ⟨⟨hu, h1, h2⟩, hbd⟩
      exact ⟨hbd, fun hn => absurd h1 (not_le.2 hn.2.2)⟩
    · rintro ⟨hbd, hn⟩
      have hbd' : p ∈ ({p | sphereSecondRe p = 4 / 5} ∪ {p | RadialBand.height p = -(1 / 4 : ℝ)} :
          Set Wc.Carrier) := (Set.ext_iff.1 slimPieces_boundary_eq p).1 hbd
      refine ⟨?_, hbd⟩
      rcases hbd' with hu | hc
      · have hh : RadialBand.height p < -(1 / 4 : ℝ) := height_lt_of_uW hu
        refine ⟨hu.le, ?_, hh.le⟩
        by_contra hlt
        exact hn ⟨hbd, hu, not_le.1 hlt⟩
      · have hu : sphereSecondRe p < 4 / 5 := uW_lt_kap_of_height hc
        have hh : RadialBand.height p = -(1 / 4 : ℝ) := hc
        exact ⟨hu.le, by rw [hh]; norm_num, hh.le⟩
  slim_M2 := by
    rw [slimSet_eq]
    refine (empty_inter _).trans ?_
    symm
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨e, -⟩ := mem_iUnion.1 hp
    exact end_false e.1
  shared_removed σ := (end_false σ.1).elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

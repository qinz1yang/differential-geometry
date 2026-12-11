module

public import DifferentialGeometry.Topology.RelativeInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRegions
public import DifferentialGeometry.Analysis.Calculus.RegularRegion

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance faceSetsCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance faceSets_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

local instance faceSetsBallCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance faceSets_ball_isManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

def ballPoint : ClosedCell 3 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩

theorem ballPoint_boundary : ballPoint ∈ (𝓡∂ 3).boundary (ClosedCell 3) := by
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  simp [ballPoint]

theorem ballBoundary_preconnected : IsPreconnected ((𝓡∂ 3).boundary (ClosedCell 3)) := by
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  have himg : (Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ''
      {x : ClosedCell 3 | ‖x.val‖ = 1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
      exact hx
    · intro hy
      have hy' : ‖y‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hy
      exact ⟨⟨y, hy'.le⟩, hy', rfl⟩
  have hs := isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)) 0 1
  rw [← himg] at hs
  exact (Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1 hs

def ballFace : ModelBoundaryFace capPiece :=
  ⟨(𝓡∂ 3).boundary (ClosedCell 3), ballPoint, ballPoint_boundary,
    (ballBoundary_preconnected.connectedComponentIn ballPoint_boundary).symm⟩

theorem ballFace_unique (F : ModelBoundaryFace capPiece) : F = ballFace := by
  obtain ⟨K, x, hx, hK⟩ := F
  exact Subtype.ext (hK.trans
    (ballBoundary_preconnected.connectedComponentIn hx))

theorem ballFace_image :
    capPiece.map '' ballFace.1 = {p | sphereSecondRe p = 4 / 5} := by
  ext p
  have h1 : p ∈ pieceBoundary capPiece ↔ ratioBall p = 0 := by
    rw [pieceBoundary_capPiece]
    exact Iff.rfl
  rw [ratioBall_eq_zero_iff] at h1
  exact h1

theorem cuspFace_image :
    RadialTorusCusp.cuspPiece.map '' (RadialTorusCores.radialCuspCores.internalModelFace 0).1 =
      {p | Models.height p = -(1 / 4 : ℝ)} := by
  change RadialTorusCusp.cuspToCarrier '' range (Models.cuspEnd true) = _
  rw [← range_comp]
  change range (fun t => RadialTorusCusp.cuspPiece.map (Models.cuspEnd true t)) = _
  rw [RadialTorusCores.cuspEnd_map_range true]
  rfl

def ball0 : Fin ballZeroDomainsL.count := ⟨0, Nat.one_pos⟩

local instance ballCountSubsingleton : Subsingleton (Fin ballZeroDomainsL.count) :=
  inferInstanceAs (Subsingleton (Fin 1))

def ballNb : NeighbourFace ballZeroDomainsL RadialTorusCores.radialCuspCores :=
  .inl ⟨ball0, ballFace⟩

def cuspNb : NeighbourFace ballZeroDomainsL RadialTorusCores.radialCuspCores :=
  .inr ⟨0, ⟨RadialTorusCores.radialCuspCores.internalModelFace 0, rfl⟩⟩

theorem neighbour_cases (F : NeighbourFace ballZeroDomainsL RadialTorusCores.radialCuspCores) :
    F = ballNb ∨ F = cuspNb := by
  cases F with
  | inl F =>
    obtain ⟨i, face⟩ := F
    have hi : i = ball0 := Subsingleton.elim _ _
    subst hi
    left
    rw [ballFace_unique face]
    rfl
  | inr F =>
    obtain ⟨b, face, hface⟩ := F
    have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
    subst hb
    subst hface
    right
    rfl

theorem neighbourSet_ball : neighbourSet ballNb = {p | sphereSecondRe p = 4 / 5} :=
  ballFace_image

theorem neighbourSet_cusp :
    neighbourSet cuspNb = {p | Models.height p = -(1 / 4 : ℝ)} :=
  cuspFace_image

theorem end_false (e : SolidTorusRows.slimPieces.End) : False := e.1.1.elim0

def ballRes : SolidTorusRows.slimPieces.ResidualFace :=
  .inl ⟨ballNb, fun e => (end_false e).elim⟩

def cuspRes : SolidTorusRows.slimPieces.ResidualFace :=
  .inl ⟨cuspNb, fun e => (end_false e).elim⟩

theorem res_cases (F : SolidTorusRows.slimPieces.ResidualFace) : F = ballRes ∨ F = cuspRes := by
  cases F with
  | inl F =>
    obtain ⟨G, hG⟩ := F
    rcases neighbour_cases G with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | inr e => exact (end_false e.1).elim

theorem ballRes_ne_cuspRes : ballRes ≠ cuspRes := by
  intro h
  exact Sum.inl_ne_inr (Subtype.ext_iff.mp (Sum.inl.inj h))

theorem residualSet_ball : SolidTorusRows.slimPieces.residualSet ballRes = {p | sphereSecondRe p = 4 / 5} :=
  neighbourSet_ball

theorem residualSet_cusp : SolidTorusRows.slimPieces.residualSet cuspRes =
    {p | Models.height p = -(1 / 4 : ℝ)} :=
  neighbourSet_cusp

theorem slimPieces_boundary_eq : SolidTorusRows.slimPieces.residualBoundary =
    {p | sphereSecondRe p = 4 / 5} ∪ {p | Models.height p = -(1 / 4 : ℝ)} := by
  unfold SlimPieces.residualBoundary
  ext p
  constructor
  · intro hp
    obtain ⟨F, hF⟩ := mem_iUnion.1 hp
    rcases res_cases F with h | h
    · rw [h, residualSet_ball] at hF
      exact Or.inl hF
    · rw [h, residualSet_cusp] at hF
      exact Or.inr hF
  · rintro (hp | hp)
    · exact mem_iUnion.2 ⟨ballRes, by rw [residualSet_ball]; exact hp⟩
    · exact mem_iUnion.2 ⟨cuspRes, by rw [residualSet_cusp]; exact hp⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance frontierCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance frontier_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem regionOneSet_isClosed : IsClosed regionOneSet :=
  (isClosed_le continuous_uW continuous_const).inter
    (isClosed_le Models.height_continuous continuous_const)

theorem frontier_regionTwo_eq_sphereSecondRe_level_union_height_level : frontier (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₂ =
    {p | sphereSecondRe p = 4 / 5} ∪ {p | Models.height p = -(1 / 4 : ℝ)} := by
  rw [regionTwo_eq_regionOneSet]
  have hf_gt : ∀ p, sphereSecondRe p = 4 / 5 → ∃ᶠ y in nhds p, 4 / 5 < sphereSecondRe y := by
    intro p hp
    have hr : ratioBall p = 0 := ratioBall_eq_zero_iff.2 hp
    have hip : (𝓡∂ 3).IsInteriorPoint p :=
      isInteriorPoint_of_height (by linarith only [height_lt_of_uW hp])
    have hfreq : ∃ᶠ y in nhds p, ratioBall y < 0 := by
      simpa only [hr] using frequently_lt_of_mfderiv hip (ratioBall_regular p hr)
    exact hfreq.mono fun y hy => by
      have hy' : ratioBall y = 4 / 5 - sphereSecondRe y := rfl
      linarith only [hy, hy']
  have hg_gt : ∀ p, Models.height p = -(1 / 4 : ℝ) →
      ∃ᶠ y in nhds p, -(1 / 4 : ℝ) < Models.height y := by
    intro p hp
    have hip : (𝓡∂ 3).IsInteriorPoint p :=
      isInteriorPoint_of_height (by rw [hp]; norm_num)
    have hreg := RadialTorusCores.carrier_height_regular p
      ⟨by rw [hp]; norm_num, by rw [hp]; norm_num⟩
    simpa only [hp] using frequently_gt_of_mfderiv hip hreg
  exact _root_.DifferentialGeometry.frontier_inter_sublevel_eq_union_levels
    continuous_uW Models.height_continuous
    (fun p hp => height_lt_of_uW hp)
    (fun p hp => uW_lt_kap_of_height hp) hf_gt hg_gt

theorem tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths {w : Wc.Carrier} (hw : w ∈ edgeParent) :
    (tOf (sphereSecond w.val) = 0 ∨ tOf (sphereSecond w.val) = 1) ↔
      sphereSecondRe w = 4 / 5 := by
  have hk := kap_lt_norm_of_edgeParent hw
  have hre : (sphereSecond w.val).re < ‖sphereSecond w.val‖ := hw.2
  have hid := four_t hk hre
  have hl := lam1_pos_of_re_lt_norm_and_kap_lt_norm hre hk
  set t := tOf (sphereSecond w.val) with ht
  have hkap : kap = 4 / 5 := rfl
  have hu : sphereSecondRe w = (sphereSecond w.val).re := rfl
  rw [hu]
  constructor
  · intro h
    have h0 : 4 * t * (1 - t) = 0 := by rcases h with h | h <;> rw [h] <;> ring
    rw [h0] at hid
    have : kap - (sphereSecond w.val).re = 0 := by
      rcases mul_eq_zero.1 hid.symm with h1 | h1
      · exact absurd h1 hl.ne'
      · exact h1
    linarith only [this, hkap]
  · intro h
    have h0 : kap - (sphereSecond w.val).re = 0 := by linarith only [h, hkap]
    rw [h0, mul_zero] at hid
    have h1 : t * (1 - t) = 0 := by linarith only [hid]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (by linarith only [h2])

theorem frequently_sphere_above_level {p : Wc.Carrier} (hpu : sphereSecondRe p = 4 / 5)
    (hh : Models.height p = -(7 / 8 : ℝ)) :
    ∃ᶠ y in nhds p, sphereSecondRe y = 4 / 5 ∧ -(7 / 8 : ℝ) < Models.height y := by
  have hs : ‖sphereFirst p.val‖ ^ 2 = 1 / 16 := by
    rw [height_eq_of_first] at hh
    linarith only [hh]
  have hn := norm_sphereFirst_sq_add p.val
  have hk : kap < ‖sphereSecond p.val‖ := by
    have h0 := norm_nonneg (sphereSecond p.val)
    have h1 : ‖sphereSecond p.val‖ ^ 2 = 15 / 16 := by linarith only [hn, hs]
    rw [kap]
    nlinarith only [h0, h1]
  have hy : p ∈ edgeParent := by
    refine ⟨by linarith only [hs], ?_⟩
    have : (sphereSecond p.val).re = 4 / 5 := hpu
    rw [kap] at hk
    rw [this]
    exact hk
  set x₀ := edgeInv p.val with hx₀
  have hρ : rho2 x₀ = 1 := by
    rw [hx₀, rho2_edgeInv, hs]
    norm_num
  have hsrc : rho2 x₀ < 4 := by rw [hρ]; norm_num
  have ht0 : tOf (sphereSecond p.val) = 0 ∨ tOf (sphereSecond p.val) = 1 :=
    (tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths hy).2 hpu
  have hpt : edgeToW x₀ = p := Subtype.ext (edgeMap_edgeInv hy)
  have hcont : ContinuousAt (fun ε => edgeToW (radPath x₀ ε)) 0 := by
    have h1 : ContinuousAt edgeToW (radPath x₀ 0) := by
      rw [radPath_zero]
      exact continuousOn_edgeToW.continuousAt (isOpen_edgeSource.mem_nhds hsrc)
    exact h1.comp (continuous_radPath x₀).continuousAt
  have htend : Filter.Tendsto (fun ε => edgeToW (radPath x₀ ε)) (nhdsWithin 0 (Ioi 0))
      (nhds p) := by
    have h0 : edgeToW (radPath x₀ 0) = p := by rw [radPath_zero]; exact hpt
    have := hcont.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine htend.frequently ?_
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  have hρε : rho2 (radPath x₀ ε) = (1 + ε) ^ 2 := by
    rw [rho2_radPath, hρ, mul_one]
  have hlt : rho2 (radPath x₀ ε) < 4 := by
    rw [hρε]
    nlinarith only [hε.1, hε.2]
  have hpar := edgeToW_mem_parent hlt
  have hseq := sphereFirst_sq_edgeToW hlt
  rw [hρε] at hseq
  have hheight : Models.height (edgeToW (radPath x₀ ε)) = (1 + ε) ^ 2 / 8 - 1 := by
    rw [height_eq_of_first]
    simp only [edgeToW] at hseq ⊢
    rw [hseq]
    ring
  refine ⟨?_, ?_⟩
  · refine (tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths hpar).1 ?_
    rw [tOf_edgeToW hlt, radPath_two]
    have : x₀ 2 = tOf (sphereSecond p.val) := by rw [hx₀, edgeInv_two]
    rw [this]
    exact ht0
  · rw [hheight]
    nlinarith only [hε.1, hε.2]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end
end

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance facesCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance faces_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

def hdisk : Set Wc.Carrier :=
  {p | sphereSecondRe p = 4 / 5 ∧ Models.height p ≤ -(7 / 8 : ℝ)}

theorem mem_edgeParent_of_sphereSecondRe_le_and_height_le {p : Wc.Carrier} (hu : sphereSecondRe p ≤ 4 / 5)
    (hh : Models.height p ≤ -(7 / 8 : ℝ)) : p ∈ edgeParent := by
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

def coordE (c : SolidTorusEdgeBase.Base1) : ℝ := (c.val : EuclideanSpace ℝ (Fin 1)) 0

theorem rows_disk (c : SolidTorusRows.rows.edge.Base) :
    SolidTorusRows.rows.edge.disk c = fibreSet (coordE c) :=
  SolidTorusEdgeBundle.disk_eq ballZeroDomainsL c

theorem rows_residualSet_ball :
    SolidTorusRows.rows.slimPieces.residualSet ballRes = {p | sphereSecondRe p = 4 / 5} :=
  residualSet_ball

theorem rows_residualSet_cusp :
    SolidTorusRows.rows.slimPieces.residualSet cuspRes = {p | Models.height p = -(1 / 4 : ℝ)} :=
  residualSet_cusp

theorem edgeEnd_val (e : SolidTorusRows.rows.edge.EdgeEnd) :
    coordE e.1 = 0 ∨ coordE e.1 = 1 := by
  have h : e.1 ∈ frontier (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) := e.2
  rw [SolidTorusEdgeBase.frontier_cbase] at h
  exact h

def endAt (τ : ℝ) (hτ : τ = 0 ∨ τ = 1) : SolidTorusRows.rows.edge.EdgeEnd :=
  ⟨⟨EuclideanSpace.single (0 : Fin 1) τ, trivial⟩, by
    change (⟨EuclideanSpace.single (0 : Fin 1) τ, trivial⟩ : SolidTorusEdgeBase.Base1) ∈
      frontier (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1)
    rw [SolidTorusEdgeBase.frontier_cbase]
    simpa using hτ⟩

theorem horizontalDisks : SolidTorusRows.rows.edge.horizontalDisks = hdisk := by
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
    Topology.relInterior SolidTorusRows.slimPieces.residualBoundary hdisk =
      {p | p ∈ SolidTorusRows.slimPieces.residualBoundary ∧ sphereSecondRe p = 4 / 5 ∧
        Models.height p < -(7 / 8 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxD' : x ∈ Subtype.val ⁻¹' hdisk := interior_subset hx
    have hxD : x.val ∈ hdisk := hxD'
    refine ⟨x.2, hxD.1, ?_⟩
    by_contra hlt
    have heq : Models.height x.val = -(7 / 8 : ℝ) := le_antisymm hxD.2 (not_lt.mp hlt)
    have hfreq := frequently_sphere_above_level hxD.1 heq
    obtain ⟨V, hV, hVsub⟩ := (mem_nhds_subtype SolidTorusRows.slimPieces.residualBoundary x _).1
      (isOpen_interior.mem_nhds hx)
    obtain ⟨y, ⟨hyu, hyh⟩, hyV⟩ := (hfreq.and_eventually hV).exists
    have hyA : y ∈ SolidTorusRows.slimPieces.residualBoundary :=
      (Set.ext_iff.1 slimPieces_boundary_eq y).2 (Or.inl hyu)
    have h1 := interior_subset (hVsub (show (⟨y, hyA⟩ : SolidTorusRows.slimPieces.residualBoundary) ∈ _ from hyV))
    have h2 : Models.height y ≤ -(7 / 8 : ℝ) := h1.2
    linarith
  · rintro ⟨hA, hu, hlt⟩
    refine ⟨⟨p, hA⟩, ?_, rfl⟩
    refine mem_interior.2 ⟨{x : SolidTorusRows.slimPieces.residualBoundary |
      Models.height x.val < -(7 / 8 : ℝ)}, ?_, ?_, hlt⟩
    · intro x hx
      have hxA : x.val ∈ ({p | sphereSecondRe p = 4 / 5} ∪ {p | Models.height p = -(1 / 4 : ℝ)} :
          Set Wc.Carrier) := (Set.ext_iff.1 slimPieces_boundary_eq x.val).1 x.2
      rcases hxA with hxu | hxc
      · exact ⟨hxu, hx.le⟩
      · exfalso
        have : Models.height x.val = -(1 / 4 : ℝ) := hxc
        have hx' : Models.height x.val < -(7 / 8 : ℝ) := hx
        linarith
    · exact isOpen_lt (Models.height_continuous.comp continuous_subtype_val) continuous_const

def faces : JunctionFaceFacts (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) SolidTorusRows.rows where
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
        have hp : p ∈ SolidTorusRows.rows.edge.horizontalDisks := by
          rw [horizontalDisks]
          exact ⟨hu, hh⟩
        obtain ⟨e, he⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨rfl, he⟩⟩
      · intro hp
        obtain ⟨e, hp⟩ := mem_iUnion.1 hp
        obtain ⟨-, hp⟩ := mem_iUnion.1 hp
        have hq : p ∈ SolidTorusRows.rows.edge.horizontalDisks := mem_iUnion.2 ⟨e, hp⟩
        rw [horizontalDisks] at hq
        exact ⟨⟨hq.1.le, hq.2⟩, hq.1⟩
    · rw [rows_residualSet_cusp, edgeSet_eq]
      ext p
      constructor
      · rintro ⟨⟨_, h3⟩, h2⟩
        have h2' : Models.height p = -(1 / 4 : ℝ) := h2
        have h3' : Models.height p ≤ -(7 / 8 : ℝ) := h3
        linarith
      · intro hp
        obtain ⟨e, hp⟩ := mem_iUnion.1 hp
        obtain ⟨h, -⟩ := mem_iUnion.1 hp
        exact (ballRes_ne_cuspRes h).elim
  frontier_M₂_eq_residualBoundary := frontier_regionTwo_eq_sphereSecondRe_level_union_height_level.trans slimPieces_boundary_eq.symm
  region_boundary := by
    change (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₃ ∩ SolidTorusRows.slimPieces.residualBoundary =
      SolidTorusRows.slimPieces.residualBoundary \ Topology.relInterior SolidTorusRows.slimPieces.residualBoundary
        SolidTorusRows.rows.edge.horizontalDisks
    rw [regionThree_eq_sphereSecondRe_le_and_height_mem_Icc, horizontalDisks, relInt_hdisk]
    ext p
    constructor
    · rintro ⟨⟨hu, h1, h2⟩, hbd⟩
      exact ⟨hbd, fun hn => absurd h1 (not_le.2 hn.2.2)⟩
    · rintro ⟨hbd, hn⟩
      have hbd' : p ∈ ({p | sphereSecondRe p = 4 / 5} ∪ {p | Models.height p = -(1 / 4 : ℝ)} :
          Set Wc.Carrier) := (Set.ext_iff.1 slimPieces_boundary_eq p).1 hbd
      refine ⟨?_, hbd⟩
      rcases hbd' with hu | hc
      · have hh : Models.height p < -(1 / 4 : ℝ) := height_lt_of_uW hu
        refine ⟨hu.le, ?_, hh.le⟩
        by_contra hlt
        exact hn ⟨hbd, hu, not_le.1 hlt⟩
      · have hu : sphereSecondRe p < 4 / 5 := uW_lt_kap_of_height hc
        have hh : Models.height p = -(1 / 4 : ℝ) := hc
        exact ⟨hu.le, by rw [hh]; norm_num, hh.le⟩
  slimSet_inter_M₂_eq_iUnion_endSet := by
    rw [slimSet_eq]
    refine (empty_inter _).trans ?_
    symm
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨e, -⟩ := mem_iUnion.1 hp
    exact end_false e.1
  shared_removed σ := (end_false σ.1).elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

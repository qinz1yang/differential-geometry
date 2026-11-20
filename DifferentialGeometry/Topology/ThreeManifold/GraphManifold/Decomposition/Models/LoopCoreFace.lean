module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BasicModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopComplement
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRegion
public import DifferentialGeometry.Topology.Sublevel
public import DifferentialGeometry.Geometry.Boundary.EmbeddingFrontier
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Filter DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Boundary
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def loopComplementModel : Vertex (NoCuts.carrier standardThreeSphereLift.{0}) :=
  .zero loopComplementVertex (.solidTorus (Diffeomorph.refl (𝓡∂ 3) solidTorusSet.{0} ∞))

def loopComplementFace : Set SphereCarrier.{0} :=
  loopComplementVertex.map '' (𝓡∂ 3).boundary loopComplementVertex.Piece

def loopComplementFaceMap (t : Torus) : SphereCarrier.{0} :=
  loopComplementVertex.map (solidTorusBoundary.{0}.torusMap 0 t)

theorem loopComplementFaceMap_range : range loopComplementFaceMap = loopComplementFace := by
  have hb : (𝓡∂ 3).boundary loopComplementVertex.Piece =
      range (fun t => (solidTorusBoundary.{0}.torusMap 0 t : loopComplementVertex.Piece)) := by
    change solidTorusCarrier.{0}.model.boundary solidTorusCarrier.{0}.Carrier =
      range (solidTorusBoundary.{0}.torusMap 0)
    rw [solidTorus_boundary_eq]
    simp only [BoundaryTori.image]
    apply subset_antisymm
    · intro p hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      have he : i = 0 := Subsingleton.elim i 0
      exact he ▸ hi
    · intro p hp
      exact mem_iUnion.mpr ⟨0, hp⟩
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨solidTorusBoundary.{0}.torusMap 0 t, ?_, rfl⟩
    rw [hb]
    exact mem_range_self t
  · rintro ⟨q, hq, rfl⟩
    rw [hb] at hq
    obtain ⟨t, rfl⟩ := hq
    exact ⟨t, rfl⟩

private theorem loopComplementFaceMap_embedding : Topology.IsEmbedding loopComplementFaceMap :=
  loopComplementVertex.isClosedEmbedding_map.isEmbedding.comp
    (solidTorusBoundary.{0}.torusMap_isEmbedding 0)

@[no_expose] def loopComplementFaceModel : loopComplementFace ≃ₜ Circle × Circle :=
  (Homeomorph.setCongr loopComplementFaceMap_range.symm).trans
    loopComplementFaceMap_embedding.toHomeomorph.symm

private theorem loopComplementFace_frontier :
    loopComplementFace = frontier (range loopComplementVertex.map) := by
  exact image_boundary_eq_frontier_of_fullRank_closedEmbedding
    loopComplementVertex.map loopComplementVertex.smooth
    loopComplementVertex.isClosedEmbedding_map
    (fun p => (loopComplementVertex.mfderiv_bijective p).injective) (by simp)

theorem loopComplementFace_height :
    loopComplementFace = {p | cliffordHeight p = 3 / 4} := by
  have hfreq : ∀ q, -cliffordHeight q = -3 / 4 → ∃ᶠ y in 𝓝 q, -3 / 4 < -cliffordHeight y := by
    intro q hq
    have hq34 : cliffordHeight q = 3 / 4 := by linarith
    have hqtarget : q ∈ cliffordSeam.{0}.target := by
      rw [cliffordSeam_target]
      constructor
      · intro h0
        have h := norm_sphereFirst_sq_eq q
        rw [hq34, h0, norm_zero] at h
        norm_num at h
      · intro h0
        have h := norm_sphereSecond_sq_eq q
        rw [hq34, h0, norm_zero] at h
        norm_num at h
    let t := cliffordSeamInv q
    have ht : t ∈ cliffordSeam.{0}.source := cliffordSeam.{0}.map_target hqtarget
    have ht2 : t.2 = 3 / 4 := by
      simp only [t, cliffordSeamInv, hq34]
    have hct : ContinuousAt cliffordSeam.{0} t :=
      (cliffordSeam.{0}.contMDiffOn_toFun.contMDiffAt
        (cliffordSeam.{0}.open_source.mem_nhds ht)).continuousAt
    have hseq : Tendsto (fun n : ℕ => cliffordSeam.{0} (t.1, t.2 - ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 q) := by
      have h2 : Tendsto (fun n : ℕ => t.2 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 t.2) := by
        simpa only [one_div, sub_zero] using
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ => t.2) atTop (𝓝 t.2)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have hp' : Tendsto (fun n : ℕ => (t.1, t.2 - ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (t.1, t.2)) := by
        simpa only [nhds_prod_eq] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => t.1) atTop (𝓝 t.1)).prodMk h2
      have hp : Tendsto (fun n : ℕ => (t.1, t.2 - ((n : ℝ) + 1)⁻¹)) atTop (𝓝 t) := by
        simpa only [Prod.mk.eta] using hp'
      have hqeq : cliffordSeam.{0} t = q := cliffordSeam.{0}.right_inv hqtarget
      have hcomp := hct.tendsto.comp hp
      rw [hqeq] at hcomp
      change Tendsto (fun n : ℕ => cliffordSeam.{0} (t.1, t.2 - ((n : ℝ) + 1)⁻¹)) atTop (𝓝 q) at hcomp
      exact hcomp
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hnU⟩ := (hseq.eventually hU).exists
    refine ⟨cliffordSeam.{0} (t.1, t.2 - ((n : ℝ) + 1)⁻¹), hnU, ?_⟩
    rw [cliffordSeam_apply, cliffordHeight_cliffordSeamMap]
    have heps : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have heps_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    have hlo : -1 ≤ t.2 - ((n : ℝ) + 1)⁻¹ := by linarith
    have hhi : t.2 - ((n : ℝ) + 1)⁻¹ ≤ 1 := by linarith
    rw [seamClamp_of_mem hlo hhi]
    linarith
  have hfr := DifferentialGeometry.Topology.frontier_sublevel_eq_level_of_frequently_gt
    (fun q : SphereCarrier.{0} => -cliffordHeight q) contMDiff_cliffordHeight.continuous.neg
    (-3 / 4) hfreq
  have hsub : {q : SphereCarrier.{0} | -cliffordHeight q ≤ -3 / 4} =
      {q | 3 / 4 ≤ cliffordHeight q} := by
    ext q
    constructor
    · intro h
      change -cliffordHeight q ≤ -3 / 4 at h
      change 3 / 4 ≤ cliffordHeight q
      linarith
    · intro h
      change 3 / 4 ≤ cliffordHeight q at h
      change -cliffordHeight q ≤ -3 / 4
      linarith
  have hlev : {q : SphereCarrier.{0} | -cliffordHeight q = -3 / 4} =
      {q | cliffordHeight q = 3 / 4} := by
    ext q
    constructor
    · intro h
      change -cliffordHeight q = -3 / 4 at h
      change cliffordHeight q = 3 / 4
      linarith
    · intro h
      change cliffordHeight q = 3 / 4 at h
      change -cliffordHeight q = -3 / 4
      linarith
  rw [hsub, hlev] at hfr
  rw [loopComplementFace_frontier, loopComplementVertex_range]
  exact hfr

theorem loopCircleRegion_core_inter :
    loopCircleRegion ∩ Set.range loopComplementVertex.map = loopComplementFace := by
  ext p
  rw [loopComplementFace_height]
  constructor
  · rintro ⟨hr, hc⟩
    rw [loopCircleRegion_shell_fills] at hr
    rcases hr with hs | hf
    · rw [loopComplementVertex_range] at hc
      exact le_antisymm hs.2 hc
    · obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.mp hf
      have hsource : q ∈ (standardLoopBallHandleCycle.rimChart
          ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).source :=
        (standardLoopBallHandleCycle.rim_source _ b).mpr (loopCornerFill_source hq.2)
      exact False.elim (Set.disjoint_left.mp (loopRim_core_disjoint b)
        ((standardLoopBallHandleCycle.rimChart
          ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).map_source hsource) hc)
  · intro hp
    constructor
    · rw [loopCircleRegion_shell_fills]
      exact Or.inl ⟨by rw [hp]; norm_num, le_of_eq hp⟩
    · rw [loopComplementVertex_range]
      exact hp.ge

theorem loopCircleRegion_core_disjoint :
    Disjoint (interior loopCircleRegion) (interior (Set.range loopComplementVertex.map)) := by
  apply Set.disjoint_left.mpr
  intro p hr hc
  have hf : p ∈ loopComplementFace := by
    rw [← loopCircleRegion_core_inter]
    exact ⟨interior_subset hr, interior_subset hc⟩
  rw [loopComplementFace_frontier] at hf
  exact hf.2 hc

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

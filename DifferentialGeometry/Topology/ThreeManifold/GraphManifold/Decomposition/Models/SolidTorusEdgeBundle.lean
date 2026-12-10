module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBase

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBundle

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance edgeBundleCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance edgeBundle_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

variable (Z : ZeroDomains Wc)

abbrev edgeBundle : EdgeBundle Wc :=
  edgeBundleOfCut (SolidTorusEdgeBase.stageGeometry Z) (SolidTorusEdgeBase.cutChoice Z) (SolidTorusEdgeBase.edgeFacts Z)

theorem disk_eq (c : SolidTorusEdgeBase.Base1) :
    (edgeBundle Z).disk c = fibreSet ((c.val : EuclideanSpace ℝ (Fin 1)) 0) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    have hy : x.val ∈ edgeParent := (SolidTorusEdgeBase.stageGeometry Z).edge.restrictParent_le _ x.2
    refine ⟨hy, ?_, hh⟩
    have h0 : (edgeProj ⟨x.val, hy⟩) 0 = (c.val : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun k => (k.val : EuclideanSpace ℝ (Fin 1)) 0) hc
    rw [edgeProj_val] at h0
    exact h0
  · rintro ⟨hy, ht, h1⟩
    refine ⟨⟨y, (SolidTorusEdgeBase.stageGeometry Z).edge.mem_restrictParent_of hy trivial⟩, ⟨?_, h1⟩, rfl⟩
    apply Subtype.ext
    change edgeProj ⟨y, hy⟩ = c.val
    rw [edgeProj_eq_single hy, ht]
    ext i
    fin_cases i
    simp

theorem rim_eq (c : SolidTorusEdgeBase.Base1) :
    (edgeBundle Z).rim c = rimSet ((c.val : EuclideanSpace ℝ (Fin 1)) 0) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    have hy : x.val ∈ edgeParent := (SolidTorusEdgeBase.stageGeometry Z).edge.restrictParent_le _ x.2
    refine ⟨hy, ?_, hh⟩
    have h0 : (edgeProj ⟨x.val, hy⟩) 0 = (c.val : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun k => (k.val : EuclideanSpace ℝ (Fin 1)) 0) hc
    rw [edgeProj_val] at h0
    exact h0
  · rintro ⟨hy, ht, h1⟩
    refine ⟨⟨y, (SolidTorusEdgeBase.stageGeometry Z).edge.mem_restrictParent_of hy trivial⟩, ⟨?_, h1⟩, rfl⟩
    apply Subtype.ext
    change edgeProj ⟨y, hy⟩ = c.val
    rw [edgeProj_eq_single hy, ht]
    ext i
    fin_cases i
    simp

def cbasePoint : SolidTorusEdgeBase.Base1 := ⟨EuclideanSpace.single (0 : Fin 1) 0, trivial⟩

theorem cbasePoint_mem : cbasePoint ∈ (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) := by
  exact ⟨le_refl (0 : ℝ), zero_le_one⟩

def cbaseComp : Component (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) :=
  Component.of cbasePoint_mem

theorem cbaseComp_val :
    cbaseComp.1 = (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) :=
  (show IsPreconnected (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) from by
    rw [SolidTorusEdgeBase.cbase_eq]
    exact SolidTorusEdgeBase.coordHomeo.isPreconnected_preimage.mpr isPreconnected_Icc).connectedComponentIn cbasePoint_mem

theorem actualComponent_eq (C : Component (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1)) :
    C = cbaseComp := by
  apply Subtype.ext
  obtain ⟨x, hx, hC⟩ := C.2
  rw [hC, cbaseComp_val]
  exact (show IsPreconnected (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) from by
    rw [SolidTorusEdgeBase.cbase_eq]
    exact SolidTorusEdgeBase.coordHomeo.isPreconnected_preimage.mpr isPreconnected_Icc).connectedComponentIn hx

def componentEquiv :
    (Fin 1 ⊕ Fin 0) ≃ Component (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) where
  toFun _ := cbaseComp
  invFun _ := Sum.inl 0
  left_inv s := by
    rcases s with i | j
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact j.elim0
  right_inv C := (actualComponent_eq C).symm

def intervalBase (t : Icc (0 : ℝ) 1) : SolidTorusEdgeBase.Base1 :=
  ⟨EuclideanSpace.single (0 : Fin 1) t.val, trivial⟩

theorem intervalBase_embedding :
    IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ intervalBase := by
  exact ((isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)
    (n := ∞)).continuousLinearEquiv_comp SolidTorusEdgeBase.edgeCoordinateLinearEquiv.symm).diffeomorph_comp
    (openDiffeomorphOfForall (I := 𝓡 1)
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) (fun _ => trivial)).symm

theorem intervalBase_range :
    range intervalBase = (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) := by
  ext c
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.2.1, t.2.2⟩
  · intro hc
    refine ⟨⟨(c.val : EuclideanSpace ℝ (Fin 1)) 0, hc⟩, ?_⟩
    apply Subtype.ext
    change EuclideanSpace.single (0 : Fin 1) ((c.val : EuclideanSpace ℝ (Fin 1)) 0) = c.val
    ext i
    fin_cases i
    simp

theorem intervalBase_iccEnd_mem_frontier (b : Bool) :
    intervalBase (iccEnd b) ∈ frontier (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) := by
  rw [SolidTorusEdgeBase.frontier_cbase]
  cases b <;> simp [intervalBase, iccEnd]

def endpointEquiv : (Fin 1 × Bool) ≃
    {c : SolidTorusEdgeBase.Base1 // c ∈ frontier (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1)} where
  toFun p := ⟨intervalBase (iccEnd p.2), intervalBase_iccEnd_mem_frontier p.2⟩
  invFun e := (0, decide ((e.1.val : EuclideanSpace ℝ (Fin 1)) 0 = 1))
  left_inv := by
    rintro ⟨i, b⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases b <;> simp [intervalBase, iccEnd]
  right_inv := by
    rintro ⟨c, hc⟩
    have he : c ∈ {c : SolidTorusEdgeBase.Base1 | (c.val : EuclideanSpace ℝ (Fin 1)) 0 = 0 ∨
        (c.val : EuclideanSpace ℝ (Fin 1)) 0 = 1} := by
      rw [← SolidTorusEdgeBase.frontier_cbase]
      exact hc
    apply Subtype.ext
    apply Subtype.ext
    change EuclideanSpace.single (0 : Fin 1) (iccEnd (decide
      ((c.val : EuclideanSpace ℝ (Fin 1)) 0 = 1))).val = c.val
    rcases he with h0 | h1
    · have hne : ¬ (c.val : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
        rw [h0]
        exact zero_ne_one
      rw [decide_eq_false hne, Manifold.OneManifold.val_eq_single c.val, h0]
      simp [iccEnd]
    · rw [decide_eq_true h1, Manifold.OneManifold.val_eq_single c.val, h1]
      simp [iccEnd]

theorem wholeComponent_eq :
    (edgeBundle Z).wholeComponent cbaseComp = handleSet := by
  ext y
  constructor
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    have hy : x.val ∈ edgeParent := (SolidTorusEdgeBase.stageGeometry Z).edge.restrictParent_le _ x.2
    have hc' : (SolidTorusEdgeBase.stageGeometry Z).edge.restrictProj (SolidTorusEdgeBase.cutChoice Z).edgeBaseOpen x ∈
        (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) := by
      rw [← cbaseComp_val]
      exact hc
    refine ⟨hy, ?_, hh⟩
    have h0 : (edgeProj ⟨x.val, hy⟩) 0 ∈ Icc (0 : ℝ) 1 := hc'
    rw [edgeProj_val] at h0
    exact h0
  · rintro ⟨hy, ht, h1⟩
    refine ⟨⟨y, (SolidTorusEdgeBase.stageGeometry Z).edge.mem_restrictParent_of hy trivial⟩, ⟨?_, h1⟩, rfl⟩
    rw [cbaseComp_val]
    change (edgeProj ⟨y, hy⟩) ∈ SolidTorusEdgeBase.edgeC2
    rw [edgeProj_eq_single hy]
    exact ht

def edgeComponentModels : EdgeComponentModels (edgeBundle Z) where
  intervalCount := 1
  circleCount := 0
  componentEquiv := componentEquiv
  intervalBase _ := intervalBase
  intervalBase_embedding _ := intervalBase_embedding
  intervalBase_range _ := intervalBase_range.trans cbaseComp_val.symm
  circleBase j := j.elim0
  circleBase_embedding j := j.elim0
  circleBase_range j := j.elim0
  endpointEquiv := endpointEquiv
  endpointEquiv_apply _ _ := rfl
  intervalTriv _ := edgeHandle
  intervalTriv_range _ := by
    change range handleMap = _
    exact range_handleMap.trans (wholeComponent_eq Z).symm
  intervalTriv_proj _ w t := by
    have hp := rho2_handleEuclid_lt (w, t)
    have hy : handleMap (w, t) ∈ edgeParent := edgeToW_mem_parent hp
    refine ⟨(SolidTorusEdgeBase.stageGeometry Z).edge.mem_restrictParent_of hy trivial, ?_⟩
    apply Subtype.ext
    change edgeProj ⟨handleMap (w, t), hy⟩ = EuclideanSpace.single (0 : Fin 1) t.val
    rw [edgeProj_eq_single hy]
    congr 1
    change tOf (sphereSecond (edgeToW (handleEuclid (w, t))).val) = t.val
    rw [tOf_edgeToW hp, handleEuclid_apply]
    exact ofCoords_two (w.val 0) (w.val 1) t.val
  intervalTriv_disk _ t := by
    rw [disk_eq]
    change range (fun w : ClosedCell 2 => edgeToW (cellPt w t.val)) = _
    exact range_edgeSlice t.val
  intervalTriv_rim _ t := by
    rw [rim_eq]
    change (fun w : ClosedCell 2 => edgeToW (cellPt w t.val)) '' diskRim = _
    exact slice_rim t.val
  circleTriv j := j.elim0
  circleTriv_smooth j := j.elim0
  circleTriv_mfderiv j := j.elim0
  circleTriv_injective j := j.elim0
  circleTriv_range j := j.elim0
  circleTriv_proj j := j.elim0
  circleTriv_disk j := j.elim0
  circleTriv_rim j := j.elim0

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBundle

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleRestriction
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskFibrationCircleProduct
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Edges

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskChartsProduct : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothProduct : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem edge_circle_product {W : CompactCarrier.{u}} (P : EdgeBundle W)
    (C : P.EdgeBaseComponent) (g : Circle → P.Base)
    (hg : IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ g) (hgC : range g = C.1) :
    ∃ T : ClosedCell 2 × Circle → W.Carrier,
      ContMDiff ((𝓡∂ 2).prod (𝓡 1)) W.model ∞ T ∧
      (∀ p, Bijective (mfderiv ((𝓡∂ 2).prod (𝓡 1)) W.model T p)) ∧
      Injective T ∧ range T = P.wholeComponent C ∧
      (∀ w z, ∃ hx : T (w, z) ∈ P.source, P.proj ⟨T (w, z), hx⟩ = g z) ∧
      (∀ z, range (fun w => T (w, z)) = P.disk (g z)) ∧
      (∀ z, (fun w => T (w, z)) '' diskRim = P.rim (g z)) := by
  classical
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have : ConnectedSpace (EdgeBundle.TotalC hg) := EdgeBundle.connectedSpace_totalC hg
  let oM : ManifoldOrientation (𝓡∂ 3) (EdgeBundle.TotalC hg) 3 :=
    DifferentialGeometry.Topology.Manifold.manifoldOrientationPullback (𝓡∂ 3) W.model
      finrank_euclideanSpace_fin (Subtype.val : EdgeBundle.TotalC hg → W.Carrier)
      P.contMDiff_total_val P.mfderiv_total_val_bijective W.orientation
  obtain ⟨φ₁, hφ₁e, hφ₁r⟩ := P.fibre_disk (g 1)
  obtain ⟨T, hT⟩ := edge_circle_product_kernel oM
    (Subtype.val : EdgeBundle.TotalC hg → W.Carrier) P.contMDiff_total_val
    (EdgeBundle.totalProj hg) (EdgeBundle.contMDiff_totalProj hg)
    (EdgeBundle.surjective_mfderiv_totalProj hg)
    (fun x hx => EdgeBundle.exists_boundaryCurve hg x hx)
    (EdgeBundle.liftDisk hg hφ₁r)
    (EdgeBundle.contMDiff_liftDisk hg hφ₁r hφ₁e.contMDiff) hφ₁e
    (EdgeBundle.range_liftDisk hg hφ₁r)
  refine ⟨fun q => (T q).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.contMDiff_total_val.comp T.contMDiff
  · intro q
    have hd1 : MDifferentiableAt (𝓡∂ 3) W.model
        (Subtype.val : EdgeBundle.TotalC hg → W.Carrier) (T q) :=
      (P.contMDiff_total_val (T q)).mdifferentiableAt htop
    have hd2 : MDifferentiableAt ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 3) T q :=
      (T.contMDiff q).mdifferentiableAt htop
    change Bijective (mfderiv ((𝓡∂ 2).prod (𝓡 1)) W.model
      ((Subtype.val : EdgeBundle.TotalC hg → W.Carrier) ∘ T) q)
    rw [mfderiv_comp q hd1 hd2, ContinuousLinearMap.coe_comp]
    exact (P.mfderiv_total_val_bijective (T q)).comp (Diffeomorph.isInvertible_mfderiv (x := q) T (by simp)).bijective
  · exact Subtype.val_injective.comp T.injective
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨hov, hle⟩ := EdgeBundle.sublevelFn_le_iff.mp (T q).2
      obtain ⟨hs, hb⟩ := EdgeBundle.mem_overOpen.mp hov
      refine ⟨⟨(T q).1, hs⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [← hgC]
        exact hb
      · exact (P.heightExt_apply ⟨(T q).1, hs⟩).symm.trans_le hle
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hyB : P.proj y ∈ range g := hgC ▸ hy1
      let x' : EdgeBundle.TotalC hg :=
        ⟨y.1, EdgeBundle.sublevelFn_le_iff.mpr
          ⟨EdgeBundle.mem_overOpen.mpr ⟨y.2, hyB⟩,
            (P.heightExt_apply y).trans_le hy2⟩⟩
      obtain ⟨q, hq⟩ := T.surjective x'
      change T q = x' at hq
      exact ⟨q, congrArg Subtype.val hq⟩
  · intro w z
    exact ⟨P.total_mem_source (T (w, z)),
      EdgeBundle.totalProj_eq_iff.mp (hT (w, z))⟩
  · intro z
    obtain ⟨φ, hφe, hφr⟩ := P.fibre_disk (g z)
    have h1 : range (fun w : ClosedCell 2 => (T (w, z)).1) =
        Subtype.val '' range (fun w : ClosedCell 2 => T (w, z)) := by
      rw [← range_comp]
      rfl
    rw [h1, range_slice_edge_circle_product T hT z, ← EdgeBundle.range_liftDisk hg hφr,
      ← range_comp]
    exact hφr
  · intro z
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hb : (𝓡∂ 3).IsBoundaryPoint (T (w, z)) :=
        (isBoundaryPoint_edge_circle_product T z).mpr hw
      have hh := (P.total_isBoundaryPoint_iff.mp hb)
      refine ⟨⟨(T (w, z)).1, P.total_mem_source (T (w, z))⟩, ⟨?_, ?_⟩, rfl⟩
      · exact EdgeBundle.totalProj_eq_iff.mp (hT (w, z))
      · exact (P.heightExt_apply ⟨(T (w, z)).1, P.total_mem_source (T (w, z))⟩).symm.trans
          hh
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hyB : P.proj y ∈ range g := ⟨z, hy1.symm⟩
      let x' : EdgeBundle.TotalC hg :=
        ⟨y.1, EdgeBundle.sublevelFn_le_iff.mpr
          ⟨EdgeBundle.mem_overOpen.mpr ⟨y.2, hyB⟩,
            (P.heightExt_apply y).trans_le hy2.le⟩⟩
      obtain ⟨q, hq⟩ := T.surjective x'
      change T q = x' at hq
      have hpq : q.2 = z := by
        rw [← hT q, hq]
        exact EdgeBundle.totalProj_eq_iff.mpr hy1
      have hqz : q = (q.1, z) := Prod.ext rfl hpq
      refine ⟨q.1, ?_, ?_⟩
      · rw [← isBoundaryPoint_edge_circle_product (x := q.1) T z, ← hqz, hq]
        exact P.total_isBoundaryPoint_iff.mpr
          ((P.heightExt_apply y).trans hy2)
      · rw [hqz] at hq
        exact congrArg Subtype.val hq

def EdgeComponentModels.ofCircleProducts {W : CompactCarrier.{u}} (P : EdgeBundle W)
    (intervalCount circleCount : ℕ)
    (componentEquiv : (Fin intervalCount ⊕ Fin circleCount) ≃ P.EdgeBaseComponent)
    (intervalBase : Fin intervalCount → Icc (0 : ℝ) 1 → P.Base)
    (intervalBase_embedding : ∀ i, IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (intervalBase i))
    (intervalBase_range : ∀ i, range (intervalBase i) = (componentEquiv (.inl i)).1)
    (circleBase : Fin circleCount → Circle → P.Base)
    (circleBase_embedding : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (circleBase j))
    (circleBase_range : ∀ j, range (circleBase j) = (componentEquiv (.inr j)).1)
    (endpointEquiv : (Fin intervalCount × Bool) ≃ P.EdgeEnd)
    (endpointEquiv_apply : ∀ i b, (endpointEquiv (i, b)).1 = intervalBase i (iccEnd b))
    (intervalTriv : Fin intervalCount → EdgeHandle W)
    (intervalTriv_range : ∀ i,
      range (intervalTriv i).map = P.wholeComponent (componentEquiv (.inl i)))
    (intervalTriv_proj : ∀ i w t, ∃ hx : (intervalTriv i).map (w, t) ∈ P.source,
      P.proj ⟨(intervalTriv i).map (w, t), hx⟩ = intervalBase i t)
    (intervalTriv_disk : ∀ i t,
      range (fun w => (intervalTriv i).map (w, t)) = P.disk (intervalBase i t))
    (intervalTriv_rim : ∀ i t,
      (fun w => (intervalTriv i).map (w, t)) '' diskRim = P.rim (intervalBase i t)) :
    EdgeComponentModels P where
  intervalCount := intervalCount
  circleCount := circleCount
  componentEquiv := componentEquiv
  intervalBase := intervalBase
  intervalBase_embedding := intervalBase_embedding
  intervalBase_range := intervalBase_range
  circleBase := circleBase
  circleBase_embedding := circleBase_embedding
  circleBase_range := circleBase_range
  endpointEquiv := endpointEquiv
  endpointEquiv_apply := endpointEquiv_apply
  intervalTriv := intervalTriv
  intervalTriv_range := intervalTriv_range
  intervalTriv_proj := intervalTriv_proj
  intervalTriv_disk := intervalTriv_disk
  intervalTriv_rim := intervalTriv_rim
  circleTriv j := Classical.choose (edge_circle_product P (componentEquiv (.inr j))
    (circleBase j) (circleBase_embedding j) (circleBase_range j))
  circleTriv_smooth j := (Classical.choose_spec (edge_circle_product P
    (componentEquiv (.inr j)) (circleBase j) (circleBase_embedding j) (circleBase_range j))).1
  circleTriv_mfderiv j := (Classical.choose_spec (edge_circle_product P
    (componentEquiv (.inr j)) (circleBase j) (circleBase_embedding j) (circleBase_range j))).2.1
  circleTriv_injective j := (Classical.choose_spec (edge_circle_product P
    (componentEquiv (.inr j)) (circleBase j) (circleBase_embedding j) (circleBase_range j))).2.2.1
  circleTriv_range j := (Classical.choose_spec (edge_circle_product P
    (componentEquiv (.inr j)) (circleBase j) (circleBase_embedding j)
    (circleBase_range j))).2.2.2.1
  circleTriv_proj j := (Classical.choose_spec (edge_circle_product P
    (componentEquiv (.inr j)) (circleBase j) (circleBase_embedding j)
    (circleBase_range j))).2.2.2.2.1
  circleTriv_disk j := (Classical.choose_spec (edge_circle_product P
    (componentEquiv (.inr j)) (circleBase j) (circleBase_embedding j)
    (circleBase_range j))).2.2.2.2.2.1
  circleTriv_rim j := (Classical.choose_spec (edge_circle_product P
    (componentEquiv (.inr j)) (circleBase j) (circleBase_embedding j)
    (circleBase_range j))).2.2.2.2.2.2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

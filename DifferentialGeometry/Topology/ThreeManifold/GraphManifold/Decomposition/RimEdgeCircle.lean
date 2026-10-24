import DifferentialGeometry.Topology.Manifold.BoundaryTangentFlow.CircleRotation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Edges
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Adapters

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Manifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskChartsEC_GRND : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothEC_GRND : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

local instance unitDiscSetCompact : CompactSpace unitDiscSet :=
  isCompact_iff_compactSpace.mp isCompact_unitDiscSet

local instance unitDiscSecondCountable : SecondCountableTopology UnitDisc.{u} :=
  Homeomorph.ulift.isEmbedding.secondCountableTopology

local instance solidProdCharts :
    ChartedSpace (ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 1)))
      (UnitDisc.{u} × Circle) :=
  prodChartedSpace (EuclideanHalfSpace 2) UnitDisc (EuclideanSpace ℝ (Fin 1)) Circle

local instance solidProdCharts11 :
    ChartedSpace (ModelProd (EuclideanHalfSpace (1 + 1)) (EuclideanSpace ℝ (Fin 1)))
      (UnitDisc.{u} × Circle) :=
  solidProdCharts

local instance solidProdSmooth :
    IsManifold ((𝓡∂ 2).prod (𝓡 1)) ∞ (UnitDisc.{u} × Circle) :=
  IsManifold.prod UnitDisc Circle

local instance solidProdSmooth11 :
    IsManifold ((𝓡∂ (1 + 1)).prod (𝓡 1)) ∞ (UnitDisc.{u} × Circle) :=
  solidProdSmooth

local instance solidHalfCharts : ChartedSpace (EuclideanHalfSpace 3) (UnitDisc.{u} × Circle) :=
  euclideanHalfSpaceProdLeftChartedSpace 1 1 (UnitDisc.{u} × Circle)

local instance solidHalfSmooth : IsManifold (𝓡∂ 3) ∞ (UnitDisc.{u} × Circle) :=
  euclideanHalfSpaceProdLeft_isManifold 1 1 (UnitDisc.{u} × Circle)

def solidModelChange :
    (UnitDisc.{u} × Circle) ≃ₘ⟮𝓡∂ 3, (𝓡∂ 2).prod (𝓡 1)⟯ (UnitDisc.{u} × Circle) :=
  (diffeomorphTransHomeomorph ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 3)
    (euclideanHalfSpaceProdLeftHomeomorph 1 1) (euclideanHalfSpaceProdLeftCoordinates 1 1)
    (euclideanHalfSpaceProdLeftHomeomorph_model 1 1) ∞).symm

def solidChart :
    (UnitDisc.{u} × Circle) ≃ₘ⟮𝓡∂ 3, (𝓡∂ 2).prod (𝓡 1)⟯ (ClosedCell 2 × Circle) :=
  solidModelChange.trans (unitDiscClosedCell.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞))

theorem solidChart_apply (q : UnitDisc.{u} × Circle) :
    solidChart q = (unitDiscClosedCell q.1, q.2) :=
  rfl

theorem solidChart_mfderiv_bijective (q : UnitDisc.{u} × Circle) :
    Bijective (mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod (𝓡 1)) solidChart q) := by
  obtain ⟨e, he⟩ := solidChart.isInvertible_mfderiv (x := q) (by simp)
  rw [← he, ContinuousLinearEquiv.coe_coe]
  exact e.bijective

theorem solidTorusChart_isBoundaryPoint_iff {q : UnitDisc.{u} × Circle} :
    (𝓡∂ 3).IsBoundaryPoint q ↔ (solidChart q).1 ∈ diskRim := by
  rw [(solidChart.isLocalDiffeomorph q).isBoundaryPoint_iff (by simp)]
  change ((𝓡∂ 2).prod (𝓡 1)).IsBoundaryPoint (solidChart q) ↔
    (𝓡∂ 2).IsBoundaryPoint (solidChart q).1
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  change solidChart q ∉ ((𝓡∂ 2).prod (𝓡 1)).interior _ ↔
    (solidChart q).1 ∉ (𝓡∂ 2).interior _
  have hc : (𝓡 1).interior Circle = univ := ModelWithCorners.interior_eq_univ
  rw [ModelWithCorners.interior_prod, mem_prod, hc]
  simp only [mem_univ, and_true]

def solidProj (q : UnitDisc.{u} × Circle) : Circle :=
  (solidChart q).2

theorem solidProj_smooth : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ solidProj.{u} :=
  contMDiff_snd.comp solidChart.contMDiff

theorem solidProj_submersion (q : UnitDisc.{u} × Circle) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1) solidProj q) := by
  have h := solidChart_mfderiv_bijective q
  change Surjective (mfderiv (𝓡∂ 3) (𝓡 1) (Prod.snd ∘ solidChart) q)
  rw [mfderiv_comp q mdifferentiableAt_snd (solidChart.mdifferentiable (by simp) q),
    mfderiv_snd]
  change Surjective (fun v => (mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod (𝓡 1)) solidChart q v).2)
  intro v
  obtain ⟨w, hw⟩ := h.surjective (0, v)
  exact ⟨w, congrArg Prod.snd hw⟩

def solidRotation (q : UnitDisc.{u} × Circle) (t : ℝ) : UnitDisc.{u} × Circle :=
  solidChart.symm ((solidChart q).1, Circle.exp t * (solidChart q).2)

theorem solidRotation_smooth (q : UnitDisc.{u} × Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (solidRotation q) :=
  solidChart.symm.contMDiff.comp
    (contMDiff_const.prodMk (contMDiff_circleExp.mul contMDiff_const))

theorem solidRotation_zero (q : UnitDisc.{u} × Circle) : solidRotation q 0 = q := by
  simpa only [solidRotation, Circle.exp_zero, one_mul, Prod.mk.eta] using
    solidChart.symm_apply_apply q

theorem solidChart_solidRotation (q : UnitDisc.{u} × Circle) (t : ℝ) :
    solidChart (solidRotation q t) =
      ((solidChart q).1, Circle.exp t * (solidChart q).2) :=
  solidChart.apply_symm_apply _

theorem solidRotation_boundary (q : UnitDisc.{u} × Circle) (hq : (𝓡∂ 3).IsBoundaryPoint q)
    (t : ℝ) : (𝓡∂ 3).IsBoundaryPoint (solidRotation q t) := by
  rw [solidTorusChart_isBoundaryPoint_iff] at hq ⊢
  rw [solidChart_solidRotation]
  exact hq

theorem solidRotation_derivative (q : UnitDisc.{u} × Circle) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (solidProj ∘ solidRotation q) 0 ≠ 0 := by
  have heq : solidProj ∘ solidRotation q =
      fun t : ℝ => Circle.exp t * (solidChart q).2 := by
    funext t
    exact congrArg Prod.snd (solidChart_solidRotation q t)
  rw [heq]
  intro hzero
  have h := DifferentialGeometry.Manifold.BoundaryTangentFlow.mfderiv_coe_rotation
    (solidChart q).2
  simp only [hzero, zero_apply] at h
  have hz := (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (solidChart q).2).map_zero
  exact (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _)) (h.symm.trans hz)

def solidFibre (x : ClosedCell 2) : UnitDisc.{u} × Circle :=
  solidChart.symm (x, 1)

theorem solidFibre_embedding :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ solidFibre.{u} := by
  have hf : IsSmoothEmbedding (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) ∞
      (fun x : ClosedCell 2 => (x, (1 : Circle))) :=
    isSmoothEmbedding_prodMk_const (I := 𝓡∂ 2) (1 : Circle)
  have hg : IsSmoothEmbedding (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) ∞
      ((unitDiscClosedCell.{u}.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).symm ∘
        fun x : ClosedCell 2 => (x, (1 : Circle))) :=
    hf.diffeomorph_comp _
  exact isSmoothEmbedding_chartedSpaceTransHomeomorph_target ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 3)
    (euclideanHalfSpaceProdLeftHomeomorph 1 1) (euclideanHalfSpaceProdLeftCoordinates 1 1)
    (euclideanHalfSpaceProdLeftHomeomorph_model 1 1) (𝓡∂ 2) hg

theorem solidFibre_range :
    range solidFibre.{u} = solidProj ⁻¹' {1} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    change (solidChart (solidChart.symm (x, 1))).2 = 1
    rw [solidChart.{u}.apply_symm_apply]
  · intro hq
    change (solidChart q).2 = 1 at hq
    refine ⟨(solidChart q).1, ?_⟩
    change solidChart.symm ((solidChart q).1, 1) = q
    rw [← hq, Prod.mk.eta]
    exact solidChart.symm_apply_apply q

variable {W : CompactCarrier.{u}}

def EdgeComponentModels.edgeCirclePiece_of_circleTriv {P : EdgeBundle W}
    (M : EdgeComponentModels P) (j : Fin M.circleCount) : EdgeCirclePiece W where
  piece :=
    { Piece := UnitDisc.{u} × Circle
      map := M.circleTriv j ∘ solidChart
      smooth := (M.circleTriv_smooth j).comp solidChart.contMDiff
      mfderiv_bijective := fun q => by
        rw [mfderiv_comp q ((M.circleTriv_smooth j).mdifferentiableAt (by simp))
          (solidChart.mdifferentiable (by simp) q), ContinuousLinearMap.coe_comp]
        exact (M.circleTriv_mfderiv j (solidChart q)).comp
          (solidChart_mfderiv_bijective q)
      injective := (M.circleTriv_injective j).comp solidChart.injective }
  proj := solidProj
  proj_smooth := solidProj_smooth
  proj_submersion := solidProj_submersion
  boundary_submersion q hq := ⟨solidRotation q, solidRotation_smooth q,
    solidRotation_zero q, solidRotation_boundary q hq, solidRotation_derivative q⟩
  fibre := solidFibre
  fibre_embedding := solidFibre_embedding
  fibre_range := solidFibre_range
  interior := by
    rintro _ ⟨q, rfl⟩
    exact P.source_interior (M.circleTriv_proj j (solidChart q).1 (solidChart q).2).1

theorem EdgeComponentModels.edgeCirclePiece_map {P : EdgeBundle W}
    (M : EdgeComponentModels P) (j : Fin M.circleCount) (q : UnitDisc.{u} × Circle) :
    (M.edgeCirclePiece_of_circleTriv j).piece.map q = M.circleTriv j (solidChart q) :=
  rfl

theorem EdgeComponentModels.edgeCirclePiece_whole {P : EdgeBundle W}
    (M : EdgeComponentModels P) (j : Fin M.circleCount) :
    range (M.edgeCirclePiece_of_circleTriv j).piece.map =
      P.wholeComponent (M.componentEquiv (.inr j)) := by
  rw [← M.circleTriv_range j]
  exact solidChart.surjective.range_comp (M.circleTriv j)

theorem EdgeComponentModels.edgeCirclePiece_proj {P : EdgeBundle W}
    (M : EdgeComponentModels P) (j : Fin M.circleCount)
    (q : (M.edgeCirclePiece_of_circleTriv j).piece.Piece) :
    ∃ hx : (M.edgeCirclePiece_of_circleTriv j).piece.map q ∈ P.source,
      P.proj ⟨(M.edgeCirclePiece_of_circleTriv j).piece.map q, hx⟩ =
        M.circleBase j ((M.edgeCirclePiece_of_circleTriv j).proj q) :=
  M.circleTriv_proj j (solidChart q).1 (solidChart q).2

theorem EdgeComponentModels.edgeCirclePiece_disk {P : EdgeBundle W}
    (M : EdgeComponentModels P) (j : Fin M.circleCount) (z : Circle) :
    (M.edgeCirclePiece_of_circleTriv j).piece.map ''
        {q | (M.edgeCirclePiece_of_circleTriv j).proj q = z} =
      P.disk (M.circleBase j z) := by
  rw [← M.circleTriv_disk j z]
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(solidChart q).1, ?_⟩
    change M.circleTriv j ((solidChart q).1, z) = M.circleTriv j (solidChart q)
    rw [← show (solidChart q).2 = z from hq]
  · rintro ⟨w, rfl⟩
    refine ⟨solidChart.{u}.symm (w, z), ?_, ?_⟩
    · change (solidChart.{u} (solidChart.{u}.symm (w, z))).2 = z
      rw [solidChart.{u}.apply_symm_apply]
    · change M.circleTriv j (solidChart.{u} (solidChart.{u}.symm (w, z))) = _
      rw [solidChart.{u}.apply_symm_apply]

theorem EdgeComponentModels.edgeCirclePiece_rim {P : EdgeBundle W}
    (M : EdgeComponentModels P) (j : Fin M.circleCount) (z : Circle) :
    (M.edgeCirclePiece_of_circleTriv j).piece.map ''
        {q | (M.edgeCirclePiece_of_circleTriv j).proj q = z ∧ (𝓡∂ 3).IsBoundaryPoint q} =
      P.rim (M.circleBase j z) := by
  rw [← M.circleTriv_rim j z]
  ext y
  constructor
  · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
    refine ⟨(solidChart q).1, solidTorusChart_isBoundaryPoint_iff.1 hb, ?_⟩
    change M.circleTriv j ((solidChart q).1, z) = M.circleTriv j (solidChart q)
    rw [← show (solidChart q).2 = z from hq]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨solidChart.{u}.symm (w, z), ⟨?_, ?_⟩, ?_⟩
    · change (solidChart.{u} (solidChart.{u}.symm (w, z))).2 = z
      rw [solidChart.{u}.apply_symm_apply]
    · refine (solidTorusChart_isBoundaryPoint_iff (q := solidChart.{u}.symm (w, z))).2 ?_
      rw [solidChart.{u}.apply_symm_apply]
      exact hw
    · change M.circleTriv j (solidChart.{u} (solidChart.{u}.symm (w, z))) = _
      rw [solidChart.{u}.apply_symm_apply]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

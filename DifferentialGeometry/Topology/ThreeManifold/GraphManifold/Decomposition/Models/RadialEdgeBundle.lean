module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialFibreTarget
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle
local instance radialDiscCircleCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance carrierSmooth : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance
local instance carrierCompact : CompactSpace carrier.Carrier := carrier.compact
local instance cellCharts : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  Handle.closedCellChartedSpaceSucc 1
local instance cellSmooth : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  Handle.closedCellIsManifold 1

def carrierDiscCircle : carrier.Carrier ≃ₘ⟮𝓡∂ 3, (𝓡∂ 2).prod (𝓡 1)⟯
    UnitDisc.{0} × Circle := solidTorusDiscCircle

def edgeLongitude (p : carrier.Carrier) : Circle := (carrierDiscCircle p).2

theorem edgeLongitude_smooth : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ edgeLongitude :=
  carrierDiscCircle.contMDiff.snd

theorem edgeLongitude_onto (p : carrier.Carrier) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1) edgeLongitude p) := by
  have hd := (carrierDiscCircle.mfderivToContinuousLinearEquiv (by simp) p).surjective
  have hc := mfderiv_comp (g := fun q : UnitDisc.{0} × Circle => q.2)
    (f := carrierDiscCircle) p mdifferentiableAt_snd
    (carrierDiscCircle.contMDiff.mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 3) (𝓡 1) edgeLongitude p = _ at hc
  rw [mfderiv_snd] at hc
  intro v
  obtain ⟨w, hw⟩ := hd ((0 : TangentSpace (𝓡∂ 2) (carrierDiscCircle p).1), v)
  refine ⟨w, ?_⟩
  rw [hc]
  exact congrArg Prod.snd hw

def edgeBundleProjection : C(radialCarrierInterior, Circle) :=
  ⟨fun p => edgeLongitude p.val, edgeLongitude_smooth.continuous.comp continuous_subtype_val⟩

theorem edgeBundleProjection_smooth :
    ContMDiff (𝓡∂ 3) (𝓡 1) ∞ edgeBundleProjection :=
  edgeLongitude_smooth.comp contMDiff_subtype_val

def edgeBundleHeight (p : radialCarrierInterior) : ℝ := height p.val

theorem edgeBundleHeight_smooth :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ edgeBundleHeight :=
  RadialTorusCores.height_smooth.comp contMDiff_subtype_val

theorem edgeLongitude_core (p : radialEdgeSet) :
    edgeLongitude (edgeToCarrier p) = radialEdgeProjection p := rfl

theorem edgeLongitude_fibre (c : Circle) (x : ClosedCell 2) :
    edgeLongitude (edgeFibreAt c x) = c := by
  change (solidTorusDiscCircle (edgeAsSolidTorus (edgeCoreFibreAt c x))).2 = c
  rw [edgeCoreFibreAt_product]
  have hh := congrArg Prod.snd (edgeProduct.left_inv
    (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.unitDiscClosedCell.{0}.symm x, c))
  exact hh

theorem edgeFibreAt_range (c : Circle) :
    range (edgeFibreAt c) =
      {p : carrier.Carrier | edgeLongitude p = c ∧ height p ≤ -(3 / 4 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨edgeLongitude_fibre c x, edgeCoreFibreAt_height c x⟩
  · rintro ⟨hphase, hh⟩
    have hpr : p ∈ range edgeToCarrier := by
      rw [edgeToCarrier_range]
      exact hh
    obtain ⟨q, hq⟩ := hpr
    let x := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.unitDiscClosedCell.{0} (edgeProductInverse q).1
    refine ⟨x, ?_⟩
    have hc : (edgeProductInverse q).2 = c := by
      rw [← hphase, ← hq]
      rfl
    have he : edgeCoreFibreAt c x = q := by
      rw [edgeCoreFibreAt_product]
      change edgeProductMap
        (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.unitDiscClosedCell.{0}.symm
          (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.unitDiscClosedCell.{0} (edgeProductInverse q).1), c) = q
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.unitDiscClosedCell.symm_apply_apply, ← hc]
      exact edgeProduct.right_inv q
    change edgeToCarrier (edgeCoreFibreAt c x) = p
    rw [he, hq]

theorem edgeBundle_proper (K : Set Circle) (hK : IsCompact K) :
    IsCompact (Subtype.val '' {p : radialCarrierInterior |
      edgeBundleProjection p ∈ K ∧ edgeBundleHeight p ≤ -(3 / 4 : ℝ)}) := by
  have he : Subtype.val '' {p : radialCarrierInterior |
      edgeBundleProjection p ∈ K ∧ edgeBundleHeight p ≤ -(3 / 4 : ℝ)} =
      edgeLongitude ⁻¹' K ∩ {p | height p ≤ -(3 / 4 : ℝ)} := by
    ext p
    constructor
    · rintro ⟨q, ⟨hk, hh⟩, rfl⟩
      exact ⟨hk, hh⟩
    · rintro ⟨hk, hh⟩
      have hi : height p < 0 := hh.trans_lt (by norm_num : -(3 / 4 : ℝ) < 0)
      exact ⟨⟨p, hi⟩, ⟨hk, hh⟩, rfl⟩
  rw [he]
  exact ((hK.isClosed.preimage edgeLongitude_smooth.continuous).inter
    (isClosed_le height_continuous continuous_const)).isCompact

theorem edgeBundleProjection_onto (p : radialCarrierInterior) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1) edgeBundleProjection p) := by
  change Surjective (mfderiv (𝓡∂ 3) (𝓡 1)
    (fun q : radialCarrierInterior => edgeLongitude q.val) p)
  rw [DifferentialGeometry.mfderiv_restrict_open]
  exact edgeLongitude_onto p.val

theorem edgeBundle_fibre_disk (c : Circle) :
    ∃ φ : ClosedCell 2 → carrier.Carrier, IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ φ ∧
      range φ = Subtype.val '' {p : radialCarrierInterior |
        edgeBundleProjection p = c ∧ edgeBundleHeight p ≤ -(3 / 4 : ℝ)} := by
  refine ⟨edgeFibreAt c, edgeFibreAt_embedding c, ?_⟩
  rw [edgeFibreAt_range]
  ext p
  constructor
  · rintro ⟨hc, hh⟩
    have hi : height p < 0 := hh.trans_lt (by norm_num : -(3 / 4 : ℝ) < 0)
    exact ⟨⟨p, hi⟩, ⟨hc, hh⟩, rfl⟩
  · rintro ⟨q, ⟨hc, hh⟩, rfl⟩
    exact ⟨hc, hh⟩

local instance radialEdgeBundleCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialEdgeBundle_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialNegativeSeam : TopologicalSpace.Opens (Torus × ℝ) :=
  ⟨{q | -1 < q.2 ∧ q.2 < 0},
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)⟩

def negativeSeamToSphere (q : radialNegativeSeam) : radialSphereInterior :=
  ⟨cliffordSeamMap q.val, by
    change cliffordHeight (cliffordSeamMap q.val) < 0
    rw [cliffordHeight_cliffordSeamMap,
      seamClamp_of_mem q.property.1.le (q.property.2.trans_le zero_le_one).le]
    exact q.property.2⟩

theorem negativeSeamToSphere_smooth :
    ContMDiff signedCollarModel (𝓡 3) ∞ negativeSeamToSphere := by
  apply (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialSphereInterior negativeSeamToSphere).mp
  intro q
  have hq : q.val ∈ cliffordSeam.{0}.source :=
    ⟨q.property.1, q.property.2.trans zero_lt_one⟩
  exact (cliffordSeam.{0}.contMDiffOn_toFun.contMDiffAt
    (cliffordSeam.{0}.open_source.mem_nhds hq)).comp q contMDiff_subtype_val.contMDiffAt

def negativeSeamToCarrier (q : radialNegativeSeam) : carrier.Carrier :=
  sphereInteriorToCarrier (negativeSeamToSphere q)

theorem negativeSeamToCarrier_smooth :
    ContMDiff signedCollarModel (𝓡∂ 3) ∞ negativeSeamToCarrier :=
  sphereInteriorToCarrier_smooth.comp negativeSeamToSphere_smooth

theorem height_negativeSeam (q : radialNegativeSeam) :
    height (negativeSeamToCarrier q) = q.val.2 := by
  change cliffordHeight (cliffordSeamMap q.val) = q.val.2
  rw [cliffordHeight_cliffordSeamMap,
    seamClamp_of_mem q.property.1.le (q.property.2.trans_le zero_le_one).le]

theorem edgeLongitude_negativeSeam (q : radialNegativeSeam) :
    edgeLongitude (negativeSeamToCarrier q) = q.val.1.2 := by
  change unitOf (sphereSecond (cliffordSeamMap q.val)) = q.val.1.2
  rw [sphereSecond_cliffordSeamMap]
  exact unitOf_smul (seamSecond_pos (q.property.2.trans zero_lt_one)) _

def edgeCircleHeight (p : carrier.Carrier) : Circle × ℝ := (edgeLongitude p, height p)

theorem edgeCircleHeight_smooth :
    ContMDiff (𝓡∂ 3) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ edgeCircleHeight :=
  edgeLongitude_smooth.prodMk RadialTorusCores.height_smooth

def negativeSeamPair (q : radialNegativeSeam) : Circle × ℝ := (q.val.1.2, q.val.2)

theorem negativeSeamPair_onto (q : radialNegativeSeam) :
    Surjective (mfderiv signedCollarModel ((𝓡 1).prod 𝓘(ℝ, ℝ)) negativeSeamPair q) := by
  change Surjective (mfderiv signedCollarModel ((𝓡 1).prod 𝓘(ℝ, ℝ))
    (fun y : radialNegativeSeam => (y.val.1.2, y.val.2)) q)
  rw [DifferentialGeometry.mfderiv_restrict_open
    (fun y : Torus × ℝ => (y.1.2, y.2)) radialNegativeSeam q]
  have h₁ : MDifferentiableAt signedCollarModel (𝓡 1)
      (fun y : Torus × ℝ => y.1.2) q.val :=
    mdifferentiableAt_snd.comp q.val mdifferentiableAt_fst
  have hc : mfderiv signedCollarModel (𝓡 1) (fun y : Torus × ℝ => y.1.2) q.val =
      (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) Prod.snd q.val.1).comp
        (mfderiv signedCollarModel ((𝓡 1).prod (𝓡 1)) Prod.fst q.val) :=
    mfderiv_comp (x := q.val) (f := Prod.fst) (g := Prod.snd)
      (hf := mdifferentiableAt_fst) (hg := mdifferentiableAt_snd)
  have hd := mfderiv_prodMk h₁ (mdifferentiableAt_snd
    (I := ((𝓡 1).prod (𝓡 1))) (I' := 𝓘(ℝ, ℝ)) (x := q.val))
  intro v
  refine ⟨((0, v.1), v.2), ?_⟩
  rw [hd]
  apply Prod.ext
  · change mfderiv signedCollarModel (𝓡 1)
      (fun y : Torus × ℝ => y.1.2) q.val ((0, v.1), v.2) = v.1
    rw [hc, mfderiv_snd, mfderiv_fst]
    rfl
  · change mfderiv signedCollarModel 𝓘(ℝ, ℝ) Prod.snd q.val ((0, v.1), v.2) = v.2
    rw [mfderiv_snd]
    rfl

theorem edgeCircleHeight_negativeSeam_onto (q : radialNegativeSeam) :
    Surjective (mfderiv (𝓡∂ 3) ((𝓡 1).prod 𝓘(ℝ, ℝ)) edgeCircleHeight
      (negativeSeamToCarrier q)) := by
  have heq : edgeCircleHeight ∘ negativeSeamToCarrier = negativeSeamPair := by
    funext y
    exact Prod.ext (edgeLongitude_negativeSeam y) (height_negativeSeam y)
  have hc := mfderiv_comp q (edgeCircleHeight_smooth.mdifferentiableAt (by simp))
    (negativeSeamToCarrier_smooth.mdifferentiableAt (by simp))
  rw [heq] at hc
  intro v
  obtain ⟨w, hw⟩ := negativeSeamPair_onto q v
  refine ⟨mfderiv signedCollarModel (𝓡∂ 3) negativeSeamToCarrier q w, ?_⟩
  exact (congrArg (fun A => A w) hc).symm.trans hw

theorem exists_negativeSeam_at (p : carrier.Carrier)
    (hp : -1 < height p) (hn : height p < 0) :
    ∃ q : radialNegativeSeam, negativeSeamToCarrier q = p := by
  have ht : p.val ∈ cliffordSeam.{0}.target := by
    constructor
    · intro hz
      have hh := norm_sphereFirst_sq_eq p.val
      rw [hz, norm_zero, zero_pow (by decide)] at hh
      change -1 < cliffordHeight p.val at hp
      linarith
    · intro hz
      have hh := norm_sphereSecond_sq_eq p.val
      rw [hz, norm_zero, zero_pow (by decide)] at hh
      change cliffordHeight p.val < 0 at hn
      linarith
  let q : radialNegativeSeam := ⟨cliffordSeamInv p.val, ⟨hp, hn⟩⟩
  refine ⟨q, ?_⟩
  apply Subtype.ext
  exact cliffordSeam.{0}.right_inv ht

theorem edgeCircleHeight_onto (p : carrier.Carrier)
    (hp : -1 < height p) (hn : height p < 0) :
    Surjective (mfderiv (𝓡∂ 3) ((𝓡 1).prod 𝓘(ℝ, ℝ)) edgeCircleHeight p) := by
  obtain ⟨q, rfl⟩ := exists_negativeSeam_at p hp hn
  exact edgeCircleHeight_negativeSeam_onto q

theorem edgeBundle_rank_two (p : radialCarrierInterior)
    (hp : edgeBundleHeight p = -(3 / 4 : ℝ)) :
    Surjective fun v : TangentSpace (𝓡∂ 3) p.val =>
      (mfderiv (𝓡∂ 3) (𝓡 1) edgeBundleProjection p v,
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) edgeBundleHeight p v) := by
  have hlo : -1 < height p.val := by
    change height p.val = -(3 / 4 : ℝ) at hp
    rw [hp]
    norm_num
  have ho := edgeCircleHeight_onto p.val hlo p.property
  have hc := mfderiv_prodMk (edgeLongitude_smooth.mdifferentiableAt (by simp)
    (x := p.val)) (RadialTorusCores.height_smooth.mdifferentiableAt (by simp) (x := p.val))
  intro v
  obtain ⟨w, hw⟩ := ho v
  have he : mfderiv (𝓡∂ 3) (𝓡 1) edgeBundleProjection p =
      mfderiv (𝓡∂ 3) (𝓡 1) edgeLongitude p.val :=
    DifferentialGeometry.mfderiv_restrict_open edgeLongitude radialCarrierInterior p
  have hh : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) edgeBundleHeight p =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p.val :=
    DifferentialGeometry.mfderiv_restrict_open height radialCarrierInterior p
  refine ⟨w, ?_⟩
  rw [he, hh]
  exact (congrArg (fun A => A w) hc).symm.trans hw

def radialEdgeBundle : EdgeBundle carrier where
  Base := Circle
  source := radialCarrierInterior
  source_interior := fun p hp => sphereInteriorToCarrier_interior
    (openCarrierToSphere ⟨p, hp⟩)
  proj := edgeBundleProjection
  proj_smooth := edgeBundleProjection_smooth
  proj_submersion := edgeBundleProjection_onto
  height := edgeBundleHeight
  height_smooth := edgeBundleHeight_smooth
  level := -(3 / 4 : ℝ)
  rank_two := edgeBundle_rank_two
  proper := edgeBundle_proper
  fibre_disk := edgeBundle_fibre_disk
  cbase := univ
  cbase_compact := isCompact_univ
  cbase_domain := by
    intro c hc
    simp at hc

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle

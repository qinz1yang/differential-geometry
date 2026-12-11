module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialRimBase
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialSeamCoordinatesCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialSeamCoordinates_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialNegativeForward (q : radialNegativeSeam) : radialCircleDomain :=
  ⟨negativeSeamToCarrier q, by
    change -1 < height (negativeSeamToCarrier q) ∧ height (negativeSeamToCarrier q) < 0
    rw [height_negativeSeam]
    exact q.property⟩

def radialNegativeInverse (p : radialCircleDomain) : radialNegativeSeam :=
  ⟨cliffordSeamInv p.val.val, p.property⟩

theorem radialNegative_sphere_target (p : radialCircleDomain) :
    p.val.val ∈ cliffordSeam.{0}.target :=
  ⟨(radialCircleToLoop p).property, sphereSecond_ne_zero_of_mem p.val.property⟩

theorem radialNegativeForward_smooth :
    ContMDiff signedCollarModel (𝓡∂ 3) ∞ radialNegativeForward := by
  apply (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialCircleDomain radialNegativeForward).mp
  exact negativeSeamToCarrier_smooth

theorem radialNegativeInverse_smooth :
    ContMDiff (𝓡∂ 3) signedCollarModel ∞ radialNegativeInverse := by
  apply (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialNegativeSeam radialNegativeInverse).mp
  change ContMDiff (𝓡∂ 3) signedCollarModel ∞
    (fun p : radialCircleDomain => cliffordSeamInv p.val.val)
  have hs : ContMDiff (𝓡∂ 3) (𝓡 3) ∞
      (fun p : radialCircleDomain => p.val.val) :=
    contMDiff_solidTorus_val.comp contMDiff_subtype_val
  intro p
  have ht : ContMDiffAt (𝓡 3) signedCollarModel ∞ cliffordSeamInv p.val.val :=
    cliffordSeam.{0}.contMDiffOn_invFun.contMDiffAt
      (cliffordSeam.{0}.open_target.mem_nhds (radialNegative_sphere_target p))
  exact ht.comp p hs.contMDiffAt

def radialNegativeCoordinates : radialNegativeSeam
    ≃ₘ⟮signedCollarModel, 𝓡∂ 3⟯ radialCircleDomain where
  toFun := radialNegativeForward
  invFun := radialNegativeInverse
  left_inv q := by
    apply Subtype.ext
    change cliffordSeamInv (cliffordSeamMap q.val) = q.val
    exact cliffordSeam.{0}.left_inv ⟨q.property.1, q.property.2.trans (by norm_num)⟩
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change cliffordSeamMap (cliffordSeamInv p.val.val) = p.val.val
    exact cliffordSeam.{0}.right_inv (radialNegative_sphere_target p)
  contMDiff_toFun := radialNegativeForward_smooth
  contMDiff_invFun := radialNegativeInverse_smooth

def radialNegativePartial : PartialDiffeomorph signedCollarModel (𝓡∂ 3)
    (Torus × ℝ) carrier.Carrier ∞ :=
  ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph signedCollarModel
    radialNegativeSeam ⟨radialRimSeam (1 : Circle)⟩).symm.trans
      radialNegativeCoordinates.toPartialDiffeomorph).trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3)
      radialCircleDomain ⟨radialRimPoint (1 : Circle)⟩)

theorem radialNegativePartial_apply (q : radialNegativeSeam) :
    radialNegativePartial q.val = negativeSeamToCarrier q := by
  change (radialNegativeCoordinates
    ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph signedCollarModel
      radialNegativeSeam ⟨radialRimSeam (1 : Circle)⟩).symm q.val)).val = _
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply
    signedCollarModel radialNegativeSeam _ (x := q.val) q.property]
  rfl

theorem radialNegativePartial_source : radialNegativePartial.source =
    (radialNegativeSeam : Set (Torus × ℝ)) := by
  let A := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph signedCollarModel
    radialNegativeSeam ⟨radialRimSeam (1 : Circle)⟩
  change (A.symm.source ∩ A.symm ⁻¹' (univ : Set radialNegativeSeam)) ∩
    (fun x : Torus × ℝ => radialNegativeCoordinates (A.symm x)) ⁻¹'
      (univ : Set radialCircleDomain) = _
  simp only [preimage_univ, inter_univ]
  change A.target = _
  exact DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target
    signedCollarModel radialNegativeSeam _

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialSharedCollarCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialSharedCollar_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialSeamShift : (Torus × ℝ)
    ≃ₘ⟮signedCollarModel, signedCollarModel⟯ (Torus × ℝ) where
  toFun q := (q.1, -(1 / 4 : ℝ) + q.2 / 16)
  invFun q := (q.1, 16 * (q.2 + (1 / 4 : ℝ)))
  left_inv q := by
    apply Prod.ext
    · rfl
    · change 16 * (-(1 / 4 : ℝ) + q.2 / 16 + (1 / 4 : ℝ)) = q.2
      ring
  right_inv q := by
    apply Prod.ext
    · rfl
    · change -(1 / 4 : ℝ) + (16 * (q.2 + (1 / 4 : ℝ))) / 16 = q.2
      ring
  contMDiff_toFun := contMDiff_fst.prodMk
    (contMDiff_const.add (contMDiff_snd.div_const 16))
  contMDiff_invFun := contMDiff_fst.prodMk
    (contMDiff_const.mul (contMDiff_snd.add contMDiff_const))

def radialSharedCollar : PartialDiffeomorph signedCollarModel (𝓡∂ 3)
    (Torus × ℝ) carrier.Carrier ∞ :=
  DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    (radialSeamShift.toPartialDiffeomorph.trans radialNegativePartial)
    signedCollarSource isOpen_signedCollarSource

theorem radialSharedCollar_source : radialSharedCollar.source = signedCollarSource := by
  change (univ ∩ radialSeamShift ⁻¹' radialNegativePartial.source) ∩ signedCollarSource = _
  rw [radialNegativePartial_source]
  simp only [univ_inter]
  apply inter_eq_right.mpr
  intro q hq
  change -1 < -(1 / 4 : ℝ) + q.2 / 16 ∧ -(1 / 4 : ℝ) + q.2 / 16 < 0
  refine ⟨?_, ?_⟩
  · have h1 : (-1 : ℝ) / 16 < q.2 / 16 := div_lt_div_of_pos_right hq.1 (by norm_num1)
    have h2 : (-1 : ℝ) < -(1 / 4 : ℝ) + (-1 : ℝ) / 16 := by norm_num1
    exact h2.trans (add_lt_add_right h1 (-(1 / 4 : ℝ)))
  · have h1 : q.2 / 16 < (1 : ℝ) / 16 := div_lt_div_of_pos_right hq.2 (by norm_num1)
    exact (add_lt_add_right h1 (-(1 / 4 : ℝ))).trans
      (by norm_num1 : -(1 / 4 : ℝ) + 1 / 16 < 0)

def radialSharedCoordinate (q : Torus × ℝ) (hq : q ∈ signedCollarSource) :
    radialNegativeSeam :=
  ⟨radialSeamShift q, ⟨by
      change -1 < -(1 / 4 : ℝ) + q.2 / 16
      have h1 : (-1 : ℝ) / 16 < q.2 / 16 := div_lt_div_of_pos_right hq.1 (by norm_num1)
      have h2 : (-1 : ℝ) < -(1 / 4 : ℝ) + (-1 : ℝ) / 16 := by norm_num1
      exact h2.trans (add_lt_add_right h1 (-(1 / 4 : ℝ))),
    by
      change -(1 / 4 : ℝ) + q.2 / 16 < 0
      have h1 : q.2 / 16 < (1 : ℝ) / 16 := div_lt_div_of_pos_right hq.2 (by norm_num1)
      exact (add_lt_add_right h1 (-(1 / 4 : ℝ))).trans
        (by norm_num1 : -(1 / 4 : ℝ) + 1 / 16 < 0)⟩⟩

theorem radialSharedCollar_apply (q : Torus × ℝ) (hq : q ∈ signedCollarSource) :
    radialSharedCollar q = negativeSeamToCarrier (radialSharedCoordinate q hq) :=
  radialNegativePartial_apply (radialSharedCoordinate q hq)

theorem radialSharedCollar_height (q : Torus × ℝ) (hq : q ∈ signedCollarSource) :
    height (radialSharedCollar q) = -(1 / 4 : ℝ) + q.2 / 16 := by
  rw [radialSharedCollar_apply q hq]
  exact height_negativeSeam _

theorem radialSharedCollar_target_band : radialSharedCollar.target ⊆
    {p | -(5 / 16 : ℝ) < height p ∧ height p < -(3 / 16 : ℝ)} := by
  intro p hp
  have hs := radialSharedCollar.map_target hp
  rw [radialSharedCollar_source] at hs
  have hh := radialSharedCollar_height (radialSharedCollar.symm p) hs
  have hc : height p = -(1 / 4 : ℝ) + (radialSharedCollar.symm p).2 / 16 :=
    (congrArg height (radialSharedCollar.right_inv hp)).symm.trans hh
  have hlo : -1 < (radialSharedCollar.symm.toPartialEquiv p).2 := hs.1
  have hhi : (radialSharedCollar.symm.toPartialEquiv p).2 < 1 := hs.2
  constructor
  · have h1 : (-1 : ℝ) / 16 < (radialSharedCollar.symm.toPartialEquiv p).2 / 16 :=
      div_lt_div_of_pos_right hlo (by norm_num1)
    calc -(5 / 16 : ℝ) = -(1 / 4 : ℝ) + (-1 : ℝ) / 16 := by norm_num1
      _ < -(1 / 4 : ℝ) + (radialSharedCollar.symm.toPartialEquiv p).2 / 16 :=
          add_lt_add_right h1 (-(1 / 4 : ℝ))
      _ = height p := hc.symm
  · have h1 : (radialSharedCollar.symm.toPartialEquiv p).2 / 16 < (1 : ℝ) / 16 :=
      div_lt_div_of_pos_right hhi (by norm_num1)
    calc height p = -(1 / 4 : ℝ) + (radialSharedCollar.symm p).2 / 16 := hc
      _ < -(1 / 4 : ℝ) + 1 / 16 := add_lt_add_right h1 (-(1 / 4 : ℝ))
      _ = -(3 / 16 : ℝ) := by norm_num1

theorem radialSharedCollar_closure_safe : closure radialSharedCollar.target ⊆
    (RadialTorusCores.cuspNear : Set carrier.Carrier) := by
  have hc : closure radialSharedCollar.target ⊆
      {p : carrier.Carrier | -(5 / 16 : ℝ) ≤ height p ∧ height p ≤ -(3 / 16 : ℝ)} := by
    apply closure_minimal
    · intro p hp
      have hh := radialSharedCollar_target_band hp
      exact ⟨hh.1.le, hh.2.le⟩
    · exact (isClosed_le continuous_const height_continuous).inter
        (isClosed_le height_continuous continuous_const)
  intro p hp
  have hh := hc hp
  change -(3 / 8 : ℝ) < height p ∧ height p < -(1 / 8 : ℝ)
  exact ⟨lt_of_lt_of_le (by norm_num1 : -(3 / 8 : ℝ) < -(5 / 16 : ℝ)) hh.1,
    lt_of_le_of_lt hh.2 (by norm_num1 : -(3 / 16 : ℝ) < -(1 / 8 : ℝ))⟩

theorem radialSharedCollar_interior : radialSharedCollar.target ⊆ carrier.interior := by
  intro p hp
  have hh := radialSharedCollar_target_band hp
  change (𝓡∂ 3).IsInteriorPoint p
  have hn : height p < 0 := lt_trans hh.2 (by norm_num1 : -(3 / 16 : ℝ) < 0)
  exact (solidTorus_isInteriorPoint_iff p).mpr hn

def radialTorusSeam : GraphManifold.TorusSeam carrier where
  collar := radialSharedCollar
  source_eq := radialSharedCollar_source
  target_interior := radialSharedCollar_interior

theorem radialSharedCollar_zero : range (fun t : Torus => radialSharedCollar (t, 0)) =
    {p | height p = -(1 / 4 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have hs : (t, (0 : ℝ)) ∈ signedCollarSource := by constructor <;> norm_num
    change height (radialSharedCollar (t, 0)) = -(1 / 4 : ℝ)
    rw [radialSharedCollar_height _ hs]
    norm_num
  · intro hp
    change height p = -(1 / 4 : ℝ) at hp
    obtain ⟨q, hq⟩ := exists_negativeSeam_at p (by rw [hp]; norm_num1)
      (by rw [hp]; norm_num1)
    have ht : q.val.2 = -(1 / 4 : ℝ) :=
      (height_negativeSeam q).symm.trans ((congrArg height hq).trans hp)
    have hs : (q.val.1, (0 : ℝ)) ∈ signedCollarSource := by constructor <;> norm_num
    have he : radialSharedCoordinate (q.val.1, 0) hs = q := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change -(1 / 4 : ℝ) + (0 : ℝ) / 16 = q.val.2
        rw [ht]
        norm_num1
    refine ⟨q.val.1, ?_⟩
    change radialSharedCollar (q.val.1, 0) = p
    rw [radialSharedCollar_apply _ hs, he]
    exact hq

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

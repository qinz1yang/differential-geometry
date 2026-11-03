module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBase

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance carrierCharts_RimsSTR : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance carrierSmooth_RimsSTR : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def rimRadius : ℝ := √(15 / 16)

theorem rr_sq : rimRadius ^ 2 = 15 / 16 :=
  Real.sq_sqrt (by norm_num)

theorem rr_pos : 0 < rimRadius := Real.sqrt_pos.mpr (by norm_num)

theorem kap_lt_rr : kap < rimRadius := by
  rw [kap, rimRadius]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

theorem rr_lt_one : rimRadius < 1 := by
  rw [rimRadius, Real.sqrt_lt' (by norm_num)]
  norm_num

def zRim (τ : ℝ) : ℝ := (1 - 2 * τ) * edgeRadialScale rimRadius

def qRim (τ : ℝ) : ℂ := qOf rimRadius (zRim τ)

theorem norm_qRim (τ : ℝ) : ‖qRim τ‖ = rimRadius :=
  norm_qOf rr_pos.le _

theorem tOf_qRim (τ : ℝ) : tOf (qRim τ) = τ := by
  have hc := cR_pos kap_lt_rr
  rw [tOf, qRim, zOf_qOf rr_pos, norm_qOf rr_pos.le, zRim]
  field_simp
  ring

theorem re_lt_norm_qRim (τ : ℝ) : (qRim τ).re < ‖qRim τ‖ := by
  rw [norm_qRim, qRim, qOf_re]
  have h : zRim τ ^ 2 + 1 ≠ 0 := by positivity
  have h0 := rr_pos
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem zOf_qRim (τ : ℝ) : zOf (qRim τ) = zRim τ :=
  zOf_qOf rr_pos _

def rimVec (τ : ℝ) : EuclideanSpace ℝ (Fin 2) := modelPlaneComplex.symm (qRim τ)

theorem norm_rimVec (τ : ℝ) : ‖rimVec τ‖ = rimRadius := by
  rw [rimVec, LinearIsometryEquiv.norm_map, norm_qRim]

theorem contDiff_rimVec : ContDiff ℝ ∞ rimVec := by
  have hZ : ContDiff ℝ ∞ zRim := by
    unfold zRim
    exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hd : ContDiff ℝ ∞ fun τ => zRim τ ^ 2 + 1 := (hZ.pow 2).add contDiff_const
  have hne : ∀ τ, zRim τ ^ 2 + 1 ≠ 0 := fun τ => by positivity
  have h1 : ContDiff ℝ ∞ fun τ => rimRadius * (zRim τ ^ 2 - 1) / (zRim τ ^ 2 + 1) :=
    (contDiff_const.mul ((hZ.pow 2).sub contDiff_const)).div hd hne
  have h2 : ContDiff ℝ ∞ fun τ => 2 * rimRadius * zRim τ / (zRim τ ^ 2 + 1) :=
    (contDiff_const.mul hZ).div hd hne
  have hq : ContDiff ℝ ∞ qRim := by
    have h := Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2)
    convert h using 1
    funext τ
    apply Complex.ext <;> simp [qRim, qOf]
  exact modelPlaneComplex.symm.contDiff.comp hq

def rimPoint (τ : ℝ) : RadialBand.radialCircleBase :=
  ⟨⟨rimVec τ, by
    change ‖rimVec τ‖ < 1
    rw [norm_rimVec]
    exact rr_lt_one⟩, by
    change (1 / 2 : ℝ) < ‖rimVec τ‖ ^ 2
    rw [norm_rimVec, rr_sq]
    norm_num⟩

theorem qOfBase_rimPoint (τ : ℝ) : qOfBase (rimPoint τ) = qRim τ :=
  modelPlaneComplex.apply_symm_apply _

theorem contMDiff_rimPoint :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ rimPoint := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞
      (Subtype.val ∘ Subtype.val ∘ rimPoint :
        ℝ → EuclideanSpace ℝ (Fin 2)) :=
    contDiff_rimVec.contMDiff
  exact (contMDiff_subtypeVal_comp_iff RadialBand.radialCircleBase rimPoint).mp
    ((contMDiff_subtypeVal_comp_iff loopCircleBase (Subtype.val ∘ rimPoint)).mp h)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

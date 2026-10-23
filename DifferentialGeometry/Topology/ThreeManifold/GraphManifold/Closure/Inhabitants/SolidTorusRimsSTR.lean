import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBaseSTR

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

local instance carrierCharts_RimsSTR : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance carrierSmooth_RimsSTR : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def rr_STR : ℝ := √(15 / 16)

theorem rr_sq_STR : rr_STR ^ 2 = 15 / 16 :=
  Real.sq_sqrt (by norm_num)

theorem rr_pos_STR : 0 < rr_STR := Real.sqrt_pos.mpr (by norm_num)

theorem kap_lt_rr_STR : kap_STR < rr_STR := by
  rw [kap_STR, rr_STR]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

theorem rr_lt_one_STR : rr_STR < 1 := by
  rw [rr_STR, Real.sqrt_lt' (by norm_num)]
  norm_num

def zRim_STR (τ : ℝ) : ℝ := (1 - 2 * τ) * cR_STR rr_STR

def qRim_STR (τ : ℝ) : ℂ := qOf_STR rr_STR (zRim_STR τ)

theorem norm_qRim_STR (τ : ℝ) : ‖qRim_STR τ‖ = rr_STR :=
  norm_qOf_STR rr_pos_STR.le _

theorem tOf_qRim_STR (τ : ℝ) : tOf_STR (qRim_STR τ) = τ := by
  have hc := cR_pos_STR kap_lt_rr_STR
  rw [tOf_STR, qRim_STR, zOf_qOf_STR rr_pos_STR, norm_qOf_STR rr_pos_STR.le, zRim_STR]
  field_simp
  ring

theorem re_lt_norm_qRim_STR (τ : ℝ) : (qRim_STR τ).re < ‖qRim_STR τ‖ := by
  rw [norm_qRim_STR, qRim_STR, qOf_re_STR]
  have h : zRim_STR τ ^ 2 + 1 ≠ 0 := by positivity
  have h0 := rr_pos_STR
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem zOf_qRim_STR (τ : ℝ) : zOf_STR (qRim_STR τ) = zRim_STR τ :=
  zOf_qOf_STR rr_pos_STR _

def rimVec_STR (τ : ℝ) : EuclideanSpace ℝ (Fin 2) := modelPlaneComplex.symm (qRim_STR τ)

theorem norm_rimVec_STR (τ : ℝ) : ‖rimVec_STR τ‖ = rr_STR := by
  rw [rimVec_STR, LinearIsometryEquiv.norm_map, norm_qRim_STR]

theorem contDiff_rimVec_STR : ContDiff ℝ ∞ rimVec_STR := by
  have hZ : ContDiff ℝ ∞ zRim_STR := by
    unfold zRim_STR
    exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hd : ContDiff ℝ ∞ fun τ => zRim_STR τ ^ 2 + 1 := (hZ.pow 2).add contDiff_const
  have hne : ∀ τ, zRim_STR τ ^ 2 + 1 ≠ 0 := fun τ => by positivity
  have h1 : ContDiff ℝ ∞ fun τ => rr_STR * (zRim_STR τ ^ 2 - 1) / (zRim_STR τ ^ 2 + 1) :=
    (contDiff_const.mul ((hZ.pow 2).sub contDiff_const)).div hd hne
  have h2 : ContDiff ℝ ∞ fun τ => 2 * rr_STR * zRim_STR τ / (zRim_STR τ ^ 2 + 1) :=
    (contDiff_const.mul hZ).div hd hne
  have hq : ContDiff ℝ ∞ qRim_STR := by
    have h := Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2)
    convert h using 1
    funext τ
    apply Complex.ext <;> simp [qRim_STR, qOf_STR]
  exact modelPlaneComplex.symm.contDiff.comp hq

def rimPoint_STR (τ : ℝ) : X135Radial.radialCircleBase :=
  ⟨⟨rimVec_STR τ, by
    change ‖rimVec_STR τ‖ < 1
    rw [norm_rimVec_STR]
    exact rr_lt_one_STR⟩, by
    change (1 / 2 : ℝ) < ‖rimVec_STR τ‖ ^ 2
    rw [norm_rimVec_STR, rr_sq_STR]
    norm_num⟩

theorem qOfBase_rimPoint_STR (τ : ℝ) : qOfBase_STR (rimPoint_STR τ) = qRim_STR τ :=
  modelPlaneComplex.apply_symm_apply _

theorem contMDiff_rimPoint_STR :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ rimPoint_STR := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞
      (Subtype.val ∘ Subtype.val ∘ rimPoint_STR :
        ℝ → EuclideanSpace ℝ (Fin 2)) :=
    contDiff_rimVec_STR.contMDiff
  exact (contMDiff_subtypeVal_comp_iff X135Radial.radialCircleBase rimPoint_STR).mp
    ((contMDiff_subtypeVal_comp_iff loopCircleBase (Subtype.val ∘ rimPoint_STR)).mp h)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

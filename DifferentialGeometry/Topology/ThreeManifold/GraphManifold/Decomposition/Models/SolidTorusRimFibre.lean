module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialResidualFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialRimBase
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialLocalFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRimRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance rimFibreCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance rimFibre_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem mem_fibre {c : rows.circle.Base} {x : Wc.Carrier} :
    x ∈ rows.circle.fibre c ↔ ∃ _ : x ∈ RadialBand.radialCircleDomain,
      sphereSecond x.val = qOfBase c.1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y.val ∈ RadialBand.radialCircleDomain :=
      (stageGeometry ballZeroDomainsL).circle.restrictParent_le _ y.2
    refine ⟨hy', ?_⟩
    have h1 : (RadialBand.radialCircleProjection ⟨y.val, hy'⟩) = c.1 :=
      congrArg Subtype.val hy
    have h2 : modelPlaneComplex (RadialBand.radialCircleProjection ⟨y.val, hy'⟩).val.val =
        sphereSecond ((⟨y.val, hy'⟩ : RadialBand.radialCircleDomain)).val.val := modelPlaneComplex.apply_symm_apply _
    rw [h1] at h2
    exact h2.symm
  · rintro ⟨hx, hs⟩
    refine ⟨⟨x, (stageGeometry ballZeroDomainsL).circle.mem_restrictParent_of hx
      trivial⟩, ?_, rfl⟩
    refine Subtype.ext (Subtype.ext (Subtype.ext (modelPlaneComplex.injective ?_)))
    have h2 : modelPlaneComplex (RadialBand.radialCircleProjection ⟨x, hx⟩).val.val =
        sphereSecond ((⟨x, hx⟩ : RadialBand.radialCircleDomain)).val.val := modelPlaneComplex.apply_symm_apply _
    change modelPlaneComplex (RadialBand.radialCircleProjection ⟨x, hx⟩).val.val =
      modelPlaneComplex c.1.val.val
    rw [h2]
    exact hs

theorem fibre_height (c : rows.circle.Base) (x : Wc.Carrier)
    (hx : x ∈ rows.circle.fibre c) :
    RadialBand.height x = 1 - 2 * ‖qOfBase c.1‖ ^ 2 := by
  obtain ⟨-, hs⟩ := mem_fibre.1 hx
  have h := norm_second_sq x
  rw [hs] at h
  linarith

theorem fibre_re (c : rows.circle.Base) (x : Wc.Carrier)
    (hx : x ∈ rows.circle.fibre c) : sphereSecondRe x = (qOfBase c.1).re := by
  obtain ⟨-, hs⟩ := mem_fibre.1 hx
  change (sphereSecond x.val).re = _
  rw [hs]

theorem fibre_nonempty (c : rows.circle.Base) : ∃ x, x ∈ rows.circle.fibre c :=
  ⟨(RadialBand.radialFibrePoint c.1).val, mem_fibre.2
    ⟨(RadialBand.radialFibrePoint c.1).2, by
      have h2 : modelPlaneComplex
          (RadialBand.radialCircleProjection (RadialBand.radialFibrePoint c.1)).val.val =
          sphereSecond (RadialBand.radialFibrePoint c.1).val.val :=
        modelPlaneComplex.apply_symm_apply _
      have h3 := congrArg (fun b : RadialBand.radialCircleBase => modelPlaneComplex b.val.val)
        (RadialBand.radialFibrePoint_projection c.1)
      exact h2.symm.trans h3⟩⟩

def rimBase (c : rows.edge.Base) : rows.circle.Base :=
  ⟨rimPoint (coordE c), trivial⟩

theorem rimBase_smooth :
    ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase rows.edge.cbase := by
  have h : ContMDiff (𝓡 1) (𝓡 2) ∞ (fun c : Base1 => rimPoint (coordE c)) := by
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun c : Base1 => 0 + 1 * c.val 0) :=
      contMDiff_coord 1 0
    have hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun c : Base1 => coordE c) := by
      convert hc using 1
      funext c
      simp [coordE]
    exact contMDiff_rimPoint.comp hc'
  exact ((contMDiff_subtypeVal_comp_iff
    (⊤ : TopologicalSpace.Opens RadialBand.radialCircleBase) rimBase).mp h).contMDiffOn

theorem qOfBase_rimBase (c : rows.edge.Base) :
    qOfBase (rimBase c).1 = qRim (coordE c) :=
  qOfBase_rimPoint _

theorem rim_fibre (c : rows.edge.Base) :
    rows.edge.rim c = rows.circle.fibre (rimBase c) := by
  have hr : rows.edge.rim c = rimSet (coordE c) := rim_eq _ c
  rw [hr]
  ext y
  rw [mem_fibre, qOfBase_rimBase]
  constructor
  · rintro ⟨hy, ht, hs⟩
    have hn := norm_sphereFirst_sq_add y.val
    have hnorm : ‖sphereSecond y.val‖ = rimRadius := by
      have h1 : ‖sphereSecond y.val‖ ^ 2 = rimRadius ^ 2 := by
        rw [show rimRadius ^ 2 = 15 / 16 from Real.sq_sqrt (by norm_num)]; linarith
      have h2 := norm_nonneg (sphereSecond y.val)
      nlinarith [rr_pos]
    have hz : zOf (sphereSecond y.val) = zRim (coordE c) := by
      have hc := cR_pos kap_lt_rr
      have h1 : tOf (sphereSecond y.val) = coordE c := ht
      rw [tOf, hnorm] at h1
      rw [zRim]
      field_simp at h1 ⊢
      linarith
    have hh := height_eq_of_first y
    refine ⟨⟨by rw [hh]; linarith, by rw [hh, hs]; norm_num⟩, ?_⟩
    have := qOf_zOf hy.2
    rw [hnorm, hz] at this
    exact this.symm
  · rintro ⟨hy, hs⟩
    have hn := norm_sphereFirst_sq_add y.val
    have hnorm : ‖sphereSecond y.val‖ = rimRadius := by rw [hs]; exact norm_qRim _
    have hs1 : ‖sphereFirst y.val‖ ^ 2 = 1 / 16 := by
      have h : rimRadius ^ 2 = 15 / 16 := Real.sq_sqrt (by norm_num)
      rw [hnorm] at hn
      linarith
    have hp : y ∈ edgeParent := by
      refine ⟨by rw [hs1]; norm_num, ?_⟩
      rw [hs]
      exact re_lt_norm_qRim _
    exact ⟨hp, by rw [hs]; exact tOf_qRim _, hs1⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

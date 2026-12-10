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

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance rimFibreCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance rimFibre_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem mem_fibre {c : SolidTorusRows.rows.circle.Base} {x : Wc.Carrier} :
    x ∈ SolidTorusRows.rows.circle.fibre c ↔ ∃ _ : x ∈ Models.radialCircleDomain,
      sphereSecond x.val = SolidTorusEdgeBase.qOfBase c.1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y.val ∈ Models.radialCircleDomain :=
      (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL).circle.restrictParent_le _ y.2
    refine ⟨hy', ?_⟩
    have h1 : (Models.radialCircleProjection ⟨y.val, hy'⟩) = c.1 :=
      congrArg Subtype.val hy
    have h2 : SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨y.val, hy'⟩).val.val =
        sphereSecond ((⟨y.val, hy'⟩ : Models.radialCircleDomain)).val.val := SolidTorus.modelPlaneComplex.apply_symm_apply _
    rw [h1] at h2
    exact h2.symm
  · rintro ⟨hx, hs⟩
    refine ⟨⟨x, (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL).circle.mem_restrictParent_of hx
      trivial⟩, ?_, rfl⟩
    refine Subtype.ext (Subtype.ext (Subtype.ext (SolidTorus.modelPlaneComplex.injective ?_)))
    have h2 : SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val =
        sphereSecond ((⟨x, hx⟩ : Models.radialCircleDomain)).val.val := SolidTorus.modelPlaneComplex.apply_symm_apply _
    change SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val =
      SolidTorus.modelPlaneComplex c.1.val.val
    rw [h2]
    exact hs

theorem fibre_height (c : SolidTorusRows.rows.circle.Base) (x : Wc.Carrier)
    (hx : x ∈ SolidTorusRows.rows.circle.fibre c) :
    Models.height x = 1 - 2 * ‖SolidTorusEdgeBase.qOfBase c.1‖ ^ 2 := by
  obtain ⟨-, hs⟩ := mem_fibre.1 hx
  have h := norm_second_sq x
  rw [hs] at h
  linarith

theorem fibre_re (c : SolidTorusRows.rows.circle.Base) (x : Wc.Carrier)
    (hx : x ∈ SolidTorusRows.rows.circle.fibre c) : sphereSecondRe x = (SolidTorusEdgeBase.qOfBase c.1).re := by
  obtain ⟨-, hs⟩ := mem_fibre.1 hx
  change (sphereSecond x.val).re = _
  rw [hs]

theorem fibre_nonempty (c : SolidTorusRows.rows.circle.Base) : ∃ x, x ∈ SolidTorusRows.rows.circle.fibre c :=
  ⟨(Models.radialFibrePoint c.1).val, mem_fibre.2
    ⟨(Models.radialFibrePoint c.1).2, by
      have h2 : SolidTorus.modelPlaneComplex
          (Models.radialCircleProjection (Models.radialFibrePoint c.1)).val.val =
          sphereSecond (Models.radialFibrePoint c.1).val.val :=
        SolidTorus.modelPlaneComplex.apply_symm_apply _
      have h3 := congrArg (fun b : Models.radialCircleBase => SolidTorus.modelPlaneComplex b.val.val)
        (Models.radialFibrePoint_projection c.1)
      exact h2.symm.trans h3⟩⟩

def rimBase (c : SolidTorusRows.rows.edge.Base) : SolidTorusRows.rows.circle.Base :=
  ⟨rimPoint (coordE c), trivial⟩

theorem rimBase_smooth :
    ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase SolidTorusRows.rows.edge.cbase := by
  have h : ContMDiff (𝓡 1) (𝓡 2) ∞ (fun c : SolidTorusEdgeBase.Base1 => rimPoint (coordE c)) := by
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun c : SolidTorusEdgeBase.Base1 => 0 + 1 * c.val 0) :=
      SolidTorusEdgeBase.contMDiff_coord 1 0
    have hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun c : SolidTorusEdgeBase.Base1 => coordE c) := by
      convert hc using 1
      funext c
      simp [coordE]
    exact contMDiff_rimPoint.comp hc'
  exact ((contMDiff_subtypeVal_comp_iff
    (⊤ : TopologicalSpace.Opens Models.radialCircleBase) rimBase).mp h).contMDiffOn

theorem qOfBase_rimBase (c : SolidTorusRows.rows.edge.Base) :
    SolidTorusEdgeBase.qOfBase (rimBase c).1 = qRim (coordE c) :=
  qOfBase_rimPoint _

theorem rim_fibre (c : SolidTorusRows.rows.edge.Base) :
    SolidTorusRows.rows.edge.rim c = SolidTorusRows.rows.circle.fibre (rimBase c) := by
  have hr : SolidTorusRows.rows.edge.rim c = rimSet (coordE c) := SolidTorusEdgeBundle.rim_eq _ c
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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

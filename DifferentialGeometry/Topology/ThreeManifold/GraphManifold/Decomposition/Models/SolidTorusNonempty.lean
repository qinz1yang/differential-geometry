module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRimFibre

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance nonemptyCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance nonempty_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def qStar : ℂ := ⟨0, 7 / 8⟩

def cStar : rows.circle.Base :=
  ⟨⟨⟨modelPlaneComplex.symm qStar, by
    change ‖modelPlaneComplex.symm qStar‖ < 1
    rw [LinearIsometryEquiv.norm_map]
    have : ‖qStar‖ = 7 / 8 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change √(0 * 0 + 7 / 8 * (7 / 8)) = 7 / 8
      rw [show (0 : ℝ) * 0 + 7 / 8 * (7 / 8) = (7 / 8) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [this]
    norm_num⟩, by
    change (1 / 2 : ℝ) < ‖modelPlaneComplex.symm qStar‖ ^ 2
    rw [LinearIsometryEquiv.norm_map]
    have : ‖qStar‖ ^ 2 = 49 / 64 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (0 : ℝ) * 0 + 7 / 8 * (7 / 8) = 49 / 64
      norm_num
    rw [this]
    norm_num⟩, trivial⟩

theorem norm_cStar : ‖qOfBase cStar.1‖ ^ 2 = 49 / 64 := by
  rw [show qOfBase cStar.1 = qStar from modelPlaneComplex.apply_symm_apply _, Complex.sq_norm, Complex.normSq_apply]
  change (0 : ℝ) * 0 + 7 / 8 * (7 / 8) = 49 / 64
  norm_num

theorem cStar_mem_cbase : cStar ∈ rows.circle.cbase := by
  change (5 / 8 ≤ ‖qOfBase cStar.1‖ ^ 2 ∧ ‖qOfBase cStar.1‖ ^ 2 ≤ 15 / 16 ∧
    (qOfBase cStar.1).re ≤ 4 / 5)
  rw [norm_cStar, show qOfBase cStar.1 = qStar from modelPlaneComplex.apply_symm_apply _]
  change 5 / 8 ≤ (49 / 64 : ℝ) ∧ (49 / 64 : ℝ) ≤ 15 / 16 ∧ (0 : ℝ) ≤ 4 / 5
  norm_num

theorem region_subset_domain :
    rows.circle.region ⊆ (rows.circle.domain : Set Wc.Carrier) := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

theorem region_nonempty : ∃ p : Wc.Carrier, p ∈ rows.circle.region ∧
    p ∈ (rows.circle.domain : Set Wc.Carrier) ∧ sphereSecond p.val = qStar ∧
    RadialBand.height p = -(17 / 32 : ℝ) := by
  obtain ⟨x, hx⟩ := fibre_nonempty cStar
  have hreg : x ∈ rows.circle.region := by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, ?_, rfl⟩
    change rows.circle.proj y ∈ rows.circle.cbase
    rw [hy]
    exact cStar_mem_cbase
  refine ⟨x, hreg, region_subset_domain hreg, ?_, ?_⟩
  · obtain ⟨-, hs⟩ := mem_fibre.1 hx
    rw [hs, show qOfBase cStar.1 = qStar from modelPlaneComplex.apply_symm_apply _]
  · rw [fibre_height cStar x hx, norm_cStar]
    norm_num

theorem domain_nonempty : ((rows.circle.domain : Set Wc.Carrier)).Nonempty := by
  obtain ⟨p, -, hp, -⟩ := region_nonempty
  exact ⟨p, hp⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

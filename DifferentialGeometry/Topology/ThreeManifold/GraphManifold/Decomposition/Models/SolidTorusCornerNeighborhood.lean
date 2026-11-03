module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFibreResiduals

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance cornerNeighborhoodCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance cornerNeighborhood_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def patch : TopologicalSpace.Opens rows.circle.Base :=
  ⟨{c | 9 / 10 < ‖vOf c‖ ^ 2 ∧ |reL (vOf c) - 4 / 5| < 1 / 100},
    by
    have h1 : Continuous fun c : rows.circle.Base => ‖vOf c‖ ^ 2 :=
      (continuous_norm.comp contMDiff_vOf.continuous).pow 2
    have h2 : Continuous fun c : rows.circle.Base => |reL (vOf c) - 4 / 5| :=
      continuous_abs.comp ((reL.continuous.comp contMDiff_vOf.continuous).sub
        continuous_const)
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2 continuous_const)⟩

def nbhd : Set rows.circle.domain := rows.circle.proj ⁻¹' (patch : Set _)

theorem nbhd_open : IsOpen nbhd :=
  patch.isOpen.preimage rows.circle.proj.continuous

theorem second_proj (x : rows.circle.domain) :
    sphereSecond x.val.val = qOfBase (rows.circle.proj x).1 :=
  (mem_fibre.1 (⟨x, rfl, rfl⟩ : x.val ∈ rows.circle.fibre (rows.circle.proj x))).2

theorem nbhd_facts (x : rows.circle.domain) (hx : x ∈ nbhd) :
    9 / 10 < ‖sphereSecond x.val.val‖ ^ 2 ∧ |(sphereSecond x.val.val).re - 4 / 5| < 1 / 100 := by
  have h1 : 9 / 10 < ‖vOf (rows.circle.proj x)‖ ^ 2 := hx.1
  have h2 : |reL (vOf (rows.circle.proj x)) - 4 / 5| < 1 / 100 := hx.2
  rw [second_proj x]
  rw [norm_q_sq, ← re_q] at *
  exact ⟨h1, h2⟩

theorem nbhd_edgeParent (x : rows.circle.domain) (hx : x ∈ nbhd) :
    x.val ∈ edgeParent := by
  obtain ⟨h1, h2⟩ := nbhd_facts x hx
  have hn := norm_sphereFirst_sq_add x.val.val
  refine ⟨by linarith, ?_⟩
  have h3 := (abs_lt.1 h2).2
  by_contra hcon
  have h4 := not_lt.1 hcon
  have h5 := norm_nonneg (sphereSecond x.val.val)
  nlinarith

theorem nbhd_edgeSource (x : rows.circle.domain) (hx : x ∈ nbhd) :
    x.val ∈ rows.edge.source :=
  (stageGeometry ballZeroDomainsL).edge.mem_restrictParent_of
    (nbhd_edgeParent x hx) trivial

theorem nbhd_height (x : rows.circle.domain) (hx : x ∈ nbhd) :
    RadialBand.height x.val < -(4 / 5 : ℝ) := by
  obtain ⟨h1, -⟩ := nbhd_facts x hx
  have h := norm_second_sq x.val
  linarith

theorem ratioL_eq_b (x : rows.circle.domain) (hx : x ∈ nbhd) :
    ratioL x.val = 4 * tOf (sphereSecond x.val.val) *
      (1 - tOf (sphereSecond x.val.val)) := by
  obtain ⟨h1, h2⟩ := nbhd_facts x hx
  have hy := nbhd_edgeParent x hx
  have hk := kap_lt_norm_of_edgeParent hy
  have hre : (sphereSecond x.val.val).re < ‖sphereSecond x.val.val‖ := hy.2
  have hcut : cut (sphereSecond x.val.val) = 1 :=
    cut_eq_one (by have := (abs_lt.1 h2).2; norm_num [kap]; linarith) (by linarith)
  change lamMix (sphereSecond x.val.val) * ((4 / 5 : ℝ) - (sphereSecond x.val.val).re) = _
  rw [lam1_eq_of_cut hcut]
  exact (four_t hk hre).symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

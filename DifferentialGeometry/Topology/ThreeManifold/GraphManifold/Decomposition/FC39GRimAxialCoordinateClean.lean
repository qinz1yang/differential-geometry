import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimAxialCoordinate

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

local instance cellOneChartsClean_GRIM : ChartedSpace (EuclideanHalfSpace 1) (ClosedCell 1) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 0

theorem contMDiff_iccToCellOne_clean_GRIM :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ iccToCellOne_GRIM := by
  rw [ContMDiff.iff_comp_isImmersion isImmersion_cellOne_val_GRIM]
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) (2 * s - 1)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, PiLp.single_eq_same]
    exact (contDiff_const.mul contDiff_id).sub contDiff_const
  refine ⟨?_, hlin.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  exact (hlin.continuous.comp continuous_subtype_val).subtype_mk _

theorem cellOneIccDiffeo_clean_GRIM :
    ⇑cellOneIccDiffeo_GRIM = cellOneToIcc_GRIM ∧
      ⇑cellOneIccDiffeo_GRIM.symm = iccToCellOne_GRIM ∧
      ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ cellOneIccDiffeo_GRIM.symm :=
  ⟨rfl, rfl, contMDiff_iccToCellOne_clean_GRIM⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

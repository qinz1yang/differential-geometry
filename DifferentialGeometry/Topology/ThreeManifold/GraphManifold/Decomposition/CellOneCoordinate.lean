module

public import DifferentialGeometry.Topology.Manifold.OneManifold.AxialCoordinate

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance cellOneCharts : ChartedSpace (EuclideanHalfSpace 1) (ClosedCell 1) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 0

theorem contMDiff_iccToCellOne_clean_GRIM :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ Manifold.OneManifold.iccToCellOne := by
  rw [ContMDiff.iff_comp_isImmersion Manifold.OneManifold.isImmersion_cellOne_val]
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) (2 * s - 1)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, PiLp.single_eq_same]
    exact (contDiff_const.mul contDiff_id).sub contDiff_const
  refine ⟨?_, hlin.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  exact (hlin.continuous.comp continuous_subtype_val).subtype_mk _

theorem cellOneIccDiffeo_symm_contMDiff :
    ⇑Manifold.OneManifold.cellOneIccDiffeo = Manifold.OneManifold.cellOneToIcc ∧
      ⇑Manifold.OneManifold.cellOneIccDiffeo.symm = Manifold.OneManifold.iccToCellOne ∧
      ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ Manifold.OneManifold.cellOneIccDiffeo.symm :=
  ⟨rfl, rfl, contMDiff_iccToCellOne_clean_GRIM⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

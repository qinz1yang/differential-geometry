module

public import DifferentialGeometry.Topology.Surface.Recognition.DiskParametrizationOfFibre

@[expose] public section

set_option autoImplicit false

open Set Function Topology Metric

noncomputable section

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

def planeDiskFibre : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set _) ≃ₜ ClosedCell 2 :=
  diskClosedCellHomeomorph

theorem exists_diskParam_plane :
    ∃ h : Disk 2 → EuclideanSpace ℝ (Fin 2), Continuous h ∧ Injective h ∧
      range h = closedBall 0 1 ∧ h '' diskSphere 2 = Subtype.val '' (planeDiskFibre ⁻¹'
        {x : ClosedCell 2 | ‖x.1‖ = 1}) :=
  exists_diskParam_of_fibre planeDiskFibre rfl

theorem isCompact_planeDiskFibre :
    IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isCompact_of_homeomorph_closedCell planeDiskFibre

end DifferentialGeometry.Topology.Surface

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.OrientedReconstruction
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SmoothReconstruction

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
universe u

theorem componentsGeometrize_of_cutCapSumData
    {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}
    (R : DifferentialGeometry.RicciFlow.Surgery.CutCapSumData E)
    (retained : ThreeManifold.ComponentsGeometrize Q) (discarded : ThreeManifold.ComponentsGeometrize E.discarded)
    (cycles : ∀ w, 0 < R.sphereProducts w →
      ThreeManifold.Geometrizes (sphereTwoTimesCircleLift.ulift.{0, u})) : ThreeManifold.ComponentsGeometrize M := by
  let := R.finite_group
  let := Fintype.ofFinite R.Group
  let F := fun w => finiteConnectedSum ((R.factors w).map E.capped.component ++
    List.replicate (R.sphereProducts w) (sphereTwoTimesCircleLift.ulift.{0, u}))
  have capped : ThreeManifold.ComponentsGeometrize E.capped := by
    intro K
    rcases DifferentialGeometry.RicciFlow.Surgery.cap_component_retained_or_discarded E K with
      ⟨q, _, ⟨f⟩⟩ | ⟨d, _, ⟨f⟩⟩
    · exact ThreeManifold.geometrizes_of_orientedDiffeomorph f.symm (retained _)
    · exact ThreeManifold.geometrizes_of_orientedDiffeomorph f.symm (discarded _)
  have hF : ∀ w, ThreeManifold.Geometrizes (F w) := by
    intro w
    apply geometrizes_finiteConnectedSum
    intro P hP
    rcases List.mem_append.mp hP with hP | hP
    · obtain ⟨K, _, rfl⟩ := List.mem_map.mp hP
      exact capped K
    · obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hP
      exact cycles w (Nat.pos_of_ne_zero hn)
  exact ThreeManifold.componentsGeometrize_of_diffeomorph
    (N := closedOrientedUnion (fun w => (F w).toClosedOrientedManifold)) R.reconstruct
    (ThreeManifold.componentsGeometrize_union _ (fun w => (ThreeManifold.componentsGeometrize_iff (F w)).mpr (hF w)))

theorem componentsGeometrize_of_cutCap
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
    (retained : ThreeManifold.ComponentsGeometrize Q) (discarded : ThreeManifold.ComponentsGeometrize E.discarded)
    (cycle : ThreeManifold.Geometrizes (sphereTwoTimesCircleLift.ulift.{0, u})) :
    ThreeManifold.ComponentsGeometrize M := by
  obtain ⟨R⟩ := DifferentialGeometry.RicciFlow.Surgery.cutCapSumData E
  exact componentsGeometrize_of_cutCapSumData R retained discarded (fun _ _ => cycle)

theorem geometrizes_of_poincareStandard (standard : ThreeManifold.StandardFactorEndpoints.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3) (h : isPoincareStandard M.Carrier) :
    ThreeManifold.Geometrizes M := by
  obtain ⟨R⟩ := h
  exact ThreeManifold.geometrizes_of_diffeomorph R.diffeomorph.symm
    (geometrizes_finiteConnectedSum R.factors (fun P hP => standard P (R.standard P hP)))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization

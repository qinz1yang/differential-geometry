module

public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

abbrev ContinuousFreeLoop (X : Type*) [TopologicalSpace X] :=
  DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop X

abbrev IsContractibleLoop {X : Type*} [TopologicalSpace X]
    (γ : ContinuousFreeLoop X) : Prop :=
  DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop γ

abbrev FreeHomotopyClass (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass X Y

namespace FreeHomotopyClass

abbrev mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : DifferentialGeometry.Topology.FreeHomotopyClass X Y :=
  DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.mk f

end FreeHomotopyClass

theorem isContractibleLoop_of_pathConnected_family
    {X T P : Type*} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace P]
    [PathConnectedSpace T]
    (R : C(T × P, ContinuousFreeLoop X)) (t₀ : T)
    (h : ∀ p, IsContractibleLoop (R (t₀, p))) :
    ∀ t p, IsContractibleLoop (R (t, p)) ∧
      FreeHomotopyClass.mk (R (t, p)) = FreeHomotopyClass.mk (R (t₀, p)) := by
  intro t p
  have hpath : Joined (R (t₀, p)) (R (t, p)) :=
    (PathConnectedSpace.joined t₀ t).map
      (R.continuous.comp (continuous_id.prodMk (continuous_const (y := p))))
  have hhom : ContinuousMap.Homotopic (R (t₀, p)) (R (t, p)) :=
    (DifferentialGeometry.Topology.homotopic_iff_joined _ _).mpr hpath
  constructor
  · obtain ⟨q, hq⟩ := h p
    exact ⟨q, hhom.symm.trans hq⟩
  · exact (DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.mk_eq_mk_iff _ _).mpr hhom.symm

end DifferentialGeometry.Topology

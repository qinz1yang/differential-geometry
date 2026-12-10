module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected

public section

noncomputable section

namespace DifferentialGeometry.Topology.Homotopy.LoopModel

protected abbrev Circle := AddCircle (1 : ℝ)

abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

abbrev ContinuousFreeLoop (Q : Type*) [TopologicalSpace Q] := C(LoopModel.Circle, Q)

abbrev SphereFamily (Q : Type*) [TopologicalSpace Q] := C(Sphere 2, ContinuousFreeLoop Q)

variable {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

@[expose] def loopEvaluation : C(ContinuousFreeLoop Q, Q) :=
  ⟨fun γ => γ 0, continuous_eval_const 0⟩

@[expose] def constantLoops : C(Q, ContinuousFreeLoop Q) := ContinuousMap.const'

abbrev BasedContinuousLoop (q : Q) := {γ : ContinuousFreeLoop Q // γ 0 = q}

@[expose] def basedConstantLoop (q : Q) : BasedContinuousLoop q := ⟨constantLoops q, rfl⟩

@[expose] def basedLoopInclusion (q : Q) : C(BasedContinuousLoop q, ContinuousFreeLoop Q) :=
  ⟨Subtype.val, continuous_subtype_val⟩

@[expose] def loopPostcompose (f : C(P, Q)) : C(ContinuousFreeLoop P, ContinuousFreeLoop Q) :=
  ⟨fun γ => f.comp γ, ContinuousMap.continuous_postcomp f⟩

@[expose] def IsContractibleLoop (γ : ContinuousFreeLoop Q) : Prop :=
  ∃ q : Q, ContinuousMap.Homotopic γ (constantLoops q)

abbrev ContractibleContinuousLoop (Q : Type*) [TopologicalSpace Q] :=
  {γ : ContinuousFreeLoop Q // IsContractibleLoop γ}

abbrev ContractibleSphereFamily (Q : Type*) [TopologicalSpace Q] :=
  C(Sphere 2, ContractibleContinuousLoop Q)

theorem IsContractibleLoop.postcompose {γ : ContinuousFreeLoop P}
    (hγ : IsContractibleLoop γ) (f : C(P, Q)) :
    IsContractibleLoop (loopPostcompose f γ) := by
  obtain ⟨p, hp⟩ := hγ
  exact ⟨f p, (ContinuousMap.Homotopic.refl f).comp hp⟩

@[expose] def contractibleLoopPostcompose (f : C(P, Q)) :
    C(ContractibleContinuousLoop P, ContractibleContinuousLoop Q) :=
  ⟨fun γ => ⟨loopPostcompose f γ.1, γ.2.postcompose f⟩,
    ((loopPostcompose f).continuous.comp continuous_subtype_val).subtype_mk _⟩

@[expose] def freeHomotopySetoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Setoid C(X, Y) := ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

@[expose] def FreeHomotopyClass (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Quotient (freeHomotopySetoid X Y)

abbrev FreeSphereClass (Q : Type*) [TopologicalSpace Q] :=
  FreeHomotopyClass (Sphere 2) (ContinuousFreeLoop Q)

abbrev FreeContractibleSphereClass (Q : Type*) [TopologicalSpace Q] :=
  FreeHomotopyClass (Sphere 2) (ContractibleContinuousLoop Q)

namespace FreeHomotopyClass

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[expose] def mk (f : C(X, Y)) : FreeHomotopyClass X Y := Quotient.mk _ f

@[expose] def map (f : C(Y, Z)) : FreeHomotopyClass X Y → FreeHomotopyClass X Z :=
  Quotient.map (fun g => f.comp g)
    (fun _ _ h => (ContinuousMap.Homotopic.refl f).comp h)

end FreeHomotopyClass

@[expose] def sphereFamilyUncurry (Γ : SphereFamily Q) : C(Sphere 2 × LoopModel.Circle, Q) := Γ.uncurry

end DifferentialGeometry.Topology.Homotopy.LoopModel

namespace DifferentialGeometry.Topology.Homotopy.LoopModel

abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)

end DifferentialGeometry.Topology.Homotopy.LoopModel

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation

instance sphereTwo_connectedSpace : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]))
      (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation

module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityCutChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalRegionConvexity
public import DifferentialGeometry.Analysis.Estimates.UniformScaling
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract
public import DifferentialGeometry.Analysis.Calculus.Derivative.UniformLimit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.Topology.ThreeManifold
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TubeSystem
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type u} [TopologicalSpace M] (T : TubeSystem M)

structure MiddleSphereSides (a : T.Index) : Type u where
  A : Set M
  B : Set M
  isOpen_A : IsOpen A
  isOpen_B : IsOpen B
  disjoint : Disjoint A B
  union_eq : A ∪ B = (T.middleSphere a)ᶜ
  positiveTube_subset : T.positiveTube a ⊆ A
  negativeTube_subset : T.negativeTube a ⊆ B

def middleSphereSeparation (T : TubeSystem M) : Prop :=
  ∀ a : T.Index, Nonempty (T.MiddleSphereSides a)

section Sides

variable {T}

theorem puncturedCore_subset_sides {a : T.Index} (H : T.MiddleSphereSides a) :
    T.puncturedCore ⊆ H.A ∪ H.B := by
  intro x hx
  rw [H.union_eq]
  exact fun h => (T.mem_puncturedCore_iff x).mp hx a h

theorem preimage_side_A_inter_preimage_side_B {a : T.Index} (H : T.MiddleSphereSides a) :
    ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.A) ∩
      ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.B) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨u, huA, huB⟩
  exact Set.disjoint_left.mp H.disjoint huA huB

end Sides

private def neckTubeSystem : TubeSystem TubeDomain where
  Index := PUnit
  finiteIndex := inferInstance
  tube := fun _ => ContinuousMap.id TubeDomain
  embedding := fun _ => Topology.IsEmbedding.id
  disjoint := fun a b hab => (hab (Subsingleton.elim a b)).elim

private theorem neckTubeSystem_middleSphere :
    (neckTubeSystem).middleSphere PUnit.unit = {z : TubeDomain | (z.2 : ℝ) = 0} := by
  simp [TubeSystem.middleSphere, neckTubeSystem]

private theorem neckTubeSystem_positiveTube :
    (neckTubeSystem).positiveTube PUnit.unit = {z : TubeDomain | 0 < (z.2 : ℝ)} := by
  simp [TubeSystem.positiveTube, neckTubeSystem]

private theorem neckTubeSystem_negativeTube :
    (neckTubeSystem).negativeTube PUnit.unit = {z : TubeDomain | (z.2 : ℝ) < 0} := by
  simp [TubeSystem.negativeTube, neckTubeSystem]

private def neckTubeSystemSides : (neckTubeSystem).MiddleSphereSides PUnit.unit where
  A := {z : TubeDomain | 0 < (z.2 : ℝ)}
  B := {z : TubeDomain | (z.2 : ℝ) < 0}
  isOpen_A := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  isOpen_B := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  disjoint := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : (0 : ℝ) < (z.2 : ℝ) := hz
    have h2 : (z.2 : ℝ) < 0 := hz'
    exact absurd h1 (not_lt.mpr h2.le)
  union_eq := by
    rw [neckTubeSystem_middleSphere]
    ext z
    constructor
    · rintro (h | h)
      · exact fun hz => (ne_of_gt h) hz
      · exact fun hz => (ne_of_lt h) hz
    · intro hz
      have hz' : (z.2 : ℝ) ≠ 0 := fun h => hz h
      rcases lt_or_gt_of_ne hz' with h | h
      · exact Or.inr h
      · exact Or.inl h
  positiveTube_subset := by rw [neckTubeSystem_positiveTube]
  negativeTube_subset := by rw [neckTubeSystem_negativeTube]

private theorem neckTubeSystem_middleSphereSeparation :
    (neckTubeSystem).middleSphereSeparation :=
  fun _ => ⟨neckTubeSystemSides⟩

section CutSystem

variable [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (T : TubeSystem M)

structure PuncturedCoreCutSystem (c : ConnectedComponents ↥T.core) : Type u where
  n : ℕ
  W : ℕ → Set ↥T.puncturedCore
  L : ℕ → Set ↥T.puncturedCore
  R : ℕ → Set ↥T.puncturedCore
  isOpen_L : ∀ k, IsOpen (L k)
  isOpen_R : ∀ k, IsOpen (R k)
  cover : ∀ k, W k ⊆ L k ∪ R k
  next : ∀ k, W (k + 1) = W k ∩ L k ∨ W (k + 1) = W k ∩ R k
  simplyConnected_overlap : ∀ k, SimplyConnectedSpace ↥(W k ∩ (L k ∩ R k))
  pathConnected_left : ∀ k, PathConnectedSpace ↥(W k ∩ L k)
  pathConnected_right : ∀ k, PathConnectedSpace ↥(W k ∩ R k)
  terminal : W n = T.puncturedCoreComponent c
  base : SimplyConnectedSpace ↥(W 0)

namespace PuncturedCoreCutSystem
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] {T : TubeSystem M} {c : ConnectedComponents ↥T.core}

omit [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
def toCutChain (d : T.PuncturedCoreCutSystem c) : T.PuncturedCoreCutChain c where
  n := d.n
  W := d.W
  L := d.L
  R := d.R
  isOpen_L := d.isOpen_L
  isOpen_R := d.isOpen_R
  cover := d.cover
  next := d.next
  simplyConnected_overlap := d.simplyConnected_overlap
  pathConnected_left := d.pathConnected_left
  pathConnected_right := d.pathConnected_right
  terminal := d.terminal

omit [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent (d : T.PuncturedCoreCutSystem c) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) :=
  T.simplyConnectedSpace_puncturedCoreComponent_of_cutChain d.toCutChain d.base

end PuncturedCoreCutSystem

end CutSystem

end TubeSystem

namespace Surgery.SmoothCutCapTransition
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem hasPuncturedCoreCutChain_of_isEmpty_index
    [IsEmpty E.trace.tubes.Index] [LocallyConnectedSpace ↥E.trace.tubes.core]
    [SimplyConnectedSpace P.Carrier] : E.HasPuncturedCoreCutChain := by
  intro c _
  have hsc : SimplyConnectedSpace
      ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :=
    E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_of_isEmpty_index
      (fun a => E.tube_smooth a) (E.childCoreComponent c)
  exact ⟨TubeSystem.PuncturedCoreCutChain.ofSimplyConnectedComponent E.trace.tubes
    (E.childCoreComponent c) hsc, hsc⟩

def HasPuncturedCoreCutSystem : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      Nonempty (E.trace.tubes.PuncturedCoreCutSystem (E.childCoreComponent c))

theorem hasPuncturedCoreCutChain_of_hasPuncturedCoreCutSystem
    (h : E.HasPuncturedCoreCutSystem) : E.HasPuncturedCoreCutChain :=
  fun c hpar => (h c hpar).elim fun d => ⟨d.toCutChain, d.base⟩

theorem hasPuncturedCoreCutSystem_of_componentwisePuncturedCoreOfParent
    (h : E.ComponentwisePuncturedCoreOfParent) : E.HasPuncturedCoreCutSystem :=
  fun c hpar =>
    let hsc : SimplyConnectedSpace
        ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) := h c hpar
    let ch := TubeSystem.PuncturedCoreCutChain.ofSimplyConnectedComponent E.trace.tubes
      (E.childCoreComponent c) hsc
    ⟨{ n := ch.n
       W := ch.W
       L := ch.L
       R := ch.R
       isOpen_L := ch.isOpen_L
       isOpen_R := ch.isOpen_R
       cover := ch.cover
       next := ch.next
       simplyConnected_overlap := ch.simplyConnected_overlap
       pathConnected_left := ch.pathConnected_left
       pathConnected_right := ch.pathConnected_right
       terminal := ch.terminal
       base := hsc }⟩

end Surgery.SmoothCutCapTransition

end DifferentialGeometry.Topology.ThreeManifold

module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Topology.Connected.Clopen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCoreRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction
public import DifferentialGeometry.Topology.VanKampen.TwoCoverChain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TubeSystem

variable {M : Type u} [TopologicalSpace M] (T : TubeSystem M)

section Alignment

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

omit [IsManifold ThreeModel ∞ M] in
theorem puncturedCoreComponent_eq_connectedComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    [LocallyConnectedSpace ↥T.core] (c : ConnectedComponents ↥T.core) :
    ∃ u : ↥T.puncturedCore, T.puncturedCoreComponent c = connectedComponent u := by
  classical
  let φ : ↥T.puncturedCore → ConnectedComponents ↥T.core := fun u =>
    ConnectedComponents.mk (T.coreRetraction hsm u)
  have hφ : Continuous φ :=
    ConnectedComponents.continuous_coe.comp (T.coreRetraction hsm).continuous
  have hA : T.puncturedCoreComponent c = φ ⁻¹' {c} := by
    ext u
    simp only [TubeSystem.puncturedCoreComponent, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, φ, TubeSystem.coreRetraction, ContinuousMap.coe_mk]
  have hclopen : IsClopen (T.puncturedCoreComponent c) := by
    rw [hA]
    exact (isClopen_discrete {c}).preimage hφ
  have hpre : IsPreconnected (T.puncturedCoreComponent c) := by
    refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
    have hfr : Continuous fun z : ↥(T.puncturedCoreComponent c) => f (z.1 : ↥T.puncturedCore) :=
      hf.domRestrict
    have hstep : ∀ z : ↥(T.puncturedCoreComponent c),
        f (z.1 : ↥T.puncturedCore) =
          f ((T.coreComponentInclusion c (T.coreComponentRetraction hsm c z)).1 :
            ↥T.puncturedCore) := by
      intro z
      have hcont : Continuous fun t : I =>
          f (((T.coreComponentHomotopy hsm c) (t, z)).1 : ↥T.puncturedCore) :=
        hfr.comp (((T.coreComponentHomotopy hsm c).continuous_toFun).comp
          (continuous_id.prodMk continuous_const))
      have hconst : ∀ s t : I,
          f (((T.coreComponentHomotopy hsm c) (s, z)).1 : ↥T.puncturedCore) =
            f (((T.coreComponentHomotopy hsm c) (t, z)).1 : ↥T.puncturedCore) := by
        intro s t
        have hcl : IsClopen ((fun u : I =>
            f (((T.coreComponentHomotopy hsm c) (u, z)).1 : ↥T.puncturedCore)) ⁻¹'
              ({true} : Set Bool)) :=
          (isClopen_discrete _).preimage hcont
        rcases disjoint_or_subset_of_isClopen (isPreconnected_univ (α := I)) hcl with h | h
        · have hs : f (((T.coreComponentHomotopy hsm c) (s, z)).1 : ↥T.puncturedCore) ≠ true :=
            fun hns => Set.disjoint_left.mp h (mem_univ s) hns
          have ht : f (((T.coreComponentHomotopy hsm c) (t, z)).1 : ↥T.puncturedCore) ≠ true :=
            fun hnt => Set.disjoint_left.mp h (mem_univ t) hnt
          rw [Bool.eq_false_of_not_eq_true hs, Bool.eq_false_of_not_eq_true ht]
        · have hs : f (((T.coreComponentHomotopy hsm c) (s, z)).1 : ↥T.puncturedCore) = true :=
            h (mem_univ s)
          have ht : f (((T.coreComponentHomotopy hsm c) (t, z)).1 : ↥T.puncturedCore) = true :=
            h (mem_univ t)
          rw [hs, ht]
      have h01 := hconst 0 1
      have h0 : (((T.coreComponentHomotopy hsm c) ((0 : I), z)).1 : ↥T.puncturedCore) =
          (z.1 : ↥T.puncturedCore) :=
        congrArg Subtype.val ((T.coreComponentHomotopy hsm c).map_zero_left z)
      have h1 : (((T.coreComponentHomotopy hsm c) ((1 : I), z)).1 : ↥T.puncturedCore) =
          ((T.coreComponentInclusion c (T.coreComponentRetraction hsm c z)).1 :
            ↥T.puncturedCore) := by
        have hmap := (T.coreComponentHomotopy hsm c).map_one_left z
        simp only [ContinuousMap.comp_apply] at hmap
        exact congrArg Subtype.val hmap
      rwa [h0, h1] at h01
    have hR : ∀ v w : ComponentCarrier c,
        f ((T.coreComponentInclusion c v).1 : ↥T.puncturedCore) =
          f ((T.coreComponentInclusion c w).1 : ↥T.puncturedCore) := by
      have hpc : PreconnectedSpace (ComponentCarrier c) := by
        obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c
        change PreconnectedSpace
          ↥(ConnectedComponents.mk ⁻¹'
            ({ConnectedComponents.mk x₀} : Set (ConnectedComponents ↥T.core)))
        exact (connectedComponents_preimage_singleton (x := x₀)).symm ▸
          Subtype.preconnectedSpace (isPreconnected_connectedComponent (x := x₀))
      have hcomp : Continuous fun v : ComponentCarrier c =>
          f ((T.coreComponentInclusion c v).1 : ↥T.puncturedCore) :=
        hfr.comp (T.coreComponentInclusion c).continuous
      intro v w
      have hcl : IsClopen ((fun u : ComponentCarrier c =>
          f ((T.coreComponentInclusion c u).1 : ↥T.puncturedCore)) ⁻¹'
            ({true} : Set Bool)) :=
        (isClopen_discrete _).preimage hcomp
      rcases disjoint_or_subset_of_isClopen (@isPreconnected_univ (ComponentCarrier c) _ hpc) hcl
        with h | h
      · have hv : f ((T.coreComponentInclusion c v).1 : ↥T.puncturedCore) ≠ true :=
          fun hnv => Set.disjoint_left.mp h (mem_univ v) hnv
        have hw : f ((T.coreComponentInclusion c w).1 : ↥T.puncturedCore) ≠ true :=
          fun hnw => Set.disjoint_left.mp h (mem_univ w) hnw
        rw [Bool.eq_false_of_not_eq_true hv, Bool.eq_false_of_not_eq_true hw]
      · have hv : f ((T.coreComponentInclusion c v).1 : ↥T.puncturedCore) = true :=
          h (mem_univ v)
        have hw : f ((T.coreComponentInclusion c w).1 : ↥T.puncturedCore) = true :=
          h (mem_univ w)
        rw [hv, hw]
    calc f x = f ((T.coreComponentInclusion c
            (T.coreComponentRetraction hsm c ⟨x, hx⟩)).1 : ↥T.puncturedCore) := hstep ⟨x, hx⟩
      _ = f ((T.coreComponentInclusion c
            (T.coreComponentRetraction hsm c ⟨y, hy⟩)).1 : ↥T.puncturedCore) := hR _ _
      _ = f y := (hstep ⟨y, hy⟩).symm
  obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe c
  have hu : (⟨(x₀ : M), T.core_subset_puncturedCore x₀.2⟩ : ↥T.puncturedCore) ∈
      T.puncturedCoreComponent c :=
    T.mem_puncturedCoreComponent_of_mem_connectedComponents hx₀
  exact ⟨_, Set.Subset.antisymm (hpre.subset_connectedComponent hu)
    (hclopen.connectedComponent_subset hu)⟩

omit [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_of_simplyConnectedSpace
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    [LocallyConnectedSpace ↥T.core] [SimplyConnectedSpace ↥T.puncturedCore]
    (c : ConnectedComponents ↥T.core) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := by
  obtain ⟨u, hu⟩ := T.puncturedCoreComponent_eq_connectedComponent hsm c
  rw [hu, PreconnectedSpace.connectedComponent_eq_univ u]
  exact (Homeomorph.Set.univ ↥T.puncturedCore).toHomotopyEquiv.simplyConnectedSpace

omit [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_of_isEmpty_index
    [LocallyConnectedSpace ↥T.core] [IsEmpty T.Index] [SimplyConnectedSpace M]
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) :=
  @simplyConnectedSpace_puncturedCoreComponent_of_simplyConnectedSpace M _ _ _
    T hsm inferInstance
    ((simplyConnectedSpace_puncturedCore_iff_of_isEmpty T).mpr inferInstance) c

end Alignment

section CutChain

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

structure PuncturedCoreCutChain (c : ConnectedComponents ↥T.core) where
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

omit [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_of_cutChain
    {c : ConnectedComponents ↥T.core} (d : PuncturedCoreCutChain T c)
    (hbase : SimplyConnectedSpace ↥(d.W 0)) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := by
  rw [← d.terminal]
  exact DifferentialGeometry.Topology.VanKampen.simplyConnectedSpace_of_twoCover_chain
    d.W d.L d.R d.isOpen_L d.isOpen_R d.cover d.next hbase
    d.simplyConnected_overlap d.pathConnected_left d.pathConnected_right d.n

end CutChain

end TubeSystem

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

def HasPuncturedCoreCutChain : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      ∃ d : E.trace.tubes.PuncturedCoreCutChain (E.childCoreComponent c),
        SimplyConnectedSpace ↥(d.W 0)

theorem componentwisePuncturedCoreOfParent_of_hasPuncturedCoreCutChain
    (h : E.HasPuncturedCoreCutChain) : E.ComponentwisePuncturedCoreOfParent :=
  fun c hparent =>
    (h c hparent).elim fun d hbase =>
      E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_of_cutChain d hbase

theorem childCoreSimplyConnectedOfParent_of_hasPuncturedCoreCutChain
    (h : E.HasPuncturedCoreCutChain) : E.childCoreSimplyConnectedOfParent :=
  E.childCoreSimplyConnectedOfParent_of_componentwisePuncturedCoreOfParent
    (E.componentwisePuncturedCoreOfParent_of_hasPuncturedCoreCutChain h)

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCoreCapCoverFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegree
public import DifferentialGeometry.Topology.Algebra.Module.PrimitiveClass

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

theorem exists_linearMap_eq_one_of_homotopySection
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : C(Y, X)) (hs : (f.comp s).Homotopic (ContinuousMap.id Y))
    {a : integralSingularHomology 3 X} {b : integralSingularHomology 3 Y} {k : ℤ}
    (hmap : integralSingularHomologyMap 3 f a = k • b)
    (ha : Function.Bijective (fun z : ℤ => z • a))
    (hb : Function.Bijective (fun z : ℤ => z • b)) :
    ∃ φ : integralSingularHomology 3 Y →ₗ[ℤ] ℤ,
      φ (integralSingularHomologyMap 3 f a) = 1 := by
  have hcomp : (integralSingularHomologyMap 3 f).comp (integralSingularHomologyMap 3 s) =
      LinearMap.id := by
    rw [← integralSingularHomologyMap_comp 3 s f, integralSingularHomologyMap_homotopic 3 hs,
      integralSingularHomologyMap_id]
  have hsurj : Function.Surjective (integralSingularHomologyMap 3 f) := fun w =>
    ⟨integralSingularHomologyMap 3 s w, by
      have h := LinearMap.congr_fun hcomp w
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h⟩
  exact exists_linearMap_eq_one_of_surjective_of_bijective_zsmul _ hsurj hmap ha hb

theorem not_exists_linearMap_eq_one_integralSingularHomologyMap_const
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (y : Y)
    (a : integralSingularHomology 3 X) :
    ¬ ∃ φ : integralSingularHomology 3 Y →ₗ[ℤ] ℤ,
      φ (integralSingularHomologyMap 3 (ContinuousMap.const X y) a) = 1 := by
  rw [integralSingularHomologyMap_const 3 (by norm_num) y, LinearMap.zero_apply]
  exact fun h => not_exists_linearMap_eq_one_zero h

theorem exists_linearMap_eq_one_homotopySection_id_liftedSphereGenerator :
    ∃ φ : integralSingularHomology 3 (liftedHomotopySphere.{u} 2) →ₗ[ℤ] ℤ,
      φ (integralSingularHomologyMap 3 (ContinuousMap.id (liftedHomotopySphere.{u} 2))
        (integralLiftedSphereGenerator.{u} 2)) = 1 :=
  exists_linearMap_eq_one_of_homotopySection
    (X := liftedHomotopySphere.{u} 2) (Y := liftedHomotopySphere.{u} 2)
    (f := ContinuousMap.id _) (s := ContinuousMap.id _)
    (a := integralLiftedSphereGenerator.{u} 2) (b := integralLiftedSphereGenerator.{u} 2)
    (k := 1) (ContinuousMap.Homotopic.refl _)
    (by rw [integralSingularHomologyMap_id, LinearMap.id_apply, one_smul])
    ((isSphereHomologyGenerator_iff_bijective_zsmul 2 _).mp
      (integralLiftedSphereGenerator_isGenerator 2))
    ((isSphereHomologyGenerator_iff_bijective_zsmul 2 _).mp
      (integralLiftedSphereGenerator_isGenerator 2))

end DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

def CollapseCoreRetraction : Prop :=
  ∃ ρ : C(G.transition.ChildCarrier c, G.transition.ChildCore c),
    ((G.transition.childCoreInclusion c).comp ρ).Homotopic
      (ContinuousMap.id (G.transition.ChildCarrier c))

theorem collapseCoreRetraction_of_isEmpty_childCapBoundary
    [IsEmpty (G.transition.ChildCapBoundary c)] : G.CollapseCoreRetraction c := by
  let Φ := G.transition.childCoreHomeomorphOfIsEmptyChildCapBoundary c
  refine ⟨⟨⇑Φ.symm, Φ.symm.continuous⟩, ?_⟩
  have h : (G.transition.childCoreInclusion c).comp
      (⟨⇑Φ.symm, Φ.symm.continuous⟩ : C(G.transition.ChildCarrier c,
        G.transition.ChildCore c)) =
      ContinuousMap.id (G.transition.ChildCarrier c) := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    exact congrArg Subtype.val (Φ.apply_symm_apply y)
  simpa only [h] using ContinuousMap.Homotopic.refl (ContinuousMap.id (G.transition.ChildCarrier c))

namespace ComparisonSupport

variable {G c} (K : G.ComparisonSupport c)

def CollapseClassGenerator (a : Topology.IntegralHomology (G.Parent c).Carrier 3) : Prop :=
  ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
    φ (Topology.integralHomologyMap 3 K.canonicalWholeParentMap a) = 1

theorem collapseClassGenerator_of_coreRetraction
    (hρ : G.CollapseCoreRetraction c)
    {a : Topology.IntegralHomology (G.Parent c).Carrier 3}
    {b : Topology.IntegralHomology (G.Child c).Carrier 3} {k : ℤ}
    (hmap : Topology.integralHomologyMap 3 K.canonicalWholeParentMap a = k • b)
    (ha : Function.Bijective (fun z : ℤ => z • a))
    (hb : Function.Bijective (fun z : ℤ => z • b)) :
    K.CollapseClassGenerator a := by
  obtain ⟨ρ, hρ⟩ := hρ
  have hsec : (K.canonicalWholeParentMap.comp
      ((G.transition.childCoreIntoParent c).comp ρ)).Homotopic
      (ContinuousMap.id (G.transition.ChildCarrier c)) := by
    have hEq : K.canonicalWholeParentMap.comp ((G.transition.childCoreIntoParent c).comp ρ) =
        (G.transition.childCoreInclusion c).comp ρ := by
      apply ContinuousMap.ext
      intro y
      exact K.rfs_whole_parent_map_childCore (ρ y)
    rw [hEq]
    exact hρ
  exact DifferentialGeometry.Topology.exists_linearMap_eq_one_of_homotopySection
    K.canonicalWholeParentMap ((G.transition.childCoreIntoParent c).comp ρ) hsec hmap ha hb

theorem rfs_collapse_degree_of_localDistanceControl_and_coreRetraction
    (hlip : K.LocalTerminalDistanceControl K.canonicalWholeParentMap)
    (hρ : G.CollapseCoreRetraction c)
    {a : Topology.IntegralHomology (G.Parent c).Carrier 3}
    {b : Topology.IntegralHomology (G.Child c).Carrier 3} {k : ℤ}
    (hmap : Topology.integralHomologyMap 3 K.canonicalWholeParentMap a = k • b)
    (ha : Function.Bijective (fun z : ℤ => z • a))
    (hb : Function.Bijective (fun z : ℤ => z • b))
    (hk : 0 < k) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    Topology.integralHomologyMap 3 K.canonicalWholeParentMap a = b ∧
    Function.Surjective K.canonicalWholeParentMap :=
  K.rfs_collapse_degree_of_localTerminalDistanceControl_and_class_generator a b hlip hmap
    (K.collapseClassGenerator_of_coreRetraction hρ hmap ha hb) hk

end ComparisonSupport

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.exists_linearMap_eq_one_of_surjective_of_bijective_zsmul,
      ``DifferentialGeometry.Topology.exists_linearMap_eq_one_of_homotopySection,
      ``DifferentialGeometry.Topology.not_exists_linearMap_eq_one_integralSingularHomologyMap_const,
      ``DifferentialGeometry.Topology.exists_linearMap_eq_one_homotopySection_id_liftedSphereGenerator,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.CollapseCoreRetraction,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.collapseCoreRetraction_of_isEmpty_childCapBoundary,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport.CollapseClassGenerator,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport.collapseClassGenerator_of_coreRetraction,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport.rfs_collapse_degree_of_localDistanceControl_and_coreRetraction] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"

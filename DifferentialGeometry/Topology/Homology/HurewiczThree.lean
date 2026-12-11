module

public import DifferentialGeometry.Topology.Homology.HurewiczSphereCriterion
public import DifferentialGeometry.Topology.Homology.SimplexBoundarySphereGenerator
public import DifferentialGeometry.Topology.Homology.SphereHurewiczPrecomposition
public import DifferentialGeometry.Topology.Homology.TetrahedronSphereChain
public import DifferentialGeometry.Topology.Homology.TetrahedronSphereHomologyPairing
public import DifferentialGeometry.Topology.Homology.TetrahedronSphereIdentification
public import DifferentialGeometry.Topology.Homology.TetrahedronSpherePairing
public import DifferentialGeometry.Topology.Simplex.TetrahedronGenLoopRepresentation

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

section

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

def tetrahedronSphereFundamentalClass :
    integralSingularHomology 3 (liftedHomotopySphere.{u} 2) :=
  integralSingularHomologyMap 3
    (liftedHomotopySphereMap 2 Simplex.tetrahedronSphereCollapse)
      (simplexBoundarySphereClass.{u} 2)

theorem sphereHurewicz_integralSingularTetrahedronSphereClass
    (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)] (σ : integralSingularSimplex 3 X) :
    sphereHurewicz 2 x tetrahedronSphereFundamentalClass
      (integralSingularTetrahedronSphereClass x σ) =
        integralSingularCycleClass 2 X
          (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ)) := by
  rw [tetrahedronSphereFundamentalClass, sphereHurewicz_precompose,
    homotopyGroupSpherePrecompose_integralSingularTetrahedronSphereClass,
    sphereHurewicz_integralSingularConeThreeSphereClass]

end

section

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)
variable [Subsingleton (HomotopyGroup (Fin 2) X x)]

private def sphereHurewiczThreeLinearMap
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2)) :
    Additive (HomotopyGroup (Fin 3) X x) →ₗ[ℤ] integralSingularHomology 3 X where
  toFun a := sphereHurewicz 2 x c a.toMul
  map_add' a b := sphereHurewicz_three_mul x c a.toMul b.toMul
  map_smul' k a :=
    map_intCast_smul
      (AddMonoidHom.mk' (fun b : Additive (HomotopyGroup (Fin 3) X x) =>
        sphereHurewicz 2 x c b.toMul)
        (fun b d => sphereHurewicz_three_mul x c b.toMul d.toMul)) ℤ ℤ k a

private theorem sphereHurewicz_integralSingularTetrahedronSpherePairing
    (b : (integralSingularChains X).X 3) :
    sphereHurewicz 2 x tetrahedronSphereFundamentalClass
      (integralSingularTetrahedronSpherePairing x b).toMul =
        integralSingularCycleClass 2 X (integralSingularThreeCycleProjection x b) := by
  have heq : (sphereHurewiczThreeLinearMap x tetrahedronSphereFundamentalClass).comp
      (integralSingularTetrahedronSpherePairing x) =
        (integralSingularCycleClassLinearMap 2 X).comp
          (integralSingularThreeCycleProjection x) := by
    apply (integralSingularChainBasis 3 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply,
      integralSingularTetrahedronSpherePairing_simplex, integralSingularCycleClassLinearMap_apply]
    exact sphereHurewicz_integralSingularTetrahedronSphereClass x σ
  exact LinearMap.congr_fun heq b

theorem sphereHurewicz_integralSingularTetrahedronSphereHomologyPairing
    (y : integralSingularHomology 3 X) :
    sphereHurewicz 2 x tetrahedronSphereFundamentalClass
      (integralSingularTetrahedronSphereHomologyPairing x y).toMul = y := by
  obtain ⟨z, rfl⟩ := integralSingularCycleClass_surjective 2 X y
  rw [integralSingularTetrahedronSphereHomologyPairing_cycle,
    sphereHurewicz_integralSingularTetrahedronSpherePairing, integralSingularThreeCycleProjection_cycle]

end

theorem sphereHurewicz_tetrahedronGenLoop
    (g : C(Convexity.StdSimplex.coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ Simplex.boundary (Fin 4), g p = x) :
    sphereHurewicz 2 x tetrahedronSphereFundamentalClass
      (⟦Simplex.tetrahedronGenLoop g x hg⟧ : HomotopyGroup (Fin 3) X x) =
        integralSingularCycleClass 2 X (integralSingularTetrahedronCycle g x hg) := by
  let a : HomotopyGroup (Fin 3) X x := ⟦Simplex.tetrahedronGenLoop g x hg⟧
  have h := sphereHurewicz_precompose 2 x Simplex.tetrahedronSphereCollapse
    (simplexBoundarySphereClass.{u} 2) a
  change sphereHurewicz 2 x tetrahedronSphereFundamentalClass a = _ at h
  rw [h]
  have he := Simplex.tetrahedronSphereMap_class_eq_precompose g x hg
  change (homotopyGroupFreeSphereEquiv 2 x).symm
    (ZerothHomotopy.mk (Simplex.tetrahedronSphereMap g x hg)) =
      homotopyGroupSpherePrecompose 2 x Simplex.tetrahedronSphereCollapse a at he
  rw [← he]
  change freeSphereHomologyImage 2 (simplexBoundarySphereClass.{u} 2)
    ((homotopyGroupFreeSphereEquiv 2 x) ((homotopyGroupFreeSphereEquiv 2 x).symm
      (ZerothHomotopy.mk (Simplex.tetrahedronSphereMap g x hg)))) = _
  rw [Equiv.apply_symm_apply, tetrahedronSphereMap_simplexBoundarySphereClass]

theorem isSphereHomologyGenerator_tetrahedronSphereFundamentalClass :
    IsSphereHomologyGenerator 2 tetrahedronSphereFundamentalClass.{u} := by
  obtain ⟨e, he⟩ := Simplex.tetrahedronSphereCollapse_homotopyEquiv
  have h := isSphereHomologyGenerator_liftedHomotopySphereMap 2 e
    isSphereHomologyGenerator_simplexBoundarySphereClass_three
  simpa only [he, tetrahedronSphereFundamentalClass] using h

variable (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]

theorem integralSingularTetrahedronSphereHomologyPairing_sphereHurewicz
    (a : HomotopyGroup (Fin 3) X x) :
    integralSingularTetrahedronSphereHomologyPairing x
      (sphereHurewicz 2 x tetrahedronSphereFundamentalClass a) = Additive.ofMul a := by
  obtain ⟨g, hg, rfl⟩ := Simplex.exists_tetrahedronGenLoop_class_eq a
  rw [sphereHurewicz_tetrahedronGenLoop, integralSingularTetrahedronSphereHomologyPairing_cycle,
    integralSingularTetrahedronCycle_val, integralSingularTetrahedronSpherePairing_simplex]
  have hcomp :
      g.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ (Fin 4),
        (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin 4)).continuous⟩ =
        g.comp ⟨Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin 4),
          (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin 4)).continuous⟩ := by
    ext p
    rfl
  rw [hcomp, integralSingularTetrahedronSphereClass_eq_tetrahedronGenLoop_of_boundary]

theorem bijective_sphereHurewicz_tetrahedronSphereFundamentalClass :
    Function.Bijective (sphereHurewicz 2 x tetrahedronSphereFundamentalClass) := by
  constructor
  · intro a b h
    have h' := congrArg (integralSingularTetrahedronSphereHomologyPairing x) h
    rw [integralSingularTetrahedronSphereHomologyPairing_sphereHurewicz,
      integralSingularTetrahedronSphereHomologyPairing_sphereHurewicz] at h'
    exact h'
  · intro y
    exact ⟨(integralSingularTetrahedronSphereHomologyPairing x y).toMul,
      sphereHurewicz_integralSingularTetrahedronSphereHomologyPairing x y⟩

theorem bijective_sphereHurewicz_three
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Function.Bijective (sphereHurewicz 2 x c) := by
  apply (bijective_sphereHurewicz_iff_bijective_integralLiftedSphereGenerator 2 x c hc).mpr
  exact (bijective_sphereHurewicz_iff_bijective_integralLiftedSphereGenerator 2 x
    tetrahedronSphereFundamentalClass isSphereHomologyGenerator_tetrahedronSphereFundamentalClass).mp
      (bijective_sphereHurewicz_tetrahedronSphereFundamentalClass x)

end DifferentialGeometry.Topology

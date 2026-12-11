module

public import DifferentialGeometry.Topology.Homology.LocalHomologyGeneratorCriterion
public import DifferentialGeometry.Topology.Homology.SphereGeneratorCriterion
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import DifferentialGeometry.Topology.ThreeManifold.Homology

@[expose] public section

section LocalOrientationClassDegreeReduction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem euclideanStandardSimplexClass_generator_iff_exists_boundary_functional_eq_one :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass.{u}) ↔
      ∃ ψ : DifferentialGeometry.Topology.integralSingularHomology 2
          ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ :
            Set (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)) →ₗ[ℤ] ℤ,
        ψ DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u} = 1 := by
  constructor
  · intro h
    have hU : IsUnit
        ((DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2).trans
          (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
            (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1))
          DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u}) :=
      (DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).mp h
    obtain ⟨φ, -, hφ⟩ :=
      (DifferentialGeometry.Topology.ThreeManifold.isUnit_apply_iff_exists_surjective_functional
        ((DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2).trans
          (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
            (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1)))
        DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u}).mp hU
    exact ⟨φ, hφ⟩
  · rintro ⟨ψ, hψ⟩
    exact Topology.euclideanStandardSimplexClass_generator_of_boundaryClass_functional_eq_one ψ hψ

theorem euclideanStandardSimplexClass_generator_iff_puncturedBoundaryClass_generator :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass.{u}) ↔
      Function.Bijective (fun z : ℤ => z •
        DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u}) :=
  (DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).trans
    (DifferentialGeometry.Topology.ThreeManifold.isUnit_apply_iff_bijective_zsmul
      (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
        (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1))
      (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
        DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u}))

def euclideanStandardSimplexBoundarySphereClass :
    DifferentialGeometry.Topology.integralSingularHomology 2
      (DifferentialGeometry.Topology.liftedHomotopySphere.{u} 1) :=
  (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
      (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
    (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
      (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
      DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u})

theorem euclideanStandardSimplexClass_generator_iff_isSphereHomologyGenerator :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass.{u}) ↔
      DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 1
        euclideanStandardSimplexBoundarySphereClass.{u} := by
  rw [DifferentialGeometry.Topology.isSphereHomologyGenerator_iff_bijective_zsmul]
  have hdef : euclideanStandardSimplexBoundarySphereClass.{u} =
      (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
        (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
        (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u}) := rfl
  rw [hdef]
  exact (euclideanStandardSimplexClass_generator_iff_puncturedBoundaryClass_generator).trans
    (DifferentialGeometry.Topology.ThreeManifold.bijective_zsmul_iff_of_linearEquiv
      (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
        (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
      (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
        DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexBoundaryClass.{u})).symm

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

theorem exists_unique_fundamentalClass_iff_exists_and_injective_localization
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    (∃! z : Topology.IntegralHomology M 3, ∀ x : M,
        DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) ↔
      (∃ z : Topology.IntegralHomology M 3, ∀ x : M,
        DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) ∧
      Function.Injective (fun w : Topology.IntegralHomology M 3 =>
        fun x : M => DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 w) := by
  constructor
  · rintro ⟨z, hz, huniq⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    intro w w' hww
    have hdiff : ∀ x : M, DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 (w - w') = 0 := by
      intro x
      have hx : DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 w = DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 w' :=
        congrFun hww x
      rw [map_sub, hx, sub_self]
    have hzw : ∀ x : M,
        DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 (z + (w - w')) = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x := by
      intro x
      rw [map_add, hdiff x, add_zero, hz x]
    have h1 : z + (w - w') = z := huniq _ hzw
    have h0 : w - w' = 0 := by
      have h2 := congrArg (fun t : Topology.IntegralHomology M 3 => t - z) h1
      simpa using h2
    exact sub_eq_zero.mp h0
  · rintro ⟨⟨z, hz⟩, hinj⟩
    exact ⟨z, hz, fun z' hz' => hinj (funext fun x => by
      change DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z' = DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z
      rw [hz' x, hz x])⟩

theorem bijective_zsmul_of_forall_absoluteToRelative_eq_and_injective
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (z : Topology.IntegralHomology M 3)
    (hz : ∀ y : M, DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x))
    (hinj : Function.Injective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • z) := by
  constructor
  · intro a b hab
    apply hlocal.1
    have h := congrArg (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3) hab
    simpa only [map_zsmul, hz x] using h
  · intro w
    obtain ⟨k, hk⟩ := hlocal.2 (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 w)
    refine ⟨k, hinj ?_⟩
    rw [map_zsmul, hz x]
    exact hk

end DifferentialGeometry.Topology.ThreeManifold

end

end LocalOrientationClassDegreeReduction

section OrientationDegree

noncomputable section
open Bundle Manifold Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff Simplicial
namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Manifold.Background
universe u
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N]

private theorem orientation_map_comp_native
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℝ A] [Module ℝ B] [Module ℝ C]
    (a : A ≃ₗ[ℝ] B) (b : B ≃ₗ[ℝ] C) (o : Orientation ℝ A (Fin 3)) :
    Orientation.map (Fin 3) b (Orientation.map (Fin 3) a o) =
      Orientation.map (Fin 3) (a.trans b) o := by
  induction o using Quotient.inductionOn with
  | h o => rfl

theorem orientedChartSimplex_map
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e)
    (x : M) (S : OrientedChartSimplex oM x) :
    ∃ S' : OrientedChartSimplex oN (e x), S'.simplex = (⟨e, e.continuous⟩ : C(M, N)).comp S.simplex := by
  let chart : OpenPartialHomeomorph N DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
    e.symm.toHomeomorph.toOpenPartialHomeomorph.trans S.chart
  have hchart : MDifferentiableAt ThreeModel ThreeModel chart (e x) := by
    have h := S.differentiableAt.comp_of_eq (e x)
      (e.symm.contMDiff.contMDiffAt.mdifferentiableAt (by decide)) (e.symm_apply_apply x)
    exact h
  obtain ⟨hebij, hepositive⟩ := he.2 x
  have hcomp : mfderiv ThreeModel ThreeModel S.chart x =
      (mfderiv ThreeModel ThreeModel chart (e x)).comp
        (mfderiv ThreeModel ThreeModel e x) := by
    have h := mfderiv_comp x hchart
      (e.contMDiff.contMDiffAt.mdifferentiableAt (by decide))
    have hfun : (fun z : M => chart (e z)) = S.chart := by
      funext z
      change S.chart (e.symm (e z)) = S.chart z
      rw [e.symm_apply_apply]
    change mfderiv ThreeModel ThreeModel (fun z : M => chart (e z)) x = _ at h
    rw [hfun] at h
    exact h
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel chart (e x)) := by
    apply (Function.Bijective.of_comp_iff _ hebij).mp
    change Function.Bijective ((mfderiv ThreeModel ThreeModel chart (e x)).comp
      (mfderiv ThreeModel ThreeModel e x))
    rw [← hcomp]
    exact S.derivative_bijective
  have hpositive : Orientation.map (Fin 3)
      (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart (e x)).toLinearMap hbij)
        (oN.orientation (e x)) = standardThreeOrientation := by
    unfold PreservesTangentOrientationAt at hepositive
    have hlinear :
        (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e x).toLinearMap hebij).trans
          (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart (e x)).toLinearMap hbij) =
        LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel S.chart x).toLinearMap
          S.derivative_bijective := by
      ext v
      exact (DFunLike.congr_fun hcomp v).symm
    let a := LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e x).toLinearMap hebij
    let b := LinearEquiv.ofBijective
      (mfderiv ThreeModel ThreeModel chart (e x)).toLinearMap hbij
    exact (congrArg (Orientation.map (Fin 3) b) hepositive.symm).trans
      ((orientation_map_comp_native a b (oM.orientation x)).trans
        ((congrArg (fun f => Orientation.map (Fin 3) f (oM.orientation x)) hlinear).trans
          S.positive))
  let S' : OrientedChartSimplex oN (e x) :=
    { chart := chart
      center_mem := by
        change e x ∈ Set.univ ∩ (fun y => e.symm y) ⁻¹' S.chart.source
        refine ⟨Set.mem_univ _, ?_⟩
        change e.symm (e x) ∈ S.chart.source
        simpa only [e.symm_apply_apply] using S.center_mem
      differentiableAt := hchart
      derivative_bijective := hbij
      positive := hpositive
      radius := S.radius
      radius_pos := S.radius_pos
      simplex_inside := by
        intro q
        change S.chart (e.symm (e x)) + S.radius • positiveTetrahedron q ∈
          S.chart.target ∩ S.chart.symm ⁻¹' Set.univ
        exact ⟨by simpa only [e.symm_apply_apply] using S.simplex_inside q, Set.mem_univ _⟩ }
  refine ⟨S', ?_⟩
  ext q
  change e (S.chart.symm (S.chart (e.symm (e x)) + S.radius • positiveTetrahedron q)) =
    e (S.chart.symm (S.chart x + S.radius • positiveTetrahedron q))
  rw [e.symm_apply_apply]

omit [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N] in
private theorem degree_simplex_chain_map (f : C(M, N)) {n : ℕ}
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), M)) :
    Topology.singularSimplexChain s ≫ (Topology.integralChainsFunctor.map (TopCat.ofHom f)).f n =
      Topology.singularSimplexChain (f.comp s) := by
  exact SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of M))
    (TopCat.toSSet.obj (TopCat.of N)) (TopCat.toSSet.map (TopCat.ofHom f))
    Homology.integerCoefficients ((TopCat.toSSetObjEquiv (TopCat.of M) (.op ⦋n⦌)).symm s)

omit [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N] in
theorem diffeomorph_punctured_mapsTo (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (x : M) :
    Set.MapsTo e ({x}ᶜ) ({e x}ᶜ) := by
  intro z hz
  exact fun h => hz (e.injective h)

private theorem local_simplex_chain_natural
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (x : M)
    (S : OrientedChartSimplex oM x) (S' : OrientedChartSimplex oN (e x))
    (hS : S'.simplex = (⟨e, e.continuous⟩ : C(M, N)).comp S.simplex) :
    S.relativeChain ≫ (relativeIntegralChainMap ⟨e, e.continuous⟩ ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x)).f 3 = S'.relativeChain := by
  let F := Topology.integralChainsFunctor.map (TopCat.ofHom (⟨e, e.continuous⟩ : C(M, N)))
  let G := relativeIntegralChainMap (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
    (diffeomorph_punctured_mapsTo e x)
  have hc : cokernel.π (subspaceChainInclusion M ({x}ᶜ)) ≫ G =
      F ≫ cokernel.π (subspaceChainInclusion N ({e x}ᶜ)) := cokernel.π_desc _ _ _
  have hc3 := congrArg (fun k => k.f 3) hc
  change (cokernel.π (subspaceChainInclusion M ({x}ᶜ))).f 3 ≫ G.f 3 =
    F.f 3 ≫ (cokernel.π (subspaceChainInclusion N ({e x}ᶜ))).f 3 at hc3
  unfold OrientedChartSimplex.relativeChain
  rw [Category.assoc, hc3, ← Category.assoc]
  change (Topology.singularSimplexChain S.simplex ≫
    (Topology.integralChainsFunctor.map (TopCat.ofHom (⟨e, e.continuous⟩ : C(M, N)))).f 3) ≫ _ = _
  rw [degree_simplex_chain_map, ← hS]

private theorem local_simplex_class_natural
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (x : M)
    (S : OrientedChartSimplex oM x) (S' : OrientedChartSimplex oN (e x))
    (hS : S'.simplex = (⟨e, e.continuous⟩ : C(M, N)).comp S.simplex) :
    relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x) S.localClass = S'.localClass := by
  let F := relativeIntegralChainMap (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
    (diffeomorph_punctured_mapsTo e x)
  have hc :
      (RelativeIntegralChains M ({x}ᶜ)).liftCycles S.relativeChain 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) S.relativeChain_boundary ≫
        (RelativeIntegralChains M ({x}ᶜ)).homologyπ 3 ≫ HomologicalComplex.homologyMap F 3 =
      (RelativeIntegralChains N ({e x}ᶜ)).liftCycles S'.relativeChain 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) S'.relativeChain_boundary ≫
        (RelativeIntegralChains N ({e x}ᶜ)).homologyπ 3 := by
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    apply congrArg (fun k : Homology.integerCoefficients ⟶ (RelativeIntegralChains N ({e x}ᶜ)).cycles 3 =>
      k ≫ (RelativeIntegralChains N ({e x}ᶜ)).homologyπ 3)
    apply (cancel_mono ((RelativeIntegralChains N ({e x}ᶜ)).iCycles 3)).1
    simp only [HomologicalComplex.liftCycles_i]
    exact local_simplex_chain_natural oM oN e x S S' hS
  exact congrArg (fun k : Homology.integerCoefficients ⟶ LocalIntegralHomology N (e x) 3 => k (ULift.up 1)) hc

theorem localOrientationClass_natural_diffeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e) (x : M) :
    relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x) (localOrientationClass oM x) =
      localOrientationClass oN (e x) := by
  obtain ⟨S⟩ := exists_orientedChartSimplex oM x
  obtain ⟨S', hS⟩ := orientedChartSimplex_map oM oN e he x S
  rw [← localOrientationClass_spec oM x S, ← localOrientationClass_spec oN (e x) S']
  exact local_simplex_class_natural oM oN e x S S' hS

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

theorem fundamentalClass_natural_diffeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e) :
    Topology.integralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) (Topology.ThreeManifold.fundamentalClass oM) =
      Topology.ThreeManifold.fundamentalClass oN := by
  apply (Topology.ThreeManifold.exists_unique_fundamentalClass oN).unique
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hc := absoluteToRelative_naturality 3 (⟨e, e.continuous⟩ : C(M, N))
      ({x}ᶜ) ({e x}ᶜ) (diffeomorph_punctured_mapsTo e x)
    have hv := congrArg (fun k : Topology.IntegralHomology M 3 ⟶ LocalIntegralHomology N (e x) 3 =>
      k (Topology.ThreeManifold.fundamentalClass oM)) hc
    have hn := localOrientationClass_natural_diffeomorph oM oN e he x
    change relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x)
      (absoluteToRelative M ({x}ᶜ) 3 (Topology.ThreeManifold.fundamentalClass oM)) = _ at hv
    rw [Topology.ThreeManifold.fundamentalClass_local] at hv
    exact hv.symm.trans hn
  · exact Topology.ThreeManifold.fundamentalClass_local oN

variable [ConnectedSpace M] [ConnectedSpace N]

omit [ConnectedSpace M] in
theorem orientedDegree_diffeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e) :
    Topology.ThreeManifold.orientedDegree oM oN (⟨e, e.continuous⟩ : C(M, N)) = 1 := by
  apply (Topology.ThreeManifold.orientedDegree_eq_iff oM oN (⟨e, e.continuous⟩ : C(M, N)) 1).mpr
  simpa only [one_smul] using fundamentalClass_natural_diffeomorph oM oN e he

omit [ConnectedSpace M] in
theorem integralHomologyMap_fundamentalClass_eq_iff_orientedDegree_eq_one
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N) (f : C(M, N)) :
    Topology.integralHomologyMap 3 f (Topology.ThreeManifold.fundamentalClass oM) = Topology.ThreeManifold.fundamentalClass oN ↔
      Topology.ThreeManifold.orientedDegree oM oN f = 1 := by
  rw [Topology.ThreeManifold.orientedDegree_eq_iff, one_smul]

end DifferentialGeometry.Topology.ThreeManifold

end

end OrientationDegree

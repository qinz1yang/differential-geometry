module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Topology.SphereSeparation.AlexanderDuality
public import DifferentialGeometry.Topology.Homology.Relative

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits
open Simplicial
open scoped Manifold ContDiff Topology Simplicial

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable abbrev integerSingularChainComplex (X : TopCat) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj X)

noncomputable def integerSingularChainMap {X Y : TopCat} (f : X ⟶ Y) :
    integerSingularChainComplex X ⟶ integerSingularChainComplex Y :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map f

@[simp]
theorem integerSingularChainMap_comp {X Y Z : TopCat}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    integerSingularChainMap (f ≫ g) =
      integerSingularChainMap f ≫ integerSingularChainMap g :=
  Functor.map_comp _ f g

noncomputable abbrev relativeSingularChainComplex {A X : TopCat} (i : A ⟶ X) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel (integerSingularChainMap i)

noncomputable abbrev relativeSingularHomology {A X : TopCat} (i : A ⟶ X)
    (n : ℕ) : ModuleCat ℤ :=
  (relativeSingularChainComplex i).homology n

noncomputable abbrev relativeSingularChainProjection {A X : TopCat} (i : A ⟶ X) :
    integerSingularChainComplex X ⟶ relativeSingularChainComplex i :=
  cokernel.π (integerSingularChainMap i)

@[reassoc]
theorem integerSingularChainMap_comp_relativeProjection
    {A X : TopCat} (i : A ⟶ X) :
    integerSingularChainMap i ≫ relativeSingularChainProjection i = 0 :=
  cokernel.condition (integerSingularChainMap i)

noncomputable def relativeSingularChainMap
    {A X B Y : TopCat} (i : A ⟶ X) (j : B ⟶ Y)
    (fA : A ⟶ B) (fX : X ⟶ Y) (h : i ≫ fX = fA ≫ j) :
    relativeSingularChainComplex i ⟶ relativeSingularChainComplex j :=
  cokernel.map
    (integerSingularChainMap i) (integerSingularChainMap j)
    (integerSingularChainMap fA) (integerSingularChainMap fX) (by
      rw [← integerSingularChainMap_comp, h, integerSingularChainMap_comp])

@[reassoc (attr := simp)]
theorem relativeSingularChainProjection_naturality
    {A X B Y : TopCat} (i : A ⟶ X) (j : B ⟶ Y)
    (fA : A ⟶ B) (fX : X ⟶ Y) (h : i ≫ fX = fA ≫ j) :
    relativeSingularChainProjection i ≫
        relativeSingularChainMap i j fA fX h =
      integerSingularChainMap fX ≫ relativeSingularChainProjection j := by
  simp [relativeSingularChainMap]

def topologicalSubspaceInclusion
    {X : Type} [TopologicalSpace X] (A : Set X) :
    TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

noncomputable abbrev relativeSingularHomologyOfSubspace
    {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) : ModuleCat ℤ :=
  relativeSingularHomology (topologicalSubspaceInclusion A) n

def topologicalSubspaceMap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y)
    (h : ∀ x ∈ A, f x ∈ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom
    ⟨fun x ↦ ⟨f x, h x x.2⟩,
      continuous_induced_rng.2 (f.continuous.comp continuous_subtype_val)⟩

@[reassoc]
theorem topologicalSubspaceMap_comm
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y)
    (h : ∀ x ∈ A, f x ∈ B) :
    topologicalSubspaceInclusion A ≫ TopCat.ofHom f =
      topologicalSubspaceMap f A B h ≫ topologicalSubspaceInclusion B := by
  rfl

noncomputable def relativeSingularChainMapOfSubspaces
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y)
    (h : ∀ x ∈ A, f x ∈ B) :
    relativeSingularChainComplex (topologicalSubspaceInclusion A) ⟶
      relativeSingularChainComplex (topologicalSubspaceInclusion B) :=
  relativeSingularChainMap
    (topologicalSubspaceInclusion A) (topologicalSubspaceInclusion B)
    (topologicalSubspaceMap f A B h) (TopCat.ofHom f)
    (topologicalSubspaceMap_comm f A B h)

noncomputable def relativeSingularHomologyMapOfSubspaces
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y)
    (h : ∀ x ∈ A, f x ∈ B) (n : ℕ) :
    relativeSingularHomologyOfSubspace A n ⟶
      relativeSingularHomologyOfSubspace B n :=
  HomologicalComplex.homologyMap
    (relativeSingularChainMapOfSubspaces f A B h) n

def subspaceOutside
    {X : Type} (A U : Set X) : Set (Uᶜ : Set X) :=
  {x | x.1 ∈ A}

def subspaceOutsideHomeomorphDiff
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    subspaceOutside A U ≃ₜ (A \ U : Set X) where
  toFun x := ⟨x.1.1, x.2, x.1.2⟩
  invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def excisionRelativeSingularChainMap
    {X : Type} [TopologicalSpace X] (A U : Set X) :
    relativeSingularChainComplex
        (topologicalSubspaceInclusion (subspaceOutside A U)) ⟶
      relativeSingularChainComplex (topologicalSubspaceInclusion A) :=
    relativeSingularChainMapOfSubspaces
    ⟨(Subtype.val : (Uᶜ : Set X) → X), continuous_subtype_val⟩
    (subspaceOutside A U) A (fun _ hx ↦ hx)

noncomputable def excisionRelativeSingularHomologyMap
    {X : Type} [TopologicalSpace X] (A U : Set X) (n : ℕ) :
    relativeSingularHomologyOfSubspace (subspaceOutside A U) n ⟶
      relativeSingularHomologyOfSubspace A n :=
  HomologicalComplex.homologyMap (excisionRelativeSingularChainMap A U) n

def SingularExcisionFor
    {X : Type} [TopologicalSpace X] (A U : Set X) : Prop :=
  closure U ⊆ interior A →
    ∀ n : ℕ, IsIso (excisionRelativeSingularHomologyMap A U n)

def excisionCoverNear
    {X : Type} [TopologicalSpace X] (A : Set X) : Set X :=
  interior A

def excisionCoverFar
    {X : Type} [TopologicalSpace X] (U : Set X) : Set X :=
  (closure U)ᶜ

abbrev TopologicalSingularSimplex
    (X : Type) [TopologicalSpace X] (n : ℕ) :=
  C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)

def SingularSimplexSmallFor
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (V W : Set X) (s : TopologicalSingularSimplex X n) : Prop :=
  Set.range s ⊆ V ∨ Set.range s ⊆ W

def singularSimplexExcisionPullbackCover
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (A U : Set X) (s : TopologicalSingularSimplex X n) :
    Set (Set (Convexity.StdSimplex ℝ (Fin (n + 1)))) :=
  {s ⁻¹' excisionCoverNear A, s ⁻¹' excisionCoverFar U}

def topologicalSingularSimplexLift
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (s : TopologicalSingularSimplex X n) (A : Set X)
    (h : Set.range s ⊆ A) : TopologicalSingularSimplex A n :=
  ⟨fun x ↦ ⟨s x, h ⟨x, rfl⟩⟩, by fun_prop⟩

noncomputable def smallSingularSubcomplex
    (X : TopCat) (V W : Set X) : (TopCat.toSSet.obj X).Subcomplex :=
  SSet.Subcomplex.range
      (TopCat.toSSet.map (topologicalSubspaceInclusion V)) ⊔
    SSet.Subcomplex.range
      (TopCat.toSSet.map (topologicalSubspaceInclusion W))

noncomputable abbrev smallSingularChainComplex
    (X : TopCat) (V W : Set X) : ChainComplex (ModuleCat ℤ) ℕ :=
  (smallSingularSubcomplex X V W : SSet).chainComplex
    (ModuleCat.of ℤ ℤ)

noncomputable def smallSingularChainInclusion
    (X : TopCat) (V W : Set X) :
    smallSingularChainComplex X V W ⟶ integerSingularChainComplex X :=
  SSet.chainComplexMap (smallSingularSubcomplex X V W).ι
    (ModuleCat.of ℤ ℤ)

def SmallChainsSubdivisionFor
    (X : TopCat) (V W : Set X) : Prop :=
  IsOpen V ∧ IsOpen W ∧ V ∪ W = Set.univ ∧
    ∀ n : ℕ, IsIso (HomologicalComplex.homologyMap
      (smallSingularChainInclusion X V W) n)

def complEmptyHomeomorph
    (X : Type) [TopologicalSpace X] :
    ((∅ : Set X)ᶜ : Set X) ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by fun_prop

def subspaceOutsideEmptyHomeomorph
    {X : Type} [TopologicalSpace X] (A : Set X) :
    subspaceOutside A (∅ : Set X) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, by simp⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable abbrev relativeSingularChainSequenceOfMap
    {A X : TopCat} (i : A ⟶ X) :
    ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (integerSingularChainMap i)
    (relativeSingularChainProjection i)
    (integerSingularChainMap_comp_relativeProjection i)

noncomputable abbrev relativeSingularChainSequence
    {X : Type} [TopologicalSpace X] (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  relativeSingularChainSequenceOfMap (topologicalSubspaceInclusion A)

theorem relativeSingularChainSequence_shortExact
    {X : Type} [TopologicalSpace X] (A : Set X) :
    (relativeSingularChainSequence A).ShortExact := by
  change (DifferentialGeometry.Homology.relativeShortComplex (TopCat.of X) A
    (ModuleCat.of ℤ ℤ)).ShortExact
  exact DifferentialGeometry.Homology.relativeShortExact (TopCat.of X) A (ModuleCat.of ℤ ℤ)

noncomputable def relativeSingularChainSequenceMap
    {A X B Y : TopCat} (i : A ⟶ X) (j : B ⟶ Y)
    (fA : A ⟶ B) (fX : X ⟶ Y) (h : i ≫ fX = fA ≫ j) :
    relativeSingularChainSequenceOfMap i ⟶
      relativeSingularChainSequenceOfMap j where
  τ₁ := integerSingularChainMap fA
  τ₂ := integerSingularChainMap fX
  τ₃ := relativeSingularChainMap i j fA fX h
  comm₁₂ := by
    change integerSingularChainMap fA ≫ integerSingularChainMap j =
      integerSingularChainMap i ≫ integerSingularChainMap fX
    rw [← integerSingularChainMap_comp, ← integerSingularChainMap_comp, h]
  comm₂₃ := by
    exact (relativeSingularChainProjection_naturality i j fA fX h).symm

noncomputable abbrev cokernelChainSequence
    {A X : ChainComplex (ModuleCat ℤ) ℕ} (i : A ⟶ X) :
    ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk i (cokernel.π i) (cokernel.condition i)

noncomputable def cokernelChainSequenceMap
    {A X B Y : ChainComplex (ModuleCat ℤ) ℕ}
    (i : A ⟶ X) (j : B ⟶ Y)
    (fA : A ⟶ B) (fX : X ⟶ Y) (h : i ≫ fX = fA ≫ j) :
    cokernelChainSequence i ⟶ cokernelChainSequence j where
  τ₁ := fA
  τ₂ := fX
  τ₃ := cokernel.map i j fA fX h
  comm₁₂ := h.symm
  comm₂₃ := by simp

noncomputable abbrev integerSingularHomology (X : TopCat) (n : ℕ) :
    ModuleCat ℤ :=
  (integerSingularChainComplex X).homology n

noncomputable def subspaceSingularHomologyMap
    {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    integerSingularHomology (TopCat.of A) n ⟶
      integerSingularHomology (TopCat.of X) n :=
  HomologicalComplex.homologyMap
    (integerSingularChainMap (topologicalSubspaceInclusion A)) n

noncomputable def absoluteToRelativeSingularHomology
    {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    integerSingularHomology (TopCat.of X) n ⟶
      relativeSingularHomologyOfSubspace A n :=
  HomologicalComplex.homologyMap
    (relativeSingularChainProjection (topologicalSubspaceInclusion A)) n

noncomputable def relativeSingularBoundary
    {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relativeSingularHomologyOfSubspace A (n + 1) ⟶
      integerSingularHomology (TopCat.of A) n :=
  (relativeSingularChainSequence_shortExact A).δ (n + 1) n (by simp)

def zerothHomotopyMapOfContinuousMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x ↦ ZerothHomotopy.mk (f x)) fun {_ _} p ↦
    ZerothHomotopy.sound (p.map f.continuous)

@[simp]
theorem zerothHomotopyMapOfContinuousMap_mk
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    zerothHomotopyMapOfContinuousMap f (ZerothHomotopy.mk x) =
      ZerothHomotopy.mk (f x) :=
  rfl

noncomputable def zerothHomotopyEquivOfHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := zerothHomotopyMapOfContinuousMap ⟨h, h.continuous⟩
  invFun := zerothHomotopyMapOfContinuousMap ⟨h.symm, h.symm.continuous⟩
  left_inv q := by
    induction q using ZerothHomotopy.rec with
    | mk x => simp
  right_inv q := by
    induction q using ZerothHomotopy.rec with
    | mk y => simp

noncomputable def reducedSingularH0IsoOfHomeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) :
    reducedSingularH0 (TopCat.of X) ≅ reducedSingularH0 (TopCat.of Y) :=
  reducedSingularH0IsoAugmentedFinsuppKernel (TopCat.of X) ≪≫
    (augmentationKernelCongr
      (zerothHomotopyEquivOfHomeomorph h)).toModuleIso ≪≫
    (reducedSingularH0IsoAugmentedFinsuppKernel (TopCat.of Y)).symm

noncomputable def euclideanComplementHomeomorphCompactifiedComplement
    (e : SphereTwo → EuclideanThree) :
    ((Set.range e)ᶜ : Set EuclideanThree) ≃ₜ
      ((alexanderDualityCompactum e)ᶜ : Set (OnePoint EuclideanThree)) := by
  let f : ((Set.range e)ᶜ : Set EuclideanThree) → OnePoint EuclideanThree :=
    fun x ↦ (x.1 : OnePoint EuclideanThree)
  have hf : Topology.IsEmbedding f :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hrange :
      Set.range f =
        ((alexanderDualityCompactum e)ᶜ : Set (OnePoint EuclideanThree)) := by
    rw [compl_alexanderDualityCompactum]
    ext y
    simp [f]
  exact hf.toHomeomorph.trans (Homeomorph.setCongr hrange)

noncomputable def euclideanComplementReducedH0IsoCompactifiedComplement
    (e : SphereTwo → EuclideanThree) :
    reducedSingularH0
        (TopCat.of ((Set.range e)ᶜ : Set EuclideanThree)) ≅
      reducedSingularH0
        (TopCat.of
          ((alexanderDualityCompactum e)ᶜ : Set (OnePoint EuclideanThree))) :=
  reducedSingularH0IsoOfHomeomorph
    (euclideanComplementHomeomorphCompactifiedComplement e)

def SpecializedAlexanderDuality
    (e : SphereTwo → EuclideanThree) : Prop :=
  Nonempty
    (reducedSingularH0
        (TopCat.of ((Set.range e)ᶜ : Set EuclideanThree)) ≅
      singularCohomology (TopCat.of (alexanderDualityCompactum e)) 2)

def CompactifiedSpecializedAlexanderDuality
    (e : SphereTwo → EuclideanThree) : Prop :=
  Nonempty
    (reducedSingularH0
        (TopCat.of
          ((alexanderDualityCompactum e)ᶜ : Set (OnePoint EuclideanThree))) ≅
      singularCohomology (TopCat.of (alexanderDualityCompactum e)) 2)

def SphereTwoSumPUnitH2IsInt : Prop :=
  Nonempty
    (singularCohomology (TopCat.of (SphereTwo ⊕ PUnit)) 2 ≅
      ModuleCat.of ℤ ℤ)

noncomputable def specializedAlexanderDualityIsoOfComponentCount
    (e : SphereTwo → EuclideanThree)
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanThree)) ∞ e)
    (hcomponents :
      ConnectedComponents ((Set.range e)ᶜ : Set EuclideanThree) ≃ Fin 2)
    (hsphere :
      singularCohomology (TopCat.of (SphereTwo ⊕ PUnit)) 2 ≅
        ModuleCat.of ℤ ℤ) :
    reducedSingularH0
        (TopCat.of ((Set.range e)ᶜ : Set EuclideanThree)) ≅
      singularCohomology (TopCat.of (alexanderDualityCompactum e)) 2 := by
  let X := ((Set.range e)ᶜ : Set EuclideanThree)
  let _ : LocallyPathConnectedSpace X :=
    (isCompact_range he.contMDiff.continuous).isClosed.isOpen_compl.locallyPathConnectedSpace
  exact
    reducedSingularH0IsoIntOfZerothHomotopyEquiv (TopCat.of X)
        (connectedComponentsEquivZerothHomotopy.symm.trans hcomponents) ≪≫
      hsphere.symm ≪≫
      (alexanderDualityCompactumCohomologyIsoSphereTwoSumPUnit e he).symm

end DifferentialGeometry.Topology.SphereSeparation

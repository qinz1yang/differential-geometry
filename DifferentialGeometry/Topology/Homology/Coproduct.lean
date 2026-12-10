module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Homotopy.Contractible
public import DifferentialGeometry.Topology.Category.TopCat.SingularCoproduct
public import DifferentialGeometry.Topology.SimplicialSet.ChainColimits

@[expose] public section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace DifferentialGeometry.Homology
universe u
variable {ι : Type u} (X : ι → TopCat.{u}) {k : Type u} [Ring k] (R : ModuleCat.{u} k)

def singularChainSigmaCofan : Cofan (fun i => ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj (X i)) :=
  Cofan.mk (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj (TopCat.of (Σ i, X i)))
    (fun i => ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (TopCat.sigmaι X i))

def singularChainSigmaCofanIsColimit : IsColimit (singularChainSigmaCofan X R) :=
  (Cofan.isColimitMapCoconeEquiv ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R)
    _ (DifferentialGeometry.Topology.Category.TopCat.singularSigmaCofan X))
    (isColimitOfPreserves _ (DifferentialGeometry.Topology.Category.TopCat.singularSigmaCofanIsColimit X))

def singularHomologySigmaCofan (n : ℕ) : Cofan (fun i =>
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (X i))) :=
  Cofan.mk (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of (Σ i, X i)))
    (fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map (TopCat.sigmaι X i))

def singularHomologySigmaCofanIsColimit [Finite ι] (n : ℕ) : IsColimit (singularHomologySigmaCofan X R n) :=
  (Cofan.isColimitMapCoconeEquiv (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n)
    _ (singularChainSigmaCofan X R)) (isColimitOfPreserves _ (singularChainSigmaCofanIsColimit X R))

def singularHomologySigmaIso [Finite ι] (n : ℕ) :
    (∐ fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (X i)) ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of (Σ i, X i)) :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (singularHomologySigmaCofanIsColimit X R n)

@[reassoc (attr := simp)]
theorem singularHomologySigmaIso_ι_hom [Finite ι] (n : ℕ) (i : ι) :
    Sigma.ι (fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (X i)) i ≫
      (singularHomologySigmaIso X R n).hom =
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map (TopCat.sigmaι X i) :=
  (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom (singularHomologySigmaCofanIsColimit X R n) ⟨i⟩

end DifferentialGeometry.Homology

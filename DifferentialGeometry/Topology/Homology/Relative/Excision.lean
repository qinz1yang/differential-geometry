import DifferentialGeometry.Topology.Homology.Algebra.CokernelQuasiIso
import DifferentialGeometry.Topology.Homology.Relative.Map
import DifferentialGeometry.Topology.Homology.SmallChains.QuasiIso
import DifferentialGeometry.Topology.Homology.SmallChains.Union
import Mathlib.Algebra.Homology.QuasiIso
import DifferentialGeometry.Topology.Homology.Excision

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s t : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)

private def nestedIntersectionHomeomorph : {x : s // (x : X) ∈ t} ≃ₜ (s ∩ t : Set X) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem quasiIso_relativeChainMap_of_openCover (hs : IsOpen s) (ht : IsOpen t)
    (hcover : s ∪ t = Set.univ) :
    QuasiIso (relativeChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx)) := by
  apply quasiIso_relativeChainMap_of_interior_cover (X := X) (s := s) (t := t) (R := R)
  rwa [hs.interior_eq, ht.interior_eq]

def relativeExcisionIso (hs : IsOpen s) (ht : IsOpen t)
    (hcover : s ∪ t = Set.univ) (n : ℕ) :
    relativeHomology (TopCat.of s) {x : s | (x : X) ∈ t} R n ≅
      relativeHomology X t R n := by
  letI := quasiIso_relativeChainMap_of_openCover X s t R hs ht hcover
  exact isoOfQuasiIsoAt (relativeChainMap R
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
    (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx)) n

@[simp]
theorem relativeExcisionIso_hom (hs : IsOpen s) (ht : IsOpen t)
    (hcover : s ∪ t = Set.univ) (n : ℕ) :
    (relativeExcisionIso X s t R hs ht hcover n).hom =
      relativeHomologyMap R
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
        (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx) n := rfl

end DifferentialGeometry.Homology

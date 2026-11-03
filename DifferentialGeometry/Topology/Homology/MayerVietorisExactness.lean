module

public import DifferentialGeometry.Topology.Homology.MayerVietoris

@[expose] public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial
noncomputable section
universe u
namespace DifferentialGeometry.Homology

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  (X : TopCat.{u}) (s t : Set X)

theorem singularMayerVietoris_exact_sum
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    Function.Exact (singularMayerVietorisDifferenceMap R X s t n)
      (singularMayerVietorisSumMap R X s t n) :=
  (singularMayerVietoris_exact R X s t hs ht hcover n).1

theorem singularMayerVietoris_exact_connecting
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    Function.Exact (singularMayerVietorisSumMap R X s t (n + 1))
      (singularMayerVietorisConnectingMap R X s t hs ht hcover n) :=
  (singularMayerVietoris_exact R X s t hs ht hcover n).2.1

theorem singularMayerVietoris_exact_difference
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    Function.Exact (singularMayerVietorisConnectingMap R X s t hs ht hcover n)
      (singularMayerVietorisDifferenceMap R X s t n) :=
  (singularMayerVietoris_exact R X s t hs ht hcover n).2.2

end DifferentialGeometry.Homology

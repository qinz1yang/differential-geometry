module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Endomorphism

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.Topology.Homology.Algebra.HomologicalComplex
variable {k : Type u} [Ring k] {ι : Type*} {c : ComplexShape ι}
  (K : _root_.HomologicalComplex (ModuleCat.{v} k) c) (B : End K)

theorem homologyMap_pow_eq_id (H : Homotopy B.asHom (𝟙 K)) (N : ℕ) (n : ι) :
    _root_.HomologicalComplex.homologyMap (B ^ N).asHom n = 𝟙 _ := by
  have hB : _root_.HomologicalComplex.homologyMap B.asHom n = 𝟙 _ :=
    (H.homologyMap_eq n).trans (_root_.HomologicalComplex.homologyMap_id K n)
  induction N with
  | zero => exact _root_.HomologicalComplex.homologyMap_id K n
  | succ N hN =>
    rw [pow_succ, End.mul_asHom, _root_.HomologicalComplex.homologyMap_comp, hN, hB,
      Category.id_comp]

theorem isZero_homology_of_locallyNilpotent (H : Homotopy B.asHom (𝟙 K))
    (hnil : ∀ n : ι, ∀ x : K.X n, ∃ N : ℕ, ((B ^ N).asHom.f n) x = 0) (n : ι) :
    IsZero (K.homology n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance a
  obtain ⟨N, hN⟩ := hnil n ((K.iCycles n) z)
  have hz : (_root_.HomologicalComplex.cyclesMap (B ^ N).asHom n) z = 0 := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have hh := ConcreteCategory.congr_hom (_root_.HomologicalComplex.cyclesMap_i (B ^ N).asHom n) z
    change (K.iCycles n) ((_root_.HomologicalComplex.cyclesMap (B ^ N).asHom n) z) =
      ((B ^ N).asHom.f n) ((K.iCycles n) z) at hh
    simpa only [map_zero] using hh.trans hN
  have hh := ConcreteCategory.congr_hom
    (_root_.HomologicalComplex.homologyπ_naturality (B ^ N).asHom n) z
  rw [homologyMap_pow_eq_id K B H N n] at hh
  change (K.homologyπ n) z =
    (K.homologyπ n) ((_root_.HomologicalComplex.cyclesMap (B ^ N).asHom n) z) at hh
  rw [hz, map_zero] at hh
  exact hh

end DifferentialGeometry.Topology.Homology.Algebra.HomologicalComplex

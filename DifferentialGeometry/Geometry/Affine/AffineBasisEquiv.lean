module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

@[expose] public section

namespace DifferentialGeometry.Geometry.Affine

theorem exists_affineEquiv_map_affineBasis {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [AddTorsor V P] {ι : Type*} [Finite ι]
    (b b' : AffineBasis ι ℝ P) :
    ∃! e : P ≃ᵃ[ℝ] P, ∀ i, e (b i) = b' i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let φ : P →ᵃ[ℝ] P :=
    (Finset.univ.affineCombination ℝ b').comp b.coords
  let ψ : P →ᵃ[ℝ] P :=
    (Finset.univ.affineCombination ℝ b).comp b'.coords
  have hφ_coord (x : P) (i : ι) : b'.coord i (φ x) = b.coord i x := by
    change b'.coord i ((Finset.univ.affineCombination ℝ b')
      (fun j => b.coord j x)) = b.coord i x
    rw [b'.coord_apply_combination_of_mem (Finset.mem_univ i)
      (b.sum_coord_apply_eq_one x)]
  have hψ_coord (x : P) (i : ι) : b.coord i (ψ x) = b'.coord i x := by
    change b.coord i ((Finset.univ.affineCombination ℝ b)
      (fun j => b'.coord j x)) = b'.coord i x
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ i)
      (b'.sum_coord_apply_eq_one x)]
  have hφψ (x : P) : φ (ψ x) = x := by
    apply b'.ext_elem
    intro i
    rw [hφ_coord, hψ_coord]
  have hψφ (x : P) : ψ (φ x) = x := by
    apply b.ext_elem
    intro i
    rw [hψ_coord, hφ_coord]
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      calc
        x = ψ (φ x) := (hψφ x).symm
        _ = ψ (φ y) := by rw [hxy]
        _ = y := hψφ y
    · intro y
      exact ⟨ψ y, hφψ y⟩
  let e : P ≃ᵃ[ℝ] P := AffineEquiv.ofBijective hbij
  have he_coord (x : P) (i : ι) : b'.coord i (e x) = b.coord i x := hφ_coord x i
  have he (i : ι) : e (b i) = b' i := by
    apply b'.ext_elem
    intro j
    rw [he_coord]
    by_cases hji : j = i
    · subst j
      rw [b.coord_apply_eq]
      exact (b'.coord_apply_eq i).symm
    · rw [b.coord_apply_ne hji]
      exact (b'.coord_apply_ne hji).symm
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply AffineEquiv.ext
  intro x
  apply b'.ext_elem
  intro i
  have he'_coord : b'.coord i (e' x) = b.coord i x := by
    have hmap : e' x = (Finset.univ.affineCombination ℝ b')
        (fun j => b.coord j x) := by
      conv_lhs => rw [← b.affineCombination_coord_eq_self x]
      change e'.toAffineMap ((Finset.univ.affineCombination ℝ b)
        (fun j => b.coord j x)) = _
      rw [Finset.map_affineCombination (s := Finset.univ) b (fun j => b.coord j x)
        (b.sum_coord_apply_eq_one x) e'.toAffineMap]
      have hcomp : (⇑e'.toAffineMap ∘ ⇑b) = ⇑b' := by
        funext j
        exact he' j
      rw [hcomp]
    rw [hmap]
    rw [b'.coord_apply_combination_of_mem (Finset.mem_univ i)
      (b.sum_coord_apply_eq_one x)]
  rw [he'_coord, he_coord]

end DifferentialGeometry.Geometry.Affine

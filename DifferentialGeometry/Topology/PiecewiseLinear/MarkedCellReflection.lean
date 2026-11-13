module

public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellSides

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def squareSign (a b : Bool) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  (if a then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).prodCongr
    (if b then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ)

def cellSign (a b : Bool) : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (squareSign a b).prodCongr (LinearEquiv.refl ℝ ℝ)

def spokeSignPerm (a b : Bool) : Equiv.Perm (Fin 4) :=
  (if a then Equiv.swap 0 2 else Equiv.refl _).trans
    (if b then Equiv.swap 1 3 else Equiv.refl _)

private theorem square_sign_involutive (a b : Bool) :
    Function.Involutive (squareSign a b) := by
  intro p
  cases a <;> cases b <;> simp [squareSign]

private theorem square_sign_mapsTo (a b : Bool) :
    MapsTo (squareSign a b) spliceSquare spliceSquare := by
  rintro ⟨x, y⟩ ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
  cases a <;> cases b <;>
    simp only [squareSign, Bool.false_eq_true, ↓reduceIte, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.neg_apply, spliceSquare,
      mem_prod, mem_Icc] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem square_sign_image (a b : Bool) :
    squareSign a b '' spliceSquare = spliceSquare := by
  apply Subset.antisymm (image_subset_iff.mpr (square_sign_mapsTo a b))
  intro p hp
  exact ⟨squareSign a b p, square_sign_mapsTo a b hp,
    square_sign_involutive a b p⟩

private theorem square_sign_leaf (a b : Bool) (i : Fin 4) :
    squareSign a b (fourSpokeModelLeaf i) =
      fourSpokeModelLeaf (spokeSignPerm a b i) := by
  cases a <;> cases b <;> fin_cases i <;>
    norm_num [squareSign, spokeSignPerm, fourSpokeModelLeaf,
      Equiv.swap_apply_def, Fin.ext_iff]

theorem cell_sign_axis (a b : Bool) (t : ℝ) :
    cellSign a b (0, t) = (0, t) := by
  simp [cellSign]

theorem cell_sign_face_image (a b : Bool) (T : Set ℝ) :
    cellSign a b '' (spliceSquare ×ˢ T) = spliceSquare ×ˢ T := by
  change Prod.map (squareSign a b) id '' _ = _
  rw [prodMap_image_prod, square_sign_image, image_id]

theorem cell_sign_ribbon_image (a b : Bool) (i : Fin 4) :
    cellSign a b '' markedRibbon i =
      markedRibbon (spokeSignPerm a b i) := by
  change Prod.map (squareSign a b) id '' _ = _
  rw [markedRibbon, prodMap_image_prod, image_id]
  have h := image_segment ℝ (squareSign a b).toLinearMap.toAffineMap
    (0 : ℝ × ℝ) (fourSpokeModelLeaf i)
  change squareSign a b '' _ =
    segment ℝ (squareSign a b 0)
      (squareSign a b (fourSpokeModelLeaf i)) at h
  rw [map_zero, square_sign_leaf] at h
  rw [h]
  rfl

theorem isPLHomeomorphOn_cell_sign (a b : Bool) :
    IsPLHomeomorphOn (cellSign a b) spliceCylinder spliceCylinder := by
  have hpoly := isHPolytope_spliceCylinder.isPolyhedron
  have h := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    ((isPiecewiseAffineOn_of_affine
      (cellSign a b).toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hpoly (subset_univ _)) (cellSign a b).injective.injOn.bijOn_image
  change IsPLHomeomorphOn (cellSign a b) spliceCylinder
    (cellSign a b '' (spliceSquare ×ˢ Icc (0 : ℝ) 1)) at h
  rwa [cell_sign_face_image] at h

end DifferentialGeometry.Topology.PiecewiseLinear

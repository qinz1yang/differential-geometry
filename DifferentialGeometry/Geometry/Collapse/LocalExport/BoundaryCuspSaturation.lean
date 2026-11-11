module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedOriginalMap
public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentMapLocality
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

universe u

section Abstract

variable {W H Y Z : Type*}

theorem mem_of_factor (E : W → H) (π : H → Y) (J : H → Z)
    (hJ : ∀ v w, π v = π w → J v = J w) (S : Set Z) {p q : W} (hp : J (E p) ∈ S)
    (hpq : π (E q) = π (E p)) : J (E q) ∈ S := by
  rw [hJ _ _ hpq]
  exact hp

theorem preimage_image_eq_of_factor (E : W → H) (π : H → Y) (J : H → Z)
    (hJ : ∀ v w, π v = π w → J v = J w) (S : Set Z) :
    (π ∘ E) ⁻¹' ((π ∘ E) '' {x | J (E x) ∈ S}) = {x | J (E x) ∈ S} := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro q ⟨p, hp, hpq⟩
  exact mem_of_factor E π J hJ S hp hpq.symm

end Abstract

section Encoding

variable {ι κ : Type*}

def augmentedBoundarySubmodule : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²)) where
  carrier := {x | ∀ i : ι, x (Sum.inl i) = 0}
  add_mem' := fun {x y} hx hy i => by simp [hx i, hy i]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c x hx i => by simp [hx i]

def augmentedBoundaryCoord (b : κ) (x : BlockSpace (fun _ : ι ⊕ κ => ℝ²)) : ℝ × ℝ :=
  ((x (Sum.inr b)).fst 0, (x (Sum.inr b)).snd)

theorem augmentedBoundaryCoord_boundaryAugmentedMap {M : Type*}
    (Fint : M → BlockSpace (fun _ : ι => ℝ²)) (B : κ → M → ℝ × ℝ) (p : M) (b : κ) :
    augmentedBoundaryCoord b (boundaryAugmentedMap Fint B p) = B b p := by
  simp [augmentedBoundaryCoord, boundaryAugmentedMap_boundary_block,
    planeBlockEmbed_apply, planeAxis_apply]

end Encoding

section Projection

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem slot_eq_zero_of_mem_orthogonal {w : BlockSpace (fun _ : ι ⊕ κ => ℝ²)}
    (hw : w ∈ (augmentedBoundarySubmodule (ι := ι) (κ := κ))ᗮ) (b : κ) :
    w (Sum.inr b) = 0 := by
  classical
  let y : BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
    WithLp.toLp 2 (Pi.single (Sum.inr b) (w (Sum.inr b)))
  have hy : y ∈ augmentedBoundarySubmodule (ι := ι) (κ := κ) := fun i => by
    simp [y]
  have h0 : ⟪y, w⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hy hw
  rw [PiLp.inner_apply, Finset.sum_eq_single (Sum.inr b)] at h0
  · simpa [y] using h0
  · intro t _ ht
    simp [y, Pi.single_eq_of_ne ht]
  · simp

theorem slot_starProjection (Q : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²)))
    [Q.HasOrthogonalProjection] (hQ : augmentedBoundarySubmodule ≤ Q)
    (v : BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (b : κ) :
    Q.starProjection v (Sum.inr b) = v (Sum.inr b) := by
  let J : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
    PiLp.proj 2 (fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)) (Sum.inr b)
  have hker : ∀ w ∈ Qᗮ, J w = 0 := by
    intro w hw
    exact slot_eq_zero_of_mem_orthogonal (Submodule.orthogonal_le hQ hw) b
  have h : J (Q.starProjection v) = J v := by
    have horth : v - Q.starProjection v ∈ Qᗮ := Q.sub_starProjection_mem_orthogonal v
    have hzero : J (v - Q.starProjection v) = 0 := hker _ horth
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  simpa only [J, PiLp.proj_apply] using h

theorem augmentedBoundaryCoord_starProjection
    (Q : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²))) [Q.HasOrthogonalProjection]
    (hQ : augmentedBoundarySubmodule ≤ Q) (b : κ) (v : BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    augmentedBoundaryCoord b (Q.starProjection v) = augmentedBoundaryCoord b v := by
  simp only [augmentedBoundaryCoord, slot_starProjection Q hQ v b]

theorem augmentedBoundaryCoord_eq_of_starProjection_eq
    (Q : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²))) [Q.HasOrthogonalProjection]
    (hQ : augmentedBoundarySubmodule ≤ Q) (b : κ) {v w : BlockSpace (fun _ : ι ⊕ κ => ℝ²)}
    (h : Q.starProjection v = Q.starProjection w) :
    augmentedBoundaryCoord b v = augmentedBoundaryCoord b w := by
  rw [← augmentedBoundaryCoord_starProjection Q hQ b v, h,
    augmentedBoundaryCoord_starProjection Q hQ b w]

variable {W : Type*}

theorem cuspFront_saturated (Q : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²)))
    [Q.HasOrthogonalProjection] (hQ : augmentedBoundarySubmodule ≤ Q)
    (E : W → BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (b : κ) {p q : W}
    (hp : 9 / 10 ≤ (augmentedBoundaryCoord b (E p)).2 ∧
      (augmentedBoundaryCoord b (E p)).1 = 40 * (augmentedBoundaryCoord b (E p)).2)
    (hpq : Q.starProjection (E q) = Q.starProjection (E p)) :
    9 / 10 ≤ (augmentedBoundaryCoord b (E q)).2 ∧
      (augmentedBoundaryCoord b (E q)).1 = 40 * (augmentedBoundaryCoord b (E q)).2 := by
  rw [augmentedBoundaryCoord_eq_of_starProjection_eq Q hQ b hpq]
  exact hp

theorem cuspFront_preimage_image (Q : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²)))
    [Q.HasOrthogonalProjection] (hQ : augmentedBoundarySubmodule ≤ Q)
    (E : W → BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (b : κ) :
    (Q.starProjection ∘ E) ⁻¹' ((Q.starProjection ∘ E) ''
        {x | 9 / 10 ≤ (augmentedBoundaryCoord b (E x)).2 ∧
          (augmentedBoundaryCoord b (E x)).1 =
            40 * (augmentedBoundaryCoord b (E x)).2}) =
      {x | 9 / 10 ≤ (augmentedBoundaryCoord b (E x)).2 ∧
        (augmentedBoundaryCoord b (E x)).1 =
          40 * (augmentedBoundaryCoord b (E x)).2} :=
  preimage_image_eq_of_factor E Q.starProjection (augmentedBoundaryCoord b)
    (fun _ _ h => augmentedBoundaryCoord_eq_of_starProjection_eq Q hQ b h)
    {z | 9 / 10 ≤ z.2 ∧ z.1 = 40 * z.2}

theorem cuspMarkerSublevel_saturated (Q : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²)))
    [Q.HasOrthogonalProjection] (hQ : augmentedBoundarySubmodule ≤ Q)
    (E : W → BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (b : κ) {p q : W}
    (hp : 9 / 10 ≤ (augmentedBoundaryCoord b (E p)).2 ∧
      (augmentedBoundaryCoord b (E p)).1 ≤ 40 * (augmentedBoundaryCoord b (E p)).2)
    (hpq : Q.starProjection (E q) = Q.starProjection (E p)) :
    9 / 10 ≤ (augmentedBoundaryCoord b (E q)).2 ∧
      (augmentedBoundaryCoord b (E q)).1 ≤ 40 * (augmentedBoundaryCoord b (E q)).2 := by
  rw [augmentedBoundaryCoord_eq_of_starProjection_eq Q hQ b hpq]
  exact hp

end Projection

section Consumer

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Geometry.Riemannian

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ} {ι : Type*} [Fintype ι]

theorem boundaryOriginalMap_cuspFront_saturated (P : BoundaryCollar W g K A w₀ ε)
    (Fint : W.Carrier → BlockSpace (fun _ : ι => ℝ²)) {b : Fin P.cusp.count} {p : W.Carrier}
    (hp : p ∈ P.safeBand b) (h40 : P.height b p = 40)
    (Q : Submodule ℝ (BlockSpace (fun _ : ι ⊕ Fin P.cusp.count => ℝ²)))
    [Q.HasOrthogonalProjection] (hQ : augmentedBoundarySubmodule ≤ Q) :
    (9 / 10 ≤ (augmentedBoundaryCoord b (boundaryOriginalMap P Fint p)).2 ∧
      (augmentedBoundaryCoord b (boundaryOriginalMap P Fint p)).1 =
        40 * (augmentedBoundaryCoord b (boundaryOriginalMap P Fint p)).2) ∧
    ∀ q, Q.starProjection (boundaryOriginalMap P Fint q) =
        Q.starProjection (boundaryOriginalMap P Fint p) →
      9 / 10 ≤ (augmentedBoundaryCoord b (boundaryOriginalMap P Fint q)).2 ∧
        (augmentedBoundaryCoord b (boundaryOriginalMap P Fint q)).1 =
          40 * (augmentedBoundaryCoord b (boundaryOriginalMap P Fint q)).2 := by
  have hJ : augmentedBoundaryCoord b (boundaryOriginalMap P Fint p) = (40, 1) := by
    rw [boundaryOriginalMap, augmentedBoundaryCoord_boundaryAugmentedMap,
      P.block_eq_of_mem_safeBand b hp, h40]
  have hfront : 9 / 10 ≤ (augmentedBoundaryCoord b (boundaryOriginalMap P Fint p)).2 ∧
      (augmentedBoundaryCoord b (boundaryOriginalMap P Fint p)).1 =
        40 * (augmentedBoundaryCoord b (boundaryOriginalMap P Fint p)).2 := by
    rw [hJ]
    norm_num
  exact ⟨hfront, fun q hq => cuspFront_saturated Q hQ _ b hfront hq⟩

end Consumer

end DifferentialGeometry.Geometry.Collapse

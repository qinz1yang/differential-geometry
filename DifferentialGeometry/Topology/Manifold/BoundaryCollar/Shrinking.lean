module

public import DifferentialGeometry.Topology.Compactness.Strip
public import DifferentialGeometry.Topology.Manifold.HalfLine

@[expose] public section

open Set Function Topology Filter
open scoped Manifold ContDiff
set_option autoImplicit false

namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_open_shorter_strip
    {B M : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace M]
    {ε : ℝ} (hε : 0 < ε) {c : B × Icc (0 : ℝ) ε → M}
    (hc : IsEmbedding c)
    (hzero : ∀ b, range c ∈ 𝓝 (c (b, ⟨0, ⟨le_rfl, hε.le⟩⟩))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      IsOpen (c '' {q | (q.2 : ℝ) < δ}) ∧
      ∀ b, c (b, ⟨0, ⟨le_rfl, hε.le⟩⟩) ∈ c '' {q | (q.2 : ℝ) < δ} := by
  let zero : Icc (0 : ℝ) ε := ⟨0, ⟨le_rfl, hε.le⟩⟩
  let W := interior (range c)
  have hW : IsOpen W := isOpen_interior
  have hWrange : W ⊆ range c := interior_subset
  have hzW (b : B) : c (b, zero) ∈ W := mem_interior_iff_mem_nhds.mpr (hzero b)
  obtain ⟨δ, hδ, hδε, hsmall⟩ :=
    DifferentialGeometry.Topology.exists_shorter_strip_image_subset hε hc.continuous hW hzW
  have hopen : IsOpen {q : B × Icc (0 : ℝ) ε | (q.2 : ℝ) < δ} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨O, hO, hOeq⟩ := hc.isInducing.image_eq_isOpen_inter_range hopen
  have heq : c '' {q | (q.2 : ℝ) < δ} = O ∩ W := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨(hOeq ▸ hy).1, hsmall hy⟩
    · intro y hy
      rw [hOeq]
      exact ⟨hy.1, hWrange hy.2⟩
  refine ⟨δ, hδ, hδε, heq ▸ hO.inter hW, ?_⟩
  intro b
  exact ⟨(b, zero), hδ, rfl⟩

end DifferentialGeometry.Manifold.BoundaryCollar

namespace DifferentialGeometry.Topology.Manifold.BoundaryCollar

section ScaleProduct

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {δ : ℝ}

protected noncomputable def halfSpaceScale (hδ : 0 < δ) :
    (X × EuclideanHalfSpace 1) ≃ₘ⟮IX.prod (𝓡∂ 1), IX.prod (𝓡∂ 1)⟯
      (X × EuclideanHalfSpace 1) :=
  let hcoord : ∀ h : EuclideanHalfSpace 1, halfSpaceOneLift (h.1 0) = h := by
    intro h
    rw [halfSpaceOneLift]
    have hT : (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (h.1 0) = h.1 :=
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm_apply_apply h.1
    rw [hT]
    exact modelWithCornersEuclideanHalfSpace_symm_apply_of_le h.2
  let e : EuclideanHalfSpace 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ EuclideanHalfSpace 1 :=
    { toFun := fun s => halfSpaceOneLift (δ * s.1 0)
      invFun := fun s => halfSpaceOneLift (δ⁻¹ * s.1 0)
      left_inv := by
        intro s
        change halfSpaceOneLift (δ⁻¹ * max (δ * s.1 0) 0) = s
        rw [max_eq_left (mul_nonneg hδ.le s.2), inv_mul_cancel_left₀ hδ.ne']
        exact hcoord s
      right_inv := by
        intro s
        change halfSpaceOneLift (δ * max (δ⁻¹ * s.1 0) 0) = s
        rw [max_eq_left (mul_nonneg (inv_nonneg.mpr hδ.le) s.2), mul_inv_cancel_left₀ hδ.ne']
        exact hcoord s
      contMDiff_toFun := contMDiffOn_halfSpaceOneLift.comp_contMDiff
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_halfSpaceOneCoordinate)
        (fun s => mem_Ici.mpr (mul_nonneg hδ.le s.2))
      contMDiff_invFun := contMDiffOn_halfSpaceOneLift.comp_contMDiff
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_halfSpaceOneCoordinate)
        (fun s => mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hδ.le) s.2)) }
  (Diffeomorph.refl IX X ∞).prodCongr e

end ScaleProduct

end DifferentialGeometry.Topology.Manifold.BoundaryCollar

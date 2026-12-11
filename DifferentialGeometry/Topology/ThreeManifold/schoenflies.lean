module

public import DifferentialGeometry.Topology.Handle.Embedding
public import DifferentialGeometry.Topology.SphereSeparation.SmoothSchoenfliesBallFilling

@[expose] public section

section

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

theorem not_nonempty_linearIsometryEquiv_of_finrank_ne {m n : ℕ} (hmn : m ≠ n) :
    ¬ Nonempty (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rintro ⟨L⟩
  have h := LinearEquiv.finrank_eq L.toLinearEquiv
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  exact hmn h

theorem not_nonempty_linearIsometryEquiv_euclideanThree_complex :
    ¬ Nonempty (ℝ³ ≃ₗᵢ[ℝ] ℂ) := by
  rintro ⟨L⟩
  have h := LinearEquiv.finrank_eq L.toLinearEquiv
  rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex] at h
  exact absurd h (by norm_num)

theorem not_nonempty_linearIsometry_euclideanThree_complex :
    ¬ Nonempty (ℝ³ →ₗᵢ[ℝ] ℂ) := by
  rintro ⟨L⟩
  have h := LinearMap.finrank_le_finrank_of_injective L.injective
  rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex] at h
  exact absurd h (by norm_num)

theorem not_nonempty_linearIsometry_euclideanThree_euclideanTwo :
    ¬ Nonempty (ℝ³ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨L⟩
  have h := LinearMap.finrank_le_finrank_of_injective L.injective
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  exact absurd h (by norm_num)

theorem isEmbedding_homeomorph_comp_subtype (F : ℝ³ ≃ₜ ℝ³) :
    Topology.IsEmbedding ((F : ℝ³ → ℝ³) ∘ (Subtype.val : S² → ℝ³)) :=
  F.isEmbedding.comp Topology.IsEmbedding.subtypeVal

theorem exists_homeomorph_image_sphere_eq_range_homeomorph_comp_subtype (F : ℝ³ ≃ₜ ℝ³) :
    ∃ G : ℝ³ ≃ₜ ℝ³,
      G '' S² = Set.range ((F : ℝ³ → ℝ³) ∘ (Subtype.val : S² → ℝ³)) := by
  refine ⟨F, ?_⟩
  rw [Set.range_comp, Subtype.range_coe]

end DifferentialGeometry.Topology.ThreeManifold

end

open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold

noncomputable section

private def roundSphereDiffeomorph (c : EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := c + r • x
  invFun y := r⁻¹ • (y - c)
  left_inv x := by simp [smul_smul, hr]
  right_inv y := by simp [smul_smul, hr]
  contMDiff_toFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x => c + r • x)
    apply ContDiff.contMDiff
    fun_prop
  contMDiff_invFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y => r⁻¹ • (y - c))
    apply ContDiff.contMDiff
    fun_prop

theorem exists_diffeomorph_image_sphere (c : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 < r) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3),
      Φ '' Metric.sphere 0 1 = Metric.sphere c r := by
  refine ⟨roundSphereDiffeomorph c r hr.ne', ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ = 1 := by simpa using hx
    change dist (c + r • x) c = r
    simp [dist_eq_norm, norm_smul, hx', Real.norm_eq_abs, abs_of_pos hr]
  · intro hy
    have hy' : ‖y - c‖ = r := by simpa [dist_eq_norm] using hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · change dist (r⁻¹ • (y - c)) 0 = 1
      simp [dist_eq_norm, norm_smul, hy', Real.norm_eq_abs, abs_of_pos hr, hr.ne']
    · change c + r • (r⁻¹ • (y - c)) = y
      simp [smul_smul, hr.ne']

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_smooth_ball_filling_round_sphere (c : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 < r) :
    ∃ b : ClosedCell 3 → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 3) (𝓡 3) ∞ b ∧
        Set.range (b ∘ cellBoundaryInclusion 3) = Metric.sphere c r := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_image_sphere c hr
  refine ⟨Φ ∘ Subtype.val,
    (Handle.closedCellInclusion_isSmoothEmbedding 2).diffeomorph_comp Φ, ?_⟩
  rw [← hΦ]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, by simpa using x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, by simpa using hx⟩, rfl⟩

end

end DifferentialGeometry.Topology.ThreeManifold

section

open Set
open scoped ContDiff Manifold Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "E³" => EuclideanSpace ℝ (Fin 3)

theorem compactSide_congr_of_range_eq {e₁ e₂ : SphereTwo → E³}
    (he₁ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁)
    (he₂ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₂) (h : range e₁ = range e₂) :
    (SphereSeparation.smoothSphereSidesOpenThreeSpace e₁ he₁
        (Diffeomorph.refl 𝓘(ℝ, E³) E³ ∞)).compactSide =
      (SphereSeparation.smoothSphereSidesOpenThreeSpace e₂ he₂
        (Diffeomorph.refl 𝓘(ℝ, E³) E³ ∞)).compactSide := by
  let d₁ := SphereSeparation.smoothSphereSidesOpenThreeSpace e₁ he₁
    (Diffeomorph.refl 𝓘(ℝ, E³) E³ ∞)
  let d₂ := SphereSeparation.smoothSphereSidesOpenThreeSpace e₂ he₂
    (Diffeomorph.refl 𝓘(ℝ, E³) E³ ∞)
  have hunion : d₂.compactSide ∪ d₂.endSide = (range e₁)ᶜ := by
    rw [d₂.union_eq_compl, h]
  exact ((d₁.side_sets_unique_of_core_properties d₂.compactSide d₂.endSide
    d₂.isOpen_compactSide d₂.isOpen_endSide d₂.isConnected_compactSide
    d₂.disjoint hunion d₂.isCompact_closure_compactSide).1).symm

theorem exists_diffeomorph_image_ball_of_range_eq_sphere {e : SphereTwo → E³}
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {c : E³} {r : ℝ} (hr : 0 < r)
    (hrange : range e = Metric.sphere c r) :
    ∃ D : E³ ≃ₘ[ℝ] E³,
      D '' Metric.ball 0 1 =
        (SphereSeparation.smoothSphereSidesOpenThreeSpace e he
          (Diffeomorph.refl 𝓘(ℝ, E³) E³ ∞)).compactSide := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_image_sphere c hr
  have heΦ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (Φ ∘ (Subtype.val : SphereTwo → E³)) :=
    (isSmoothEmbedding_coe_sphere (E := E³) (n := 2)).postcomp_diffeomorph Φ
  obtain ⟨D, hD⟩ := SphereSeparation.exists_diffeomorph_image_ball_of_diffeomorph_comp_coe Φ
  refine ⟨D, ?_⟩
  have hrange' : range (Φ ∘ (Subtype.val : SphereTwo → E³)) = range e := by
    rw [range_comp, Subtype.range_coe, hΦ, hrange]
  rw [hD, compactSide_congr_of_range_eq heΦ he hrange']

end DifferentialGeometry.Topology.ThreeManifold

end

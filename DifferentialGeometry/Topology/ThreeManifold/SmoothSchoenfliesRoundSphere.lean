module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Topology.Embedding.Sphere
public import DifferentialGeometry.Topology.SphereSeparation.SmoothSchoenfliesBallFilling

@[expose] public section

open scoped ContDiff Manifold
open Set Metric
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

theorem isSmoothEmbedding_sphereTwo_subtype :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (Subtype.val : S² → ℝ³) :=
  isSmoothEmbedding_coe_sphere (E := ℝ³) (n := 2)

theorem exists_diffeomorph_image_sphereTwo_subtype :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' S² = Set.range (Subtype.val : S² → ℝ³) := by
  refine ⟨Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞, ?_⟩
  rw [Diffeomorph.coe_refl, Set.image_id, Subtype.range_coe]

noncomputable abbrev closedBallComplement : TopologicalSpace.Opens ℝ³ :=
  ⟨(closedBall (0 : ℝ³) 1)ᶜ, isClosed_closedBall.isOpen_compl⟩

abbrev aboveOne : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioi (1 : ℝ), isOpen_Ioi⟩

private theorem one_lt_norm (x : closedBallComplement) : 1 < ‖(x : ℝ³)‖ := by
  have hx : (x : ℝ³) ∈ (closedBall (0 : ℝ³) 1)ᶜ := x.property
  simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hx

private theorem norm_smul_sphereTwo {r : ℝ} (hr : 1 < r) (u : S²) :
    ‖r • (u : ℝ³)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hr),
    norm_eq_of_mem_sphere u, mul_one]

noncomputable def toComplement (p : S² × aboveOne) : closedBallComplement :=
  ⟨(p.2 : ℝ) • (p.1 : ℝ³), by
    change (p.2 : ℝ) • (p.1 : ℝ³) ∈ (closedBall (0 : ℝ³) 1)ᶜ
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le,
      norm_smul_sphereTwo p.2.2 p.1]
    exact p.2.2⟩

noncomputable def unitNormalize (x : closedBallComplement) : S² :=
  ⟨‖(x : ℝ³)‖⁻¹ • (x : ℝ³), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one (one_lt_norm x)))]⟩

noncomputable def normAboveOne (x : closedBallComplement) : aboveOne :=
  ⟨‖(x : ℝ³)‖, by
    change (1 : ℝ) < ‖(x : ℝ³)‖
    exact one_lt_norm x⟩

noncomputable def fromComplement (x : closedBallComplement) : S² × aboveOne :=
  (unitNormalize x, normAboveOne x)

theorem toComplement_contMDiff :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ³) ∞
      (fun p : S² × aboveOne => (p.2 : ℝ) • (p.1 : ℝ³)) :=
  (contMDiff_subtype_val.comp contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)

private theorem unitNormalize_contMDiff :
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun x : closedBallComplement => ‖(x : ℝ³)‖⁻¹ • (x : ℝ³)) := by
  have hpos : ∀ x : closedBallComplement, (0 : ℝ) < ‖(x : ℝ³)‖ :=
    fun x => lt_trans zero_lt_one (one_lt_norm x)
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun x : closedBallComplement => ‖(x : ℝ³)‖) := by
    intro x
    refine contMDiffAt_subtype_iff.mpr ?_
    exact (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (ne_of_gt (hpos x)))).contMDiffAt
  exact (hn.inv₀ (fun x => ne_of_gt (hpos x))).smul contMDiff_subtype_val

private theorem normAboveOne_contMDiff :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ normAboveOne := by
  have hpos : ∀ x : closedBallComplement, (0 : ℝ) < ‖(x : ℝ³)‖ :=
    fun x => lt_trans zero_lt_one (one_lt_norm x)
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun x : closedBallComplement => ‖(x : ℝ³)‖) := by
    intro x
    refine contMDiffAt_subtype_iff.mpr ?_
    exact (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (ne_of_gt (hpos x)))).contMDiffAt
  exact (ContMDiff.subtypeVal_comp_iff (M := closedBallComplement) (I := 𝓡 3)
    (I' := 𝓘(ℝ, ℝ)) aboveOne normAboveOne).mp hn

theorem fromComplement_contMDiff :
    ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fromComplement := by
  have hpos : ∀ x : closedBallComplement, (0 : ℝ) < ‖(x : ℝ³)‖ :=
    fun x => lt_trans zero_lt_one (one_lt_norm x)
  have hsph : ContMDiff (𝓡 3) (𝓡 2) ∞
      (fun x : closedBallComplement =>
        (⟨‖(x : ℝ³)‖⁻¹ • (x : ℝ³), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (ne_of_gt (hpos x))]⟩ : S²)) :=
    unitNormalize_contMDiff.codRestrict_sphere (fun x => by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (ne_of_gt (hpos x))])
  exact hsph.prodMk normAboveOne_contMDiff

noncomputable def closedBallComplementDiffeomorph :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (S² × aboveOne) closedBallComplement ∞ where
  toFun := toComplement
  invFun := fromComplement
  left_inv p := by
    have hnorm := norm_smul_sphereTwo p.2.2 p.1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ‖(p.2 : ℝ) • (p.1 : ℝ³)‖⁻¹ • ((p.2 : ℝ) • (p.1 : ℝ³)) = (p.1 : ℝ³)
      rw [hnorm, smul_smul,
        inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one p.2.2)), one_smul]
    · change ‖(p.2 : ℝ) • (p.1 : ℝ³)‖ = (p.2 : ℝ)
      rw [hnorm]
  right_inv x := by
    refine Subtype.ext ?_
    change ‖(x : ℝ³)‖ • (‖(x : ℝ³)‖⁻¹ • (x : ℝ³)) = (x : ℝ³)
    rw [smul_smul,
      mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one (one_lt_norm x))), one_smul]
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (M := S² × aboveOne) (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (I' := 𝓡 3) closedBallComplement toComplement).mp toComplement_contMDiff
  contMDiff_invFun := fromComplement_contMDiff

end DifferentialGeometry.Topology.ThreeManifold

section

open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

private noncomputable def translationDiffeomorph (v : ℝ³) : ℝ³ ≃ₘ[ℝ] ℝ³ where
  toFun x := x + v
  invFun y := y - v
  left_inv x := by simp
  right_inv y := by simp
  contMDiff_toFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : ℝ³ => x + v)
    apply ContDiff.contMDiff
    fun_prop
  contMDiff_invFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : ℝ³ => y - v)
    apply ContDiff.contMDiff
    fun_prop

private theorem isSmoothEmbedding_translate_sphereTwo_subtype (v : ℝ³) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun x : S² => (x : ℝ³) + v) :=
  isSmoothEmbedding_sphereTwo_subtype.postcomp_diffeomorph (translationDiffeomorph v)

theorem exists_diffeomorph_image_range_of_smoothSchoenfliesThree
    (h : SphereSeparation.smoothSchoenfliesThree) {e₁ e₂ : S² → ℝ³}
    (he₁ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁)
    (he₂ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₂) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' Set.range e₁ = Set.range e₂ := by
  obtain ⟨Φ₁, hΦ₁⟩ :=
    SphereSeparation.exists_global_diffeomorph_of_smoothSchoenflies h e₁ he₁
  obtain ⟨Φ₂, hΦ₂⟩ :=
    SphereSeparation.exists_global_diffeomorph_of_smoothSchoenflies h e₂ he₂
  refine ⟨Φ₁.symm.trans Φ₂, ?_⟩
  have hsymm : Φ₁.symm '' Set.range e₁ = S² := by
    rw [← hΦ₁]
    exact Equiv.symm_image_image Φ₁.toEquiv S²
  rw [Diffeomorph.coe_trans, Set.image_comp, hsymm, hΦ₂]

theorem smoothSchoenfliesThree_of_exists_diffeomorph_image_range
    (h : ∀ (e₁ e₂ : S² → ℝ³),
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁ →
        Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₂ →
          ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' Set.range e₁ = Set.range e₂) :
    SphereSeparation.smoothSchoenfliesThree := by
  refine SphereSeparation.smoothSchoenfliesThree_iff_exists_ambient_diffeomorph.mpr ?_
  intro e he
  obtain ⟨Φ, hΦ⟩ := h (Subtype.val : S² → ℝ³) e isSmoothEmbedding_sphereTwo_subtype he
  rw [Subtype.range_coe] at hΦ
  exact ⟨Φ, hΦ⟩

theorem exists_diffeomorph_image_compactSide_of_smoothSchoenfliesThree
    (h : SphereSeparation.smoothSchoenfliesThree) {e₁ e₂ : S² → ℝ³}
    (he₁ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁)
    (he₂ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₂) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³,
      Φ '' (SphereSeparation.smoothSphereSidesOpenThreeSpace e₁ he₁
              (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).compactSide =
        (SphereSeparation.smoothSphereSidesOpenThreeSpace e₂ he₂
              (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).compactSide := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_image_range_of_smoothSchoenfliesThree h he₁ he₂
  let ψ : Diffeomorph (𝓘(ℝ, ℝ³)) (𝓘(ℝ, ℝ³)) ℝ³ ℝ³ ∞ := Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞
  let d₁ := SphereSeparation.smoothSphereSidesOpenThreeSpace e₁ he₁ ψ
  let d₂ := SphereSeparation.smoothSphereSidesOpenThreeSpace e₂ he₂ ψ
  have huniq : d₂.compactSide = (d₁.toSphereSides.image Φ.toHomeomorph).compactSide :=
    ((d₁.toSphereSides.image Φ.toHomeomorph).side_sets_unique_of_core_properties
      d₂.compactSide d₂.endSide d₂.isOpen_compactSide d₂.isOpen_endSide
      d₂.isConnected_compactSide d₂.disjoint
      (by rw [d₂.union_eq_compl, ← hΦ]; rfl) d₂.isCompact_closure_compactSide).1
  refine ⟨Φ, ?_⟩
  change ⇑Φ '' d₁.compactSide = d₂.compactSide
  rw [huniq, SphereSeparation.SphereSides.image_compactSide, Diffeomorph.coe_toHomeomorph]

theorem not_exists_linearIsometryEquiv_image_translate_sphere (v : ℝ³) (hv : v ≠ 0) :
    ¬ ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
        Φ '' S² = Set.range (fun x : S² => (x : ℝ³) + v) := by
  rintro ⟨Φ, hΦ⟩
  have hnorm : ∀ y ∈ Set.range (fun x : S² => (x : ℝ³) + v), ‖y‖ = 1 := by
    rintro y hy
    rw [← hΦ] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Φ.norm_map]
    simpa [Metric.mem_sphere, dist_eq_norm] using hz
  let u : S² := ⟨(‖v‖⁻¹ : ℝ) • v, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    exact norm_smul_inv_norm hv⟩
  have hu := hnorm ((u : ℝ³) + v) ⟨u, rfl⟩
  have hsub : (u : ℝ³) + v = ((‖v‖⁻¹ : ℝ) + 1) • v := by
    simp [u, add_smul, one_smul]
  have hnormu : ‖(u : ℝ³) + v‖ = 1 + ‖v‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  rw [hnormu] at hu
  linarith [norm_pos_iff.mpr hv]

theorem not_forall_exists_linearIsometryEquiv_image_sphere :
    ¬ ∀ (e : S² → ℝ³), Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e →
        ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³, Φ '' S² = Set.range e := by
  intro h
  obtain ⟨u, hsu⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : ℝ³)) (r := (1 : ℝ))).mpr zero_le_one
  have hnormu : ‖(u : ℝ³)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hsu
  have hu : (u : ℝ³) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnormu]
    norm_num
  exact not_exists_linearIsometryEquiv_image_translate_sphere (u : ℝ³) hu
    (h (fun x : S² => (x : ℝ³) + (u : ℝ³)) (isSmoothEmbedding_translate_sphereTwo_subtype _))

end DifferentialGeometry.Topology.ThreeManifold

end

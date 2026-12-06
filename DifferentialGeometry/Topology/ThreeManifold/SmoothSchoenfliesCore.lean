module

public import DifferentialGeometry.Topology.Handle.Embedding
public import DifferentialGeometry.Topology.SphereSeparation.SmoothSchoenfliesBallFilling
public import DifferentialGeometry.Topology.Handle.DiffeomorphExtension
public import DifferentialGeometry.Topology.ThreeManifold.schoenflies
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta

@[expose] public section

open scoped ContDiff Manifold
open Set Metric Manifold

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

noncomputable def smoothSchoenfliesCore : Prop :=
  ∀ (e : S² → ℝ³), IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e →
    ∃ (b : ClosedCell 3 → ℝ³)
      (φ : PartialDiffeomorph (𝓡 3) (𝓡 3) ℝ³ ℝ³ ∞),
      IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 3) (𝓡 3) ∞ b ∧
      Set.range (b ∘ cellBoundaryInclusion 3) = Set.range e ∧
      closedBall (0 : ℝ³) 1 ⊆ φ.source ∧
      ∀ x : ClosedCell 3, (φ : ℝ³ → ℝ³) (x : ℝ³) = b x

private noncomputable def affineChartDiffeomorph (A : ℝ³ ≃L[ℝ] ℝ³) (c : ℝ³)
    (ε : ℝ) (hε : ε ≠ 0) : ℝ³ ≃ₘ[ℝ] ℝ³ where
  toFun y := ε⁻¹ • A.symm (y - c)
  invFun x := A (ε • x) + c
  left_inv y := by
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hε, one_smul, A.apply_symm_apply, sub_add_cancel]
  right_inv x := by
    dsimp only
    rw [add_sub_cancel_right, A.symm_apply_apply, smul_smul, inv_mul_cancel₀ hε, one_smul]
  contMDiff_toFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : ℝ³ => ε⁻¹ • A.symm (y - c))
    apply ContDiff.contMDiff
    fun_prop
  contMDiff_invFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : ℝ³ => A (ε • x) + c)
    apply ContDiff.contMDiff
    fun_prop

private theorem image_sphere_eq_range_comp_cellBoundary (φ : ℝ³ → ℝ³)
    (b : ClosedCell 3 → ℝ³)
    (hext : ∀ x : ClosedCell 3, φ (x : ℝ³) = b x) :
    φ '' (S² : Set ℝ³) = Set.range (b ∘ cellBoundaryInclusion 3) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, by simpa [Metric.mem_sphere, dist_eq_norm] using hx⟩, ?_⟩
    rw [Function.comp_apply,
      hext ⟨x, by simpa [mem_closedBall_zero_iff] using sphere_subset_closedBall hx⟩]
    exact congrArg b (Subtype.ext rfl)
  · rintro ⟨c, hc⟩
    refine ⟨(c : ℝ³), by simpa [Metric.mem_sphere, dist_eq_norm] using c.2, ?_⟩
    change φ (cellBoundaryInclusion 3 c : ℝ³) = y
    rw [hext (cellBoundaryInclusion 3 c)]
    exact hc

theorem image_cellBoundaryInclusion_eq_sphere :
    (Subtype.val : ClosedCell 3 → ℝ³) '' Set.range (cellBoundaryInclusion 3) =
      (S² : Set ℝ³) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := hy
    simpa [Metric.mem_sphere, dist_eq_norm, cellBoundaryInclusion, Subtype.coe_mk] using c.2
  · intro hx
    let c : CellBoundary 3 :=
      ⟨x, by simpa [Metric.mem_sphere, dist_eq_norm] using hx⟩
    exact ⟨cellBoundaryInclusion 3 c, ⟨c, rfl⟩, rfl⟩

theorem exists_ambient_diffeomorph_image_sphere_of_smoothSchoenfliesCore
    (h : smoothSchoenfliesCore) (e : S² → ℝ³)
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' S² = Set.range e := by
  obtain ⟨b, φ, _hb, hbdy, hsrc, hext⟩ := h e he
  obtain ⟨A, ε, F, _hA, hε, _hε1, hformula, _K, _hK, _hKV, _hfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_straightening_embedded_closedBall
      φ (r := 1) zero_lt_one hsrc isOpen_univ (subset_univ _)
  let G : ℝ³ ≃ₘ[ℝ] ℝ³ := F.trans (affineChartDiffeomorph A (φ 0) ε (ne_of_gt hε))
  have hG : ∀ x ∈ closedBall (0 : ℝ³) 1, G (φ x) = x := by
    intro x hx
    change affineChartDiffeomorph A (φ 0) ε (ne_of_gt hε) (F (φ x)) = x
    rw [hformula x hx]
    change ε⁻¹ • A.symm ((ε • A x + φ 0) - φ 0) = x
    rw [add_sub_cancel_right, map_smul A.symm ε (A x), A.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hε), one_smul]
  have hφS : φ '' (S² : Set ℝ³) = Set.range e :=
    (image_sphere_eq_range_comp_cellBoundary (φ : ℝ³ → ℝ³) b hext).trans hbdy
  have hGimage : G '' Set.range e = (S² : Set ℝ³) := by
    rw [← hφS]
    ext y
    constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      rw [hG u (sphere_subset_closedBall hu)]
      exact hu
    · intro hy
      exact ⟨φ y, ⟨y, hy, rfl⟩, hG y (sphere_subset_closedBall hy)⟩
  refine ⟨G.symm, ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ G '' Set.range e := by
      rw [hGimage]
      exact hz
    obtain ⟨w, hw, hwz⟩ := hz'
    simpa [← hwz] using hw
  · rintro ⟨x, rfl⟩
    have hxmem : e x ∈ φ '' (S² : Set ℝ³) := by
      rw [hφS]
      exact ⟨x, rfl⟩
    obtain ⟨u, hu, hue⟩ := hxmem
    refine ⟨G (e x), ?_, ?_⟩
    · rw [← hue, hG u (sphere_subset_closedBall hu)]
      exact hu
    · exact G.symm_apply_apply (e x)

theorem smoothSchoenfliesThree_of_smoothSchoenfliesCore
    (h : smoothSchoenfliesCore) : SphereSeparation.smoothSchoenfliesThree :=
  SphereSeparation.smoothSchoenfliesThree_iff_exists_ambient_diffeomorph.mpr
    (fun e he => exists_ambient_diffeomorph_image_sphere_of_smoothSchoenfliesCore h e he)

theorem smoothSchoenfliesCore_of_smoothSchoenfliesBallFilling
    (h : SphereSeparation.smoothSchoenfliesBallFilling) : smoothSchoenfliesCore := by
  intro e he
  obtain ⟨D, hD⟩ := SphereSeparation.exists_global_diffeomorph_of_smoothSchoenflies
    (SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mpr h) e he
  refine ⟨D ∘ Subtype.val, D.toPartialDiffeomorph,
    (Handle.closedCellInclusion_isSmoothEmbedding 2).diffeomorph_comp D, ?_, ?_, ?_⟩
  · rw [Set.range_comp, Set.image_comp, image_cellBoundaryInclusion_eq_sphere, hD]
  · exact subset_univ _
  · intro x
    rfl

theorem smoothSchoenfliesCore_iff_smoothSchoenfliesBallFilling :
    smoothSchoenfliesCore ↔ SphereSeparation.smoothSchoenfliesBallFilling :=
  ⟨fun h =>
      SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mp
        (smoothSchoenfliesThree_of_smoothSchoenfliesCore h),
    smoothSchoenfliesCore_of_smoothSchoenfliesBallFilling⟩

theorem smoothSchoenfliesCore_witness_roundSphere :
    ∃ (b : ClosedCell 3 → ℝ³)
      (φ : PartialDiffeomorph (𝓡 3) (𝓡 3) ℝ³ ℝ³ ∞),
      IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 3) (𝓡 3) ∞ b ∧
      Set.range (b ∘ cellBoundaryInclusion 3) =
        Set.range (Subtype.val : S² → ℝ³) ∧
      closedBall (0 : ℝ³) 1 ⊆ φ.source ∧
      ∀ x : ClosedCell 3, (φ : ℝ³ → ℝ³) (x : ℝ³) = b x := by
  refine ⟨Subtype.val, (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞).toPartialDiffeomorph,
    Handle.closedCellInclusion_isSmoothEmbedding 2, ?_, ?_, ?_⟩
  · rw [Set.range_comp, image_cellBoundaryInclusion_eq_sphere, Subtype.range_coe]
  · exact subset_univ _
  · intro x
    rfl

theorem exists_contMDiff_no_ambient_diffeomorph_image_sphere :
    ∃ e : S² → ℝ³,
      ContMDiff (𝓡 2) (𝓡 3) ∞ e ∧
        ¬ ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' S² = Set.range e := by
  refine ⟨fun _ => 0, contMDiff_const, ?_⟩
  rintro ⟨Φ, hΦ⟩
  rw [Set.range_const] at hΦ
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℝ³)) (r := (1 : ℝ))).mpr
    zero_le_one
  have hnu : (-u : ℝ³) ∈ S² := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hu
  have hzu : Φ u = 0 := by
    have : Φ u ∈ ({0} : Set ℝ³) := by rw [← hΦ]; exact ⟨u, hu, rfl⟩
    simpa using this
  have hnzu : Φ (-u) = 0 := by
    have : Φ (-u) ∈ ({0} : Set ℝ³) := by rw [← hΦ]; exact ⟨-u, hnu, rfl⟩
    simpa using this
  have huu : u = -u := Φ.injective (hzu.trans hnzu.symm)
  have hnorm : ‖u‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hu
  have hsum : u + u = 0 :=
    (congrArg (fun v : ℝ³ => u + v) huu).trans (add_neg_cancel u)
  have htwo : (2 : ℝ) • u = 0 := by rw [two_smul]; exact hsum
  have hzero : ‖(2 : ℝ) • u‖ = 0 := by rw [htwo, norm_zero]
  rw [norm_smul, hnorm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_one] at hzero
  norm_num at hzero

end DifferentialGeometry.Topology.ThreeManifold

section

open scoped ContDiff Manifold
open Set Metric Manifold

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

private theorem range_comp_cellBoundaryInclusion_eq_range_sphereTwo :
    Set.range ((Subtype.val : ClosedCell 3 → ℝ³) ∘ cellBoundaryInclusion 3) =
      Set.range (Subtype.val : S² → ℝ³) := by
  rw [Set.range_comp, image_cellBoundaryInclusion_eq_sphere, Subtype.range_coe]

noncomputable def smoothEmbeddedSphereBoundsSmoothBall : Prop :=
  ∀ (e : S² → ℝ³), IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e →
    ∃ b : ClosedCell 3 → ℝ³,
      IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 3) (𝓡 3) ∞ b ∧
      Set.range (b ∘ cellBoundaryInclusion 3) = Set.range e

noncomputable def smoothBallFillingExtendsLocally : Prop :=
  ∀ (e : S² → ℝ³) (b : ClosedCell 3 → ℝ³),
    IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 3) (𝓡 3) ∞ b →
    Set.range (b ∘ cellBoundaryInclusion 3) = Set.range e →
    ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) ℝ³ ℝ³ ∞,
      closedBall (0 : ℝ³) 1 ⊆ φ.source ∧
      ∀ x : ClosedCell 3, (φ : ℝ³ → ℝ³) (x : ℝ³) = b x

noncomputable def smoothBallFillingIsAmbientDiffeomorphic : Prop :=
  ∀ (e : S² → ℝ³) (b : ClosedCell 3 → ℝ³),
    IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 3) (𝓡 3) ∞ b →
    Set.range (b ∘ cellBoundaryInclusion 3) = Set.range e →
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, ∀ x : ClosedCell 3, Φ (x : ℝ³) = b x

theorem smoothBallFillingExtendsLocally_of_isAmbientDiffeomorphic
    (h : smoothBallFillingIsAmbientDiffeomorphic) : smoothBallFillingExtendsLocally := by
  intro e b hb hbdy
  obtain ⟨Φ, hΦ⟩ := h e b hb hbdy
  exact ⟨Φ.toPartialDiffeomorph, subset_univ _, fun x => hΦ x⟩

theorem smoothSchoenfliesCore_of_boundsSmoothBall_and_extendsLocally
    (h₁ : smoothEmbeddedSphereBoundsSmoothBall) (h₂ : smoothBallFillingExtendsLocally) :
    smoothSchoenfliesCore := by
  intro e he
  obtain ⟨b, hb, hbdy⟩ := h₁ e he
  obtain ⟨φ, hsrc, hφ⟩ := h₂ e b hb hbdy
  exact ⟨b, φ, hb, hbdy, hsrc, hφ⟩

theorem smooth_schoenflies_three_of_boundsSmoothBall_and_extendsLocally
    (h₁ : smoothEmbeddedSphereBoundsSmoothBall) (h₂ : smoothBallFillingExtendsLocally)
    (e : S² → ℝ³) (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' Metric.sphere (0 : ℝ³) 1 = Set.range e :=
  exists_ambient_diffeomorph_image_sphere_of_smoothSchoenfliesCore
    (smoothSchoenfliesCore_of_boundsSmoothBall_and_extendsLocally h₁ h₂) e he

theorem image_sphere_eq_range_of_eqOn_closedCell
    (e : S² → ℝ³) (b : ClosedCell 3 → ℝ³)
    (hbdy : Set.range (b ∘ cellBoundaryInclusion 3) = Set.range e) (Φ : ℝ³ ≃ₘ[ℝ] ℝ³)
    (hΦ : ∀ x : ClosedCell 3, Φ (x : ℝ³) = b x) :
    Φ '' Metric.sphere (0 : ℝ³) 1 = Set.range e := by
  calc Φ '' Metric.sphere (0 : ℝ³) 1
      = Φ '' Set.range (Subtype.val : S² → ℝ³) := by rw [Subtype.range_coe]
    _ = Φ '' Set.range ((Subtype.val : ClosedCell 3 → ℝ³) ∘ cellBoundaryInclusion 3) := by
        rw [range_comp_cellBoundaryInclusion_eq_range_sphereTwo]
    _ = Set.range (Φ ∘ ((Subtype.val : ClosedCell 3 → ℝ³) ∘ cellBoundaryInclusion 3)) :=
        (Set.range_comp _ _).symm
    _ = Set.range
        ((Φ ∘ (Subtype.val : ClosedCell 3 → ℝ³)) ∘ cellBoundaryInclusion 3) := by
        rw [Function.comp_assoc]
    _ = Set.range (b ∘ cellBoundaryInclusion 3) := by
        rw [show (Φ ∘ (Subtype.val : ClosedCell 3 → ℝ³)) = b from funext hΦ]
    _ = Set.range e := hbdy

theorem smooth_schoenflies_three_of_boundsSmoothBall_and_isAmbientDiffeomorphic
    (h₁ : smoothEmbeddedSphereBoundsSmoothBall) (h₂ : smoothBallFillingIsAmbientDiffeomorphic)
    (e : S² → ℝ³) (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' Metric.sphere (0 : ℝ³) 1 = Set.range e := by
  obtain ⟨b, hb, hbdy⟩ := h₁ e he
  obtain ⟨Φ, hΦ⟩ := h₂ e b hb hbdy
  exact ⟨Φ, image_sphere_eq_range_of_eqOn_closedCell e b hbdy Φ hΦ⟩

theorem smooth_schoenflies_three_of_boundsSmoothBall
    (h : smoothEmbeddedSphereBoundsSmoothBall)
    (e : S² → ℝ³) (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' Metric.sphere (0 : ℝ³) 1 = Set.range e := by
  obtain ⟨b, hb, hbdy⟩ := h e he
  obtain ⟨Φ, hΦ⟩ := Handle.exists_diffeomorph_extension_closedCell 2 hb
  exact ⟨Φ, image_sphere_eq_range_of_eqOn_closedCell e b hbdy Φ hΦ⟩

theorem smoothEmbeddedSphereBoundsSmoothBall_of_exists_ambient_diffeomorph
    (h : ∀ (e : S² → ℝ³), IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e →
      ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' Metric.sphere (0 : ℝ³) 1 = Set.range e) :
    smoothEmbeddedSphereBoundsSmoothBall := by
  intro e he
  obtain ⟨Φ, hΦ⟩ := h e he
  refine ⟨Φ ∘ (Subtype.val : ClosedCell 3 → ℝ³), ?_, ?_⟩
  · exact (Handle.closedCellInclusion_isSmoothEmbedding 2).postcomp_diffeomorph Φ
  · calc Set.range ((Φ ∘ (Subtype.val : ClosedCell 3 → ℝ³)) ∘ cellBoundaryInclusion 3)
        = Φ '' Set.range ((Subtype.val : ClosedCell 3 → ℝ³) ∘ cellBoundaryInclusion 3) := by
          rw [Function.comp_assoc, Set.range_comp]
      _ = Φ '' Set.range (Subtype.val : S² → ℝ³) := by
          rw [range_comp_cellBoundaryInclusion_eq_range_sphereTwo]
      _ = Φ '' Metric.sphere (0 : ℝ³) 1 := by rw [Subtype.range_coe]
      _ = Set.range e := hΦ

theorem exists_smooth_ball_filling_and_local_straightening_of_round_sphere
    (c : ℝ³) {r : ℝ} (hr : 0 < r) :
    ∃ b : ClosedCell 3 → ℝ³,
      IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 3) (𝓡 3) ∞ b ∧
      Set.range (b ∘ cellBoundaryInclusion 3) = Metric.sphere c r ∧
      ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) ℝ³ ℝ³ ∞,
        closedBall (0 : ℝ³) 1 ⊆ φ.source ∧
        ∀ x : ClosedCell 3, (φ : ℝ³ → ℝ³) (x : ℝ³) = b x := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_image_sphere c hr
  refine ⟨Φ ∘ (Subtype.val : ClosedCell 3 → ℝ³),
    (Handle.closedCellInclusion_isSmoothEmbedding 2).postcomp_diffeomorph Φ, ?_,
    Φ.toPartialDiffeomorph, subset_univ _, fun x => rfl⟩
  calc Set.range ((Φ ∘ (Subtype.val : ClosedCell 3 → ℝ³)) ∘ cellBoundaryInclusion 3)
      = Φ '' Set.range ((Subtype.val : ClosedCell 3 → ℝ³) ∘ cellBoundaryInclusion 3) := by
        rw [Function.comp_assoc, Set.range_comp]
    _ = Φ '' Set.range (Subtype.val : S² → ℝ³) := by
        rw [range_comp_cellBoundaryInclusion_eq_range_sphereTwo]
    _ = Φ '' Metric.sphere (0 : ℝ³) 1 := by rw [Subtype.range_coe]
    _ = Metric.sphere c r := hΦ

theorem not_exists_partialDiffeomorph_eqOn_zero_closedCell :
    ¬ ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) ℝ³ ℝ³ ∞,
      closedBall (0 : ℝ³) 1 ⊆ φ.source ∧
      ∀ x : ClosedCell 3, (φ : ℝ³ → ℝ³) (x : ℝ³) = (0 : ℝ³) := by
  rintro ⟨φ, hsub, hzero⟩
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℝ³)) (r := (1 : ℝ))).mpr
    zero_le_one
  have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
  let x₀ : ClosedCell 3 := ⟨0, by simp⟩
  let x₁ : ClosedCell 3 := ⟨u, le_of_eq hnorm⟩
  have hx₀ : (0 : ℝ³) ∈ φ.source := by
    refine hsub (mem_closedBall_zero_iff.mpr ?_)
    simp
  have hx₁ : (x₁ : ℝ³) ∈ φ.source :=
    hsub (mem_closedBall_zero_iff.mpr (by change ‖u‖ ≤ 1; rw [hnorm]))
  have hzero₁ : (x₁ : ℝ³) = (0 : ℝ³) := by
    have h₁ := (φ.toPartialEquiv).left_inv hx₁
    have h₀ := (φ.toPartialEquiv).left_inv hx₀
    have h : (φ.toPartialEquiv).symm ((φ : ℝ³ → ℝ³) (x₁ : ℝ³)) =
        (φ.toPartialEquiv).symm ((φ : ℝ³ → ℝ³) (x₀ : ℝ³)) := by
      rw [hzero x₁, hzero x₀]
    exact h₁.symm.trans (h.trans h₀)
  have hnorm₁ : ‖(x₁ : ℝ³)‖ = 1 := by
    change ‖u‖ = 1
    exact hnorm
  rw [hzero₁, norm_zero] at hnorm₁
  norm_num at hnorm₁

end DifferentialGeometry.Topology.ThreeManifold
end

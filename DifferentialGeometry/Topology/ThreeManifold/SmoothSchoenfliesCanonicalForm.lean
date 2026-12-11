module

public import DifferentialGeometry.Topology.SphereSeparation.SmoothSchoenfliesBallFilling
public import DifferentialGeometry.Topology.ThreeManifold.SmoothSchoenfliesRoundSphere
public import DifferentialGeometry.Topology.SphereSeparation.CompactSide
public import DifferentialGeometry.Topology.SphereSeparation.SmoothSchoenfliesBallFillingClosedBall
public import DifferentialGeometry.Topology.ThreeManifold.SmoothSchoenfliesCore

@[expose] public section

open scoped ContDiff Manifold
open Set Metric

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

theorem smoothSchoenfliesBallFilling_iff_exists_ambient_diffeomorph :
    SphereSeparation.smoothSchoenfliesBallFilling ↔
      ∀ (e : S² → ℝ³), Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e →
        ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' S² = Set.range e :=
  (SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling).symm.trans
    SphereSeparation.smoothSchoenfliesThree_iff_exists_ambient_diffeomorph

theorem compactSide_jordanBrouwer_openThreeSpace_coe_sphere :
    (SphereSeparation.smoothSphereSidesOpenThreeSpace (Subtype.val : S² → ℝ³)
      isSmoothEmbedding_sphereTwo_subtype
      (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).compactSide = ball (0 : ℝ³) 1 :=
  (SphereSeparation.SphereSides.side_sets_unique_of_core_properties
    (SphereSeparation.smoothSphereSidesOpenThreeSpace (Subtype.val : S² → ℝ³)
      isSmoothEmbedding_sphereTwo_subtype
      (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).toSphereSides
    (ball (0 : ℝ³) 1) ((closedBall (0 : ℝ³) 1)ᶜ)
    SphereSeparation.standardUnitSphereSides.isOpen_compactSide
    SphereSeparation.standardUnitSphereSides.isOpen_endSide
    SphereSeparation.standardUnitSphereSides.isConnected_compactSide
    SphereSeparation.standardUnitSphereSides.disjoint
    (by rw [Subtype.range_coe]
        exact SphereSeparation.standardUnitSphereSides.union_eq_compl)
    SphereSeparation.standardUnitSphereSides.isCompact_closure_compactSide).1.symm

theorem exists_diffeomorph_image_ball_roundSphere :
    ∃ D : ℝ³ ≃ₘ[ℝ] ℝ³,
      D '' ball (0 : ℝ³) 1 =
        (SphereSeparation.smoothSphereSidesOpenThreeSpace (Subtype.val : S² → ℝ³)
          isSmoothEmbedding_sphereTwo_subtype
          (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).compactSide := by
  refine ⟨Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞, ?_⟩
  rw [Diffeomorph.coe_refl, Set.image_id, compactSide_jordanBrouwer_openThreeSpace_coe_sphere]

end DifferentialGeometry.Topology.ThreeManifold

set_option autoImplicit false

open scoped Manifold ContDiff Topology
open Set Metric
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

noncomputable def smoothSchoenfliesTwoSided : Prop :=
  ∀ (e : S² → ℝ³) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e),
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³,
      Φ '' ball (0 : ℝ³) 1 =
          (SphereSeparation.smoothSphereSidesOpenThreeSpace e he
            (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).compactSide ∧
        Φ '' (closedBall (0 : ℝ³) 1)ᶜ =
          (SphereSeparation.smoothSphereSidesOpenThreeSpace e he
            (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).endSide

theorem smoothSchoenfliesThree_iff_smoothSchoenfliesTwoSided :
    SphereSeparation.smoothSchoenfliesThree ↔ smoothSchoenfliesTwoSided := by
  constructor
  · intro h e he
    obtain ⟨D, hD⟩ :=
      (SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mp h) e he
    refine ⟨D, hD, ?_⟩
    have hcl : D '' closedBall (0 : ℝ³) 1 = closure (D '' ball (0 : ℝ³) 1) := by
      change D.toHomeomorph '' closedBall (0 : ℝ³) 1 =
        closure (D.toHomeomorph '' ball (0 : ℝ³) 1)
      rw [← D.toHomeomorph.image_closure, closure_ball (0 : ℝ³) one_ne_zero]
    rw [show D '' (closedBall (0 : ℝ³) 1)ᶜ = (D '' closedBall (0 : ℝ³) 1)ᶜ from
        (by simpa only [Diffeomorph.coe_toHomeomorph] using
          D.toHomeomorph.image_compl (closedBall (0 : ℝ³) 1)),
      hcl, hD,
      SphereSeparation.SphereSides.endSide_eq_compl_closure_compactSide
        (SphereSeparation.smoothSphereSidesOpenThreeSpace e he
          (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).toSphereSides]
  · intro h
    refine SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mpr ?_
    intro e he
    obtain ⟨D, hD, -⟩ := h e he
    exact ⟨D, hD⟩

theorem exists_ambient_diffeomorph_twoSides_roundSphere :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³,
      Φ '' ball (0 : ℝ³) 1 =
          (SphereSeparation.smoothSphereSidesOpenThreeSpace (Subtype.val : S² → ℝ³)
            isSmoothEmbedding_sphereTwo_subtype
            (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).compactSide ∧
        Φ '' (closedBall (0 : ℝ³) 1)ᶜ =
          (SphereSeparation.smoothSphereSidesOpenThreeSpace (Subtype.val : S² → ℝ³)
            isSmoothEmbedding_sphereTwo_subtype
            (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).endSide := by
  refine ⟨Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞, ?_, ?_⟩
  · rw [Diffeomorph.coe_refl, Set.image_id]
    exact compactSide_jordanBrouwer_openThreeSpace_coe_sphere.symm
  · rw [Diffeomorph.coe_refl, Set.image_id,
      SphereSeparation.SphereSides.endSide_eq_compl_closure_compactSide
        (SphereSeparation.smoothSphereSidesOpenThreeSpace (Subtype.val : S² → ℝ³)
          isSmoothEmbedding_sphereTwo_subtype
          (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)).toSphereSides,
      compactSide_jordanBrouwer_openThreeSpace_coe_sphere, closure_ball (0 : ℝ³) one_ne_zero]

end DifferentialGeometry.Topology.ThreeManifold

set_option autoImplicit false

open Function Set Metric Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

noncomputable def jordanSides (e : S² → ℝ³)
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    SphereSeparation.SmoothSphereSides (Set.range e) :=
  SphereSeparation.smoothSphereSidesOpenThreeSpace e he (Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞)

private theorem image_sphere_eq_range_of_image_ball_eq_compactSide (e : S² → ℝ³)
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) (Φ : ℝ³ ≃ₘ[ℝ] ℝ³)
    (hball : Φ '' ball (0 : ℝ³) 1 = (jordanSides e he).compactSide) :
    Φ '' S² = Set.range e := by
  rw [← SphereSeparation.SphereSides.frontier_compactSide (jordanSides e he).toSphereSides,
    ← hball, ← frontier_ball (0 : ℝ³) one_ne_zero]
  simpa only [Diffeomorph.coe_toHomeomorph] using
    Φ.toHomeomorph.image_frontier (ball (0 : ℝ³) 1)

theorem exists_ambient_diffeomorph_sphere_ball_endSide_of_smoothSchoenfliesThree
    (h : SphereSeparation.smoothSchoenfliesThree) (e : S² → ℝ³)
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³,
      Φ '' S² = Set.range e ∧
        Φ '' ball (0 : ℝ³) 1 = (jordanSides e he).compactSide ∧
        Φ '' (closedBall (0 : ℝ³) 1)ᶜ = (jordanSides e he).endSide := by
  obtain ⟨Φ, hball, hend⟩ :=
    smoothSchoenfliesThree_iff_smoothSchoenfliesTwoSided.mp h e he
  exact ⟨Φ, image_sphere_eq_range_of_image_ball_eq_compactSide e he Φ hball, hball, hend⟩

theorem smoothSchoenfliesThree_iff_exists_ambient_diffeomorph_sphere_ball_endSide :
    SphereSeparation.smoothSchoenfliesThree ↔
      ∀ (e : S² → ℝ³) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e),
        ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³,
          Φ '' S² = Set.range e ∧
            Φ '' ball (0 : ℝ³) 1 = (jordanSides e he).compactSide ∧
            Φ '' (closedBall (0 : ℝ³) 1)ᶜ = (jordanSides e he).endSide := by
  constructor
  · intro h e he
    exact exists_ambient_diffeomorph_sphere_ball_endSide_of_smoothSchoenfliesThree h e he
  · intro h
    refine SphereSeparation.smoothSchoenfliesThree_iff_exists_ambient_diffeomorph.mpr ?_
    intro e he
    obtain ⟨Φ, hΦ, -, -⟩ := h e he
    exact ⟨Φ, hΦ⟩

theorem smoothSchoenfliesThree_iff_exists_ambient_diffeomorph_any_of_three :
    SphereSeparation.smoothSchoenfliesThree ↔
      ((∀ (e : S² → ℝ³), Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e →
          ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' S² = Set.range e) ∨
        (∀ (e : S² → ℝ³) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e),
          ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' ball (0 : ℝ³) 1 = (jordanSides e he).compactSide) ∨
        (∀ (e : S² → ℝ³) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e),
          ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³,
            Φ '' (closedBall (0 : ℝ³) 1)ᶜ = (jordanSides e he).endSide)) := by
  constructor
  · intro h
    exact Or.inl (SphereSeparation.smoothSchoenfliesThree_iff_exists_ambient_diffeomorph.mp h)
  · rintro (h | h | h)
    · exact SphereSeparation.smoothSchoenfliesThree_iff_exists_ambient_diffeomorph.mpr h
    · exact SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mpr
        (fun e he => h e he)
    · exact SphereSeparation.smoothSchoenfliesThree_iff_closedBallComplement_endSide.mpr
        (fun e he => h e he)

theorem smoothSchoenfliesThree_iff_ballFilling_and_twoSided_and_core :
    SphereSeparation.smoothSchoenfliesThree ↔
      (SphereSeparation.smoothSchoenfliesBallFilling ∧ smoothSchoenfliesTwoSided ∧
        smoothSchoenfliesCore) := by
  constructor
  · intro h
    exact ⟨SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mp h,
      smoothSchoenfliesThree_iff_smoothSchoenfliesTwoSided.mp h,
      smoothSchoenfliesCore_iff_smoothSchoenfliesBallFilling.mpr
        (SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mp h)⟩
  · rintro ⟨-, ht, -⟩
    exact smoothSchoenfliesThree_iff_smoothSchoenfliesTwoSided.mpr ht

theorem exists_ambient_diffeomorph_sphere_ball_endSide_roundSphere :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³,
      Φ '' S² = Set.range (Subtype.val : S² → ℝ³) ∧
        Φ '' ball (0 : ℝ³) 1 =
          (jordanSides (Subtype.val : S² → ℝ³)
            isSmoothEmbedding_sphereTwo_subtype).compactSide ∧
        Φ '' (closedBall (0 : ℝ³) 1)ᶜ =
          (jordanSides (Subtype.val : S² → ℝ³)
            isSmoothEmbedding_sphereTwo_subtype).endSide := by
  obtain ⟨Φ, hball, hend⟩ := exists_ambient_diffeomorph_twoSides_roundSphere
  exact ⟨Φ, image_sphere_eq_range_of_image_ball_eq_compactSide _ _ Φ hball, hball, hend⟩

theorem exists_ambient_diffeomorph_image_sphere_of_surjective_comp (e : S² → ℝ³)
    (φ : S² → S²) (hφ : Surjective φ) :
    (∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' S² = Set.range e) →
      ∃ Ψ : ℝ³ ≃ₘ[ℝ] ℝ³, Ψ '' S² = Set.range (e ∘ φ) := by
  rintro ⟨Φ, hΦ⟩
  exact ⟨Φ, by rw [Set.range_comp, hφ.range_eq, Set.image_univ, hΦ]⟩

end DifferentialGeometry.Topology.ThreeManifold

module

public import DifferentialGeometry.Geometry.Normal.Frame

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
open DifferentialGeometry.MetricGeometry
namespace DifferentialGeometry.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]

variable [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.MetricGeometry

open DifferentialGeometry.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]

def actualNormalChangeOperator (p x : Z) : H →L[ℝ] H :=
  normalChangeOperator (k := k) p x

theorem actualNormalChangeOperator_eq_normalChangeOperator (p x : Z) :
    actualNormalChangeOperator (k := k) p x =
      normalChangeOperator (k := k) p x := rfl

def actualNormalFrameSynthesis (p x : Z) : (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] H :=
  normalFrameSynthesis (k := k) p x

theorem actualNormalFrameSynthesis_eq_normalFrameSynthesis (p x : Z) :
    actualNormalFrameSynthesis (k := k) p x =
      normalFrameSynthesis (k := k) p x := rfl

def actualNormalFrameCoordinates (p x : Z) : H →L[ℝ] (actualZeroSetTangentSpace k Z p)ᗮ :=
  normalFrameCoordinates (k := k) p x

theorem actualNormalFrameCoordinates_eq_normalFrameCoordinates (p x : Z) :
    actualNormalFrameCoordinates (k := k) p x =
      normalFrameCoordinates (k := k) p x := rfl

theorem actualNormalChangeOperator_self (p : Z) :
    actualNormalChangeOperator (k := k) p p = ContinuousLinearMap.id ℝ H := by
  exact normalChangeOperator_self p

theorem finrank_normal
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    Module.finrank ℝ (actualZeroSetTangentSpace k Z p)ᗮ = Module.finrank ℝ H - k := by
  exact finrank_normal_orthogonal hemb p

theorem actualNormalChangeOperator_normal (p x : Z)
    (n : (actualZeroSetTangentSpace k Z p)ᗮ) :
    actualNormalChangeOperator (k := k) p x (n : H) =
      actualNormalFrameSynthesis (k := k) p x n := by
  exact normalChangeOperator_normal p x n

theorem actualNormalFrameSynthesis_range
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hi : (actualNormalChangeOperator (k := k) p x).IsInvertible) :
    LinearMap.range (actualNormalFrameSynthesis (k := k) p x).toLinearMap =
      (actualZeroSetTangentSpace k Z x)ᗮ := by
  exact normalFrameSynthesis_range hemb p x hi

theorem actualNormalFrameCoordinates_synthesis (p x : Z)
    (hi : (actualNormalChangeOperator (k := k) p x).IsInvertible)
    (n : (actualZeroSetTangentSpace k Z p)ᗮ) :
    actualNormalFrameCoordinates (k := k) p x (actualNormalFrameSynthesis (k := k) p x n) = n := by
  exact normalFrameCoordinates_synthesis p x hi n

theorem actualNormalFrameSynthesis_coordinates
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hi : (actualNormalChangeOperator (k := k) p x).IsInvertible)
    (n : H) (hn : n ∈ (actualZeroSetTangentSpace k Z x)ᗮ) :
    actualNormalFrameSynthesis (k := k) p x (actualNormalFrameCoordinates (k := k) p x n) = n := by
  exact normalFrameSynthesis_coordinates hemb p x hi n hn

def actualNormalFrameDomain (p : Z) : Set Z :=
  normalFrameDomain (k := k) p

theorem actualNormalFrameDomain_eq_normalFrameDomain (p : Z) :
    actualNormalFrameDomain (k := k) p = normalFrameDomain (k := k) p := rfl

theorem mem_actualNormalFrameDomain (p : Z) : p ∈ actualNormalFrameDomain (k := k) p := by
  exact mem_normalFrameDomain p

variable [IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z]

theorem contMDiff_actualNormalChangeOperator
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] H) ∞
      (actualNormalChangeOperator (k := k) p) :=
  contMDiff_normalChangeOperator hemb p

theorem contMDiff_actualNormalFrameSynthesis
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] H) ∞
      (actualNormalFrameSynthesis (k := k) p) :=
  contMDiff_normalFrameSynthesis hemb p

theorem contMDiffAt_actualNormalFrameCoordinates
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H))
    (p x : Z) (hi : (actualNormalChangeOperator (k := k) p x).IsInvertible) :
    ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] (actualZeroSetTangentSpace k Z p)ᗮ) ∞
      (actualNormalFrameCoordinates (k := k) p) x := by
  exact contMDiffAt_normalFrameCoordinates hemb p x hi

theorem exists_actualNormalFrame_neighbourhood
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    ∃ O : TopologicalSpace.Opens Z, p ∈ O ∧
      ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] H) ∞
        (actualNormalFrameSynthesis (k := k) p) O ∧
      ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H →L[ℝ] (actualZeroSetTangentSpace k Z p)ᗮ) ∞
        (actualNormalFrameCoordinates (k := k) p) O ∧
      ∀ x ∈ O, (actualNormalChangeOperator (k := k) p x).IsInvertible ∧
        LinearMap.range (actualNormalFrameSynthesis (k := k) p x).toLinearMap =
          (actualZeroSetTangentSpace k Z x)ᗮ ∧
        (∀ n, actualNormalFrameCoordinates (k := k) p x
          (actualNormalFrameSynthesis (k := k) p x n) = n) ∧
        ∀ n ∈ (actualZeroSetTangentSpace k Z x)ᗮ,
          actualNormalFrameSynthesis (k := k) p x
            (actualNormalFrameCoordinates (k := k) p x n) = n := by
  exact exists_normalFrame_neighbourhood hemb p

theorem isOpen_actualNormalFrameDomain
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    IsOpen (actualNormalFrameDomain (k := k) p) := by
  exact isOpen_normalFrameDomain hemb p

def actualNormalFrameHomeomorph
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    {yn : Z × H | yn.1 ∈ actualNormalFrameDomain (k := k) p ∧
      yn.2 ∈ (actualZeroSetTangentSpace k Z yn.1)ᗮ} ≃ₜ
        actualNormalFrameDomain (k := k) p × (actualZeroSetTangentSpace k Z p)ᗮ where
  toFun := (DifferentialGeometry.Geometry.normalFrameHomeomorph hemb p).toFun
  invFun := (DifferentialGeometry.Geometry.normalFrameHomeomorph hemb p).invFun
  left_inv := (DifferentialGeometry.Geometry.normalFrameHomeomorph hemb p).left_inv
  right_inv := (DifferentialGeometry.Geometry.normalFrameHomeomorph hemb p).right_inv
  continuous_toFun := (DifferentialGeometry.Geometry.normalFrameHomeomorph hemb p).continuous_toFun
  continuous_invFun := (DifferentialGeometry.Geometry.normalFrameHomeomorph hemb p).continuous_invFun

theorem actualNormalFrameHomeomorph_eq_normalFrameHomeomorph
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p : Z) :
    actualNormalFrameHomeomorph hemb p =
      DifferentialGeometry.Geometry.normalFrameHomeomorph hemb p := rfl

theorem contMDiffOn_actualNormalFrame_transition
    (hemb : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : Z → H)) (p q : Z) :
    ContMDiffOn 𝓘(ℝ, Fin k → ℝ)
      𝓘(ℝ, (actualZeroSetTangentSpace k Z p)ᗮ →L[ℝ] (actualZeroSetTangentSpace k Z q)ᗮ) ∞
      (fun x => (actualNormalFrameCoordinates (k := k) q x).comp
        (actualNormalFrameSynthesis (k := k) p x))
      (actualNormalFrameDomain (k := k) p ∩ actualNormalFrameDomain (k := k) q) := by
  exact contMDiffOn_normalFrame_transition hemb p q

end DifferentialGeometry.MetricGeometry

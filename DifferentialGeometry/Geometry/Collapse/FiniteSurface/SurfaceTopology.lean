module

public import DifferentialGeometry.Geometry.Comparison.SurfaceFlatOrPositiveApplications
public import DifferentialGeometry.Geometry.Curvature.Surface.PeriodicGaussBonnetBinding
public import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectional
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.DistanceLevelCircle
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner
public import DifferentialGeometry.Geometry.Comparison.Distortion

public section

set_option autoImplicit false

noncomputable section

section ClosedSurfaceTypeApplications

open DifferentialGeometry.RicciFlow

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionTwo
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem not_nonempty_diffeomorph_torus_sphere :
    ¬ Nonempty (T2 ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), 𝓡 2⟯ S2) := by
  rintro ⟨Φ⟩
  have :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  have : Nonempty S2 := ConnectedSpace.toNonempty
  let x : S2 := Classical.arbitrary _
  obtain ⟨v, w, hvw⟩ :=
    exists_linearIndependent_pair_of_finrank_eq_two (I := 𝓡 2) finrank_euclideanSpace_fin x
  have hflat :=
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_zero_of_diffeomorph_addCircle_prod
      finrank_euclideanSpace_fin (DifferentialGeometry.Geometry.Metric.Approximation.toMetric2 roundTwoSphereShrinkerMetric)
      le_rfl Φ
      (fun y a b => (DifferentialGeometry.Geometry.Metric.Approximation.sectionalCurvature_toMetric2 roundTwoSphereShrinkerMetric y a b).symm ▸
        DifferentialGeometry.Geometry.Metric.Approximation.sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero
          roundTwoSphereShrinkerMetric Comparison.roundTwoSphereShrinkerMetric_sectionalBoundedBelow_zero y a b)
  exact (DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric_sectionalCurvature_pos x hvw).ne' (hflat x v w)

omit [IsManifold (𝓡 2) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z] in
theorem finiteSurface_not_sphere_and_torus :
    ¬ (Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) ∧
      Nonempty (Z ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ T2)) := by
  rintro ⟨⟨Φ⟩, ⟨Ψ⟩⟩
  exact not_nonempty_diffeomorph_torus_sphere ⟨Ψ.symm.trans Φ⟩

end DifferentialGeometry.Geometry.Collapse

end ClosedSurfaceTypeApplications

section DistanceLevelSphereJordan

open Bundle Manifold Set Metric Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞}

theorem sphere_jordan_of_farPoint
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 24000000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 9) :
    frontier (closedBall z₀ a) = sphere z₀ a ∧ IsPathConnected (sphere z₀ a) ∧
      ∃ c : Circle → M, Continuous c ∧ Injective c ∧ range c = sphere z₀ a := by
  have hδ1 : δ ≤ 1 / 9600 := hδ'.trans (by norm_num)
  exact ⟨frontier_closedBall_eq_sphere_of_farPoint g hr hnorm hsec hδ hδ1 hq0 hqnn hdist hdense
      ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    isPathConnected_sphere_of_farPoint g hr hnorm hsec hδ hδ1 hq0 hqnn hdist hdense ha,
    exists_circle_range_eq_sphere_of_farPoint g hr hnorm hsec hdim hδ hδ' hq0 hqnn hdist hdense ha⟩
end DifferentialGeometry.Geometry.Collapse

end DistanceLevelSphereJordan

section TranslationExclusion

open Set Metric
namespace DifferentialGeometry.Geometry.Collapse

variable {Z : Type*} [PseudoMetricSpace Z]

theorem two_mul_le_three_mul_of_translation {z₀ : Z} {q : Z → ℝ} {δ s : ℝ} (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hs : 0 ≤ s) (hs10 : s ≤ 10) {γ : ℝ → Z} (hγ0 : γ 0 = z₀)
    (hγ : ∀ t ∈ Icc 0 (2 * s), ∀ t' ∈ Icc 0 (2 * s), dist (γ t) (γ t') = |t - t'|)
    (τ : Z ≃ᵢ Z) (hτ0 : τ z₀ = γ s) (hτs : τ (γ s) = γ (2 * s)) :
    2 * s ≤ 3 * δ := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * s) := ⟨le_refl 0, by linarith⟩
  have hs' : s ∈ Icc 0 (2 * s) := ⟨hs, by linarith⟩
  have h2s : 2 * s ∈ Icc 0 (2 * s) := ⟨by linarith, le_refl _⟩
  have hda : dist z₀ (γ s) = s := by
    rw [← hγ0, hγ 0 h0 s hs', zero_sub, abs_neg, abs_of_nonneg hs]
  have hdb : dist z₀ (γ (2 * s)) = 2 * s := by
    rw [← hγ0, hγ 0 h0 (2 * s) h2s, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  set p := τ.symm z₀
  have hp : dist z₀ p = s := by
    rw [← τ.dist_eq z₀ p, hτ0, show τ p = z₀ from τ.apply_symm_apply z₀, dist_comm, hda]
  have hpa : dist p (γ s) = 2 * s := by
    rw [← τ.dist_eq p (γ s), show τ p = z₀ from τ.apply_symm_apply z₀, hτs, hdb]
  have := DifferentialGeometry.Geometry.dist_le_three_mul_of_level hq0 hqnn hdist hs10 hp hda
  rwa [hpa] at this

theorem false_of_translation_of_lt {z₀ : Z} {q : Z → ℝ} {δ : ℝ} (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hδ : δ < 5 / 3) {γ : ℝ → Z} (hγ0 : γ 0 = z₀)
    (hγ : ∀ t ∈ Icc 0 5, ∀ t' ∈ Icc 0 5, dist (γ t) (γ t') = |t - t'|)
    (τ : Z ≃ᵢ Z) (hτ0 : τ z₀ = γ (5 / 2)) (hτs : τ (γ (5 / 2)) = γ 5) : False := by
  have h5 : (2 : ℝ) * (5 / 2) = 5 := by norm_num
  have h := two_mul_le_three_mul_of_translation (s := 5 / 2) hq0 hqnn hdist (by norm_num)
    (by norm_num) hγ0 (by rw [h5]; exact hγ) τ hτ0 (by rw [h5]; exact hτs)
  linarith

end DifferentialGeometry.Geometry.Collapse

end TranslationExclusion

end

module

public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Analysis.Asymptotics.CurvatureScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison

def curvatureScale (L ε : ℝ) : ℝ :=
  if ε = 0 then L else min L (Real.sqrt ε)⁻¹

theorem curvatureScale_le (L ε : ℝ) : curvatureScale L ε ≤ L := by
  unfold curvatureScale
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem le_inv_sq_curvatureScale {L ε : ℝ} (hε : 0 ≤ ε) (hH : 0 < curvatureScale L ε) :
    ε ≤ (curvatureScale L ε ^ 2)⁻¹ := by
  unfold curvatureScale at hH ⊢
  split_ifs with h0
  · rw [h0]
    positivity
  · simp only [h0, ↓reduceIte] at hH
    have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm h0)
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
    have hle : min L (Real.sqrt ε)⁻¹ ≤ (Real.sqrt ε)⁻¹ := min_le_right _ _
    have hsq : min L (Real.sqrt ε)⁻¹ ^ 2 ≤ ((Real.sqrt ε)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hH.le hle 2
    have hinv : ((Real.sqrt ε)⁻¹) ^ 2 = ε⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hε]
    rw [hinv] at hsq
    calc ε = (ε⁻¹)⁻¹ := (inv_inv ε).symm
      _ ≤ (min L (Real.sqrt ε)⁻¹ ^ 2)⁻¹ := inv_anti₀ (pow_pos hH 2) hsq

theorem exists_curvature_scale_of_tendsto {L ε : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hε0 : ∀ i, 0 ≤ ε i) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ Hs : ℕ → ℝ, Tendsto Hs atTop atTop ∧ (∀ i, Hs i ≤ L i) ∧
      ∀ i, 0 < Hs i → ε i ≤ (Hs i ^ 2)⁻¹ :=
  DifferentialGeometry.Analysis.exists_tendsto_atTop_le_and_inv_sq_le
    (l := atTop) hL hε0 hε

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)]

theorem exists_curvature_scale_of_ball_lower_bounds (g : ∀ i, SmoothRiemannianMetric I (X i))
    (p : ∀ i, X i) {L ε : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hε0 : ∀ i, 0 ≤ ε i)
    (hε : Tendsto ε atTop (𝓝 0))
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      Riemannian.SectionalBoundedBelowAt (g i) y (-ε i)) :
    ∃ Hs : ℕ → ℝ, Tendsto Hs atTop atTop ∧ (∀ i, Hs i ≤ L i) ∧
      ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (Hs i),
        Riemannian.SectionalBoundedBelowAt (g i) y (-(Hs i ^ 2)⁻¹) := by
  obtain ⟨Hs, hHs, hHL, hHε⟩ :=
    DifferentialGeometry.Analysis.exists_tendsto_atTop_le_and_inv_sq_le (l := atTop) hL hε0 hε
  refine ⟨Hs, hHs, hHL, fun i y hy => ?_⟩
  by_cases hpos : 0 < Hs i
  · exact (hsec i y (riemannianBallOf_mono (g i) (p i) (hHL i) hy)).mono
      (neg_le_neg (hHε i hpos))
  · exfalso
    have hy' : riemannianEDistOf (I := I) (g i) (p i) y < ENNReal.ofReal (Hs i) := hy
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hpos)] at hy'
    exact ENNReal.not_lt_zero hy'

end DifferentialGeometry.Geometry.Comparison

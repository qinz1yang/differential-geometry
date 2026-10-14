import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBounds
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions (three_bivector_quadratic_realized)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem secLower_iff_le_leastCurvatureOperatorEigenvalueAt
    (g : SmoothRiemannianMetric I3 M)
    (hdim : Module.finrank ℝ ThreeSpace = 3) (c : ℝ) (U : Set M) :
    SecLower g c U ↔ ∀ x ∈ U, c ≤
      leastCurvatureOperatorEigenvalueAt (I := I3) g x
        (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x) := by
  constructor
  · intro h x hx
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I3) g x hdim
    obtain ⟨cvec, hid, hop⟩ :=
      exists_leastCurvatureOperatorEigenvalueAt_rayleigh_minimizer
        (I := I3) g x basis horth
        (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x)
    obtain ⟨a, b, hgram, hval⟩ :=
      three_bivector_quadratic_realized (I := I3) g x hdim
        (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x) cvec
        (fun i => basis (bivectorIndex3 i).1) (fun i => basis (bivectorIndex3 i).2)
    rw [hid] at hgram
    have hsec : c * (g.inner x a a * g.inner x b b - (g.inner x a b) ^ 2) ≤
        metricRm04StandardAt (I := I3) (M := M) g x a b b a := h x hx a b
    have hval' : metricRm04StandardAt (I := I3) (M := M) g x a b b a =
        algebraicCurvatureOperatorQuadraticEval (I := I3) (M := M)
          (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x) cvec
          (fun i => basis (bivectorIndex3 i).1) (fun i => basis (bivectorIndex3 i).2) := by
      simpa only [metricRm04StandardAt, metricAlgebraicCurvatureTensorAt_coe] using hval
    rw [hval', hop, hgram, mul_one] at hsec
    exact hsec
  · intro h x hx v w
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I3) g x hdim
    have hray := leastCurvatureOperatorEigenvalueAt_mul_identity_le (I := I3) g x basis
      horth (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x)
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ => v) (fun _ => w)
    have hnn := algebraicCurvatureIdentityQuadraticEval_nonneg (I := I3) g x
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ => v) (fun _ => w) basis horth
    have hle := (mul_le_mul_of_nonneg_right (h x hx) hnn).trans hray
    have hmain : c * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := I3) (M := M) g x v w w v := by
      simpa only [algebraicCurvatureIdentityQuadraticEval,
      algebraicCurvatureOperatorQuadraticEval, Fin.sum_univ_one, one_mul,
      metricAlgebraicCurvatureTensorAt_coe, metricRm04StandardAt, metricRm04StandardAt_apply,
      g.symm x w v, ← pow_two, one_pow] using hle
    exact hmain

omit [SigmaCompactSpace M] in
theorem secLower_iff_curvatureOperatorLowerBoundAt
    (g : SmoothRiemannianMetric I3 M)
    (hdim : Module.finrank ℝ ThreeSpace = 3) (c : ℝ) (U : Set M) :
    SecLower g c U ↔ ∀ x ∈ U, curvatureOperatorLowerBoundAt (I := I3) g x
      (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x) (-c) := by
  rw [secLower_iff_le_leastCurvatureOperatorEigenvalueAt g hdim c U]
  constructor
  · intro h x hx
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I3) g x hdim
    refine (curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
      (I := I3) g x basis horth
      (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x) (-c)).mpr ?_
    linarith [h x hx]
  · intro h x hx
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I3) g x hdim
    have hle := (curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
      (I := I3) g x basis horth
      (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g x) (-c)).mp
      (h x hx)
    linarith [hle]

omit [SigmaCompactSpace M] in
theorem secLower_scaleMetric_iff {a c : ℝ} (ha : 0 < a)
    (g : SmoothRiemannianMetric I3 M) (U : Set M) :
    SecLower (scaleMetric (I := I3) a ha g) c U ↔ SecLower g (c * a) U := by
  constructor
  · intro h x hx v w
    have hh : c * (a * g.inner x v v * (a * g.inner x w w) - (a * g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := I3) (M := M) (scaleMetric (I := I3) a ha g)
          x v w w v := h x hx v w
    rw [metricRmStandard_scale (I := I3) a ha g x v w w v] at hh
    have hmul : a * (c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)) ≤
        a * metricRm04StandardAt (I := I3) (M := M) g x v w w v := by
      nlinarith [hh]
    have hgoal : c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := I3) (M := M) g x v w w v :=
      le_of_mul_le_mul_left hmul ha
    exact hgoal
  · intro h x hx v w
    have hh : c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := I3) (M := M) g x v w w v := h x hx v w
    have hmul := mul_le_mul_of_nonneg_right hh ha.le
    have hgoal : c * (a * g.inner x v v * (a * g.inner x w w) - (a * g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := I3) (M := M) (scaleMetric (I := I3) a ha g)
          x v w w v := by
      rw [metricRmStandard_scale (I := I3) a ha g x v w w v]
      nlinarith [hmul]
    exact hgoal

omit [SigmaCompactSpace M] in
theorem secLower_of_scaleInvariant_lower_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D)
    {x : M} {t c C : ℝ} {U : Set M} (hQ : 0 < S.scalar t x) (hc : C⁻¹ ≤ c)
    (h : ∀ y ∈ U, c ≤ leastCurvatureOperatorEigenvalueAt (I := I3)
      (scaleMetric (I := I3) (S.scalar t x) hQ (S.base.metric t)) y
      (metricAlgebraicCurvatureTensorAt (I := I3) (M := M)
        (scaleMetric (I := I3) (S.scalar t x) hQ (S.base.metric t)) y)) :
    SecLower (S.base.metric t) (C⁻¹ * S.scalar t x) U := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hscaled : SecLower
      (scaleMetric (I := I3) (S.scalar t x) hQ (S.base.metric t)) c U :=
    (secLower_iff_le_leastCurvatureOperatorEigenvalueAt
      (scaleMetric (I := I3) (S.scalar t x) hQ (S.base.metric t)) hdim c U).mpr h
  have hunscaled : SecLower (S.base.metric t) (c * S.scalar t x) U :=
    (secLower_scaleMetric_iff hQ (S.base.metric t) U).mp hscaled
  exact hunscaled.mono (mul_le_mul_of_nonneg_right hc hQ.le)

omit [SigmaCompactSpace M] in
theorem canonicalAlternative_positive_of_scaleInvariant_lower_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D)
    {eps C : ℝ} {x : M} {t : ℝ} {U : Set M}
    (hwhole : U = connectedComponent x) (data : PositiveComponent U)
    {c : ℝ} (hQ : 0 < S.scalar t x) (hc : C⁻¹ ≤ c)
    (h : ∀ y ∈ U, c ≤ leastCurvatureOperatorEigenvalueAt (I := I3)
      (scaleMetric (I := I3) (S.scalar t x) hQ (S.base.metric t)) y
      (metricAlgebraicCurvatureTensorAt (I := I3) (M := M)
        (scaleMetric (I := I3) (S.scalar t x) hQ (S.base.metric t)) y)) :
    Nonempty (CanonicalAlternative S eps C x t U) :=
  ⟨CanonicalAlternative.positive hwhole data
    (secLower_of_scaleInvariant_lower_bound S hQ hc h)⟩

private theorem shifted_form_gram_contraction_nonneg
    (a b c A B C : ℝ) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgram : 0 ≤ A * B - C ^ 2)
    (hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * c + t ^ 2 * b) :
    0 ≤ a * B + b * A - 2 * c * C := by
  by_cases hB0 : B = 0
  · rw [hB0, mul_zero] at hgram
    have hC0 : C = 0 := by nlinarith only [hgram]
    simpa only [hB0, hC0, mul_zero, zero_add, sub_zero] using mul_nonneg hb hA
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have h := mul_nonneg (hquad (-(C / B))) (sq_nonneg B)
    have heq : (a + 2 * (-(C / B)) * c + (-(C / B)) ^ 2 * b) * B ^ 2
        = a * B ^ 2 - 2 * c * C * B + b * C ^ 2 := by
      field_simp [hB0] <;> ring
    rw [heq] at h
    have hsum := add_nonneg h (mul_nonneg hb hgram)
    have hid : (a * B ^ 2 - 2 * c * C * B + b * C ^ 2) + b * (A * B - C ^ 2)
        = B * (a * B + b * A - 2 * c * C) := by ring
    rw [hid] at hsum
    exact nonneg_of_mul_nonneg_right hsum hBpos

omit [SigmaCompactSpace M] in
theorem secLower_of_ricci_lower_bound_of_scalar_upper
    (g : SmoothRiemannianMetric I3 M) (hdim : Module.finrank ℝ ThreeSpace = 3)
    {rho S₀ : ℝ} {U : Set M}
    (hric : ∀ y ∈ U, ∀ v : TangentSpace I3 y,
      rho * g.inner y v v ≤ ricciTensor (I := I3) g y v v)
    (hscal : ∀ y ∈ U, metricScalarAt (I := I3) (M := M) g y ≤ S₀) :
    SecLower g (2 * rho - S₀ / 2) U := by
  intro y hy v w
  have hR : metricScalarAt (I := I3) (M := M) g y ≤ S₀ := hscal y hy
  have hA : 0 ≤ g.inner y v v := inner_self_nonneg (I := I3) g y v
  have hB : 0 ≤ g.inner y w w := inner_self_nonneg (I := I3) g y w
  have hgram : 0 ≤ g.inner y v v * g.inner y w w - g.inner y v w ^ 2 :=
    sub_nonneg.mpr
      (DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
        (I := I3) g y v w)
  have hb : 0 ≤ ricciTensor (I := I3) g y w w - rho * g.inner y w w :=
    sub_nonneg.mpr (hric y hy w)
  have hquad : ∀ t : ℝ, 0 ≤ (ricciTensor (I := I3) g y v v - rho * g.inner y v v)
      + 2 * t * (ricciTensor (I := I3) g y v w - rho * g.inner y v w)
      + t ^ 2 * (ricciTensor (I := I3) g y w w - rho * g.inner y w w) := by
    intro t
    have hexp : ricciTensor (I := I3) g y (v + t • w) (v + t • w)
        - rho * g.inner y (v + t • w) (v + t • w)
        = (ricciTensor (I := I3) g y v v - rho * g.inner y v v)
          + 2 * t * (ricciTensor (I := I3) g y v w - rho * g.inner y v w)
          + t ^ 2 * (ricciTensor (I := I3) g y w w - rho * g.inner y w w) := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.symm y w v,
        ricciTensor_symm (I := I3) g y w v]
      ring
    rw [← hexp]
    exact sub_nonneg.mpr (hric y hy (v + t • w))
  have hspart : 0 ≤ (ricciTensor (I := I3) g y v v - rho * g.inner y v v) * g.inner y w w
      + (ricciTensor (I := I3) g y w w - rho * g.inner y w w) * g.inner y v v
      - 2 * (ricciTensor (I := I3) g y v w - rho * g.inner y v w) * g.inner y v w :=
    shifted_form_gram_contraction_nonneg _ _ _ _ _ _ hb hA hB hgram hquad
  have hRm := metricRm04StdAt_eq_ricci3 (I := I3) (M := M) g y hdim v w w v
  have hRic (a b : TangentSpace I3 y) : metricRicciAt (I := I3) (M := M) g y (vec2 a b)
      = ricciTensor (I := I3) g y a b := metricRicciAt_apply_eq_ricciTensor (I := I3) g y a b
  simp only [hRic] at hRm
  rw [g.symm y w v, ricciTensor_symm (I := I3) g y w v] at hRm
  change (2 * rho - S₀ / 2) * (g.inner y v v * g.inner y w w - g.inner y v w ^ 2) ≤
    metricRm04StandardAt (I := I3) (M := M) g y v w w v
  rw [hRm]
  nlinarith only [hspart, mul_nonneg (sub_nonneg.mpr hR) hgram]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem scalar_nonneg_of_secLower_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D)
    {t : ℝ} {U : Set M} (hsec : SecLower (S.base.metric t) 0 U)
    {x : M} (hx : x ∈ U) :
    0 ≤ S.scalar t x := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hnonnegative : curvatureOperatorLowerBoundAt (I := I3) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I3) (S.base.metric t) x⟩ 0 := by
    simpa only [neg_zero, metricAlgebraicCurvatureTensorAt, SolutionFamily.rm04,
      metricRm04_apply] using
      (secLower_iff_curvatureOperatorLowerBoundAt (S.base.metric t) hdim 0 U).mp hsec x hx
  have hroot := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (I := I3) S hdim t x hnonnegative
  have hproduct : 0 ≤ Real.sqrt 3 * S.scalar t x := (Real.sqrt_nonneg _).trans hroot
  exact nonneg_of_mul_nonneg_right hproduct (Real.sqrt_pos.mpr (by norm_num))

omit [SigmaCompactSpace M] in
theorem rmNormSq_le_of_secLower_zero_of_scalar_le
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D)
    {t B : ℝ} {U : Set M} (hsec : SecLower (S.base.metric t) 0 U)
    {x : M} (hx : x ∈ U) (hscalar : S.scalar t x ≤ B) :
    FlowMetricBall.rmNormSq (I := I3) S t x ≤ 3 * B ^ 2 := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hnonnegative : curvatureOperatorLowerBoundAt (I := I3) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I3) (S.base.metric t) x⟩ 0 := by
    simpa only [neg_zero, metricAlgebraicCurvatureTensorAt, SolutionFamily.rm04,
      metricRm04_apply] using
      (secLower_iff_curvatureOperatorLowerBoundAt (S.base.metric t) hdim 0 U).mp hsec x hx
  have hroot := (sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (I := I3) S hdim t x hnonnegative).trans
    (mul_le_mul_of_nonneg_left hscalar (Real.sqrt_nonneg 3))
  calc
    _ ≤ (Real.sqrt 3 * B) ^ 2 := (Real.sqrt_le_iff.mp hroot).2
    _ = 3 * B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section
set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M]

theorem exists_pos_secLower_of_compact_positive_sectional
    (g : SmoothRiemannianMetric I3 M) (hsec : HasPositiveSectionalCurvature g) :
    ∃ c : ℝ, 0 < c ∧ SecLower g c univ := by
  obtain ⟨c, hc, hbound⟩ := hsec.exists_uniform_sectional_quotient_bound
  refine ⟨c, hc, ?_⟩
  intro x _hx u v
  change c * (g.inner x u u * g.inner x v v - g.inner x u v ^ 2) ≤
    metricRm04StandardAt g x u v v u
  by_cases hlin : LinearIndependent ℝ ![u, v]
  · exact (le_div_iff₀ (gram_determinant_pos g x u v hlin)).mp (hbound x u v hlin)
  · rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g x u v hlin]
    have hgram : g.inner x u u * g.inner x v v - g.inner x u v ^ 2 = 0 := by
      by_cases hu : u = 0
      · simp [hu]
      · rw [LinearIndependent.pair_iff' hu] at hlin
        push Not at hlin
        obtain ⟨a, rfl⟩ := hlin
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
    rw [hgram, mul_zero]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end

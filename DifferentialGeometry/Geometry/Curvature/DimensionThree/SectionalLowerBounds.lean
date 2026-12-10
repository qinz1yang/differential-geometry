module

public import DifferentialGeometry.Analysis.Matrix.PosSemidefTrace
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBounds
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Curvature.DimensionThree (three_bivector_quadratic_realized)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem secLower_iff_le_leastCurvatureOperatorEigenvalueAt
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hdim : Module.finrank ℝ ThreeSpace = 3) (c : ℝ) (U : Set M) :
    SecLower g c U ↔ ∀ x ∈ U, c ≤
      leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x
        (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x) := by
  constructor
  · intro h x hx
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x hdim
    obtain ⟨cvec, hid, hop⟩ :=
      exists_leastCurvatureOperatorEigenvalueAt_rayleigh_minimizer
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x basis horth
        (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x)
    obtain ⟨a, b, hgram, hval⟩ :=
      three_bivector_quadratic_realized (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x hdim
        (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x) cvec
        (fun i => basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (fun i => basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
    rw [hid] at hgram
    have hsec : c * (g.inner x a a * g.inner x b b - (g.inner x a b) ^ 2) ≤
        metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x a b b a := h x hx a b
    have hval' : metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x a b b a =
        algebraicCurvatureOperatorQuadraticEval (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
          (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x) cvec
          (fun i => basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (fun i => basis (Analysis.LinearAlgebra.bivectorIndex3 i).2) := by
      simpa only [metricRm04StandardAt, metricAlgebraicCurvatureTensorAt_coe] using hval
    rw [hval', hop, hgram, mul_one] at hsec
    exact hsec
  · intro h x hx v w
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x hdim
    have hray := leastCurvatureOperatorEigenvalueAt_mul_identity_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x basis
      horth (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x)
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ => v) (fun _ => w)
    have hnn := algebraicCurvatureIdentityQuadraticEval_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ => v) (fun _ => w) basis horth
    have hle := (mul_le_mul_of_nonneg_right (h x hx) hnn).trans hray
    have hmain : c * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x v w w v := by
      simpa only [algebraicCurvatureIdentityQuadraticEval,
      algebraicCurvatureOperatorQuadraticEval, Fin.sum_univ_one, one_mul,
      metricAlgebraicCurvatureTensorAt_coe, metricRm04StandardAt, metricRm04StandardAt_apply,
      g.symm x w v, ← pow_two, one_pow] using hle
    exact hmain

omit [T2Space M] [SigmaCompactSpace M] in
theorem sectionalCurvature_nonneg_of_secLower_zero
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (h : SecLower g 0 Set.univ) : HasNonnegativeSectionalCurvature g := by
  apply (hasNonnegativeSectionalCurvature_iff g).mpr
  intro x v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using h x (Set.mem_univ x) v w

omit [SigmaCompactSpace M] in
theorem secLower_iff_curvatureOperatorLowerBoundAt
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hdim : Module.finrank ℝ ThreeSpace = 3) (c : ℝ) (U : Set M) :
    SecLower g c U ↔ ∀ x ∈ U, curvatureOperatorLowerBoundAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x) (-c) := by
  rw [secLower_iff_le_leastCurvatureOperatorEigenvalueAt g hdim c U]
  constructor
  · intro h x hx
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x hdim
    refine (curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x basis horth
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x) (-c)).mpr ?_
    linarith [h x hx]
  · intro h x hx
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x hdim
    have hle := (curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x basis horth
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x) (-c)).mp
      (h x hx)
    linarith [hle]

omit [SigmaCompactSpace M] in
theorem secLower_scaleMetric_iff {a c : ℝ} (ha : 0 < a)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (U : Set M) :
    SecLower (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g) c U ↔ SecLower g (c * a) U := by
  constructor
  · intro h x hx v w
    have hh : c * (a * g.inner x v v * (a * g.inner x w w) - (a * g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g)
          x v w w v := h x hx v w
    rw [DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g x v w w v] at hh
    have hmul : a * (c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)) ≤
        a * metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x v w w v := by
      nlinarith [hh]
    have hgoal : c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x v w w v :=
      le_of_mul_le_mul_left hmul ha
    exact hgoal
  · intro h x hx v w
    have hh : c * a * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x v w w v := h x hx v w
    have hmul := mul_le_mul_of_nonneg_right hh ha.le
    have hgoal : c * (a * g.inner x v v * (a * g.inner x w w) - (a * g.inner x v w) ^ 2) ≤
        metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g)
          x v w w v := by
      rw [DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha g x v w w v]
      nlinarith [hmul]
    exact hgoal

omit [SigmaCompactSpace M] in
theorem secLower_of_ricci_lower_bound_of_scalar_upper
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (hdim : Module.finrank ℝ ThreeSpace = 3)
    {rho S₀ : ℝ} {U : Set M}
    (hric : ∀ y ∈ U, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      rho * g.inner y v v ≤ ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v v)
    (hscal : ∀ y ∈ U, metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g y ≤ S₀) :
    SecLower g (2 * rho - S₀ / 2) U := by
  intro y hy v w
  have hR : metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g y ≤ S₀ := hscal y hy
  have hA : 0 ≤ g.inner y v v := Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v
  have hB : 0 ≤ g.inner y w w := Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y w
  have hgram : 0 ≤ g.inner y v v * g.inner y w w - g.inner y v w ^ 2 :=
    sub_nonneg.mpr
      (DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v w)
  have hb : 0 ≤ ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y w w - rho * g.inner y w w :=
    sub_nonneg.mpr (hric y hy w)
  have hquad : ∀ t : ℝ, 0 ≤ (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v v - rho * g.inner y v v)
      + 2 * t * (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v w - rho * g.inner y v w)
      + t ^ 2 * (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y w w - rho * g.inner y w w) := by
    intro t
    have hexp : ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y (v + t • w) (v + t • w)
        - rho * g.inner y (v + t • w) (v + t • w)
        = (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v v - rho * g.inner y v v)
          + 2 * t * (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v w - rho * g.inner y v w)
          + t ^ 2 * (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y w w - rho * g.inner y w w) := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.symm y w v,
        ricciTensor_symm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y w v]
      ring
    rw [← hexp]
    exact sub_nonneg.mpr (hric y hy (v + t • w))
  have hspart : 0 ≤ (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v v - rho * g.inner y v v) * g.inner y w w
      + (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y w w - rho * g.inner y w w) * g.inner y v v
      - 2 * (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y v w - rho * g.inner y v w) * g.inner y v w :=
    DifferentialGeometry.Analysis.Matrix.trace_mul_nonneg_of_posSemidef hb hA hB hgram hquad
  have hRm := metricRm04StdAt_eq_ricci3 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g y hdim v w w v
  have hRic (a b : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) : metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g y (vec2 a b)
      = ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y a b := metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y a b
  simp only [hRic] at hRm
  rw [g.symm y w v, ricciTensor_symm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y w v] at hRm
  change (2 * rho - S₀ / 2) * (g.inner y v v * g.inner y w w - g.inner y v w ^ 2) ≤
    metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g y v w w v
  rw [hRm]
  nlinarith only [hspart, mul_nonneg (sub_nonneg.mpr hR) hgram]

end DifferentialGeometry.Geometry.Curvature.DimensionThree

section
set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]

theorem exists_pos_secLower_of_compact_positive_sectional
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (hsec : HasPositiveSectionalCurvature g) :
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

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end

end

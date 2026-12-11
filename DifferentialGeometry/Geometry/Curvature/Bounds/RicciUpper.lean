module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
public import DifferentialGeometry.Geometry.Curvature.Algebraic.RicciBounds

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [CompleteSpace E] [SigmaCompactSpace M] in
private theorem vec4_eq_vecFin {x : M} (a b c d : TangentSpace I x) :
    vec4 (I := I) a b c d = ![a, b, c, d] := by
  funext i; fin_cases i <;> rfl

omit [SigmaCompactSpace M] in
theorem metricRicciAt_le_half_metricScalarAt_of_unit_of_curvatureOperatorNonnegative
    (g : SmoothRiemannianMetric I M) (x : M)
    (hR : metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (u : TangentSpace I x) (hu : g.inner x u u = 1) :
    0 ≤ metricRicciAt (I := I) (M := M) g x (vec2 u u) ∧
      metricRicciAt (I := I) (M := M) g x (vec2 u u) ≤
        metricScalarAt (I := I) (M := M) g x / 2 := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x)
      _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  have huInner : Inner.inner Real u u = 1 := by
    calc
      Inner.inner Real u u = D.inner u u :=
        DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D u u
      _ = g.inner x u u :=
        DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
          (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) u u
      _ = 1 := hu
  have huON : Orthonormal Real ((↑) : ({u} : Set (TangentSpace I x)) →
      TangentSpace I x) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : TangentSpace I x) = u := i.2
    have hj : (j : TangentSpace I x) = u := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    rw [hi, hj, huInner, ite_eq_left hij]
  obtain ⟨s, orthBasis, hus, horthBasis⟩ := huON.exists_orthonormalBasis_extension
  let basis := orthBasis.toBasis
  let iu : s := ⟨u, hus (Set.mem_singleton u)⟩
  have hbasis (i : s) : basis i = (i : TangentSpace I x) := by
    exact congrFun horthBasis i
  have hbu : basis iu = u := by rw [hbasis]
  have hON : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0 := by
    intro i j
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x)]
    change D.inner (basis i) (basis j) = _
    rw [← DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D]
    exact orthonormal_iff_ite.mp orthBasis.orthonormal i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := s)) := by
    have h := metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  let K := metricCurvatureSections (I := I) (M := M) g
  have hLower : Rm04LowersRm13At (I := I) g x
      (metricRm13 (I := I) (M := M) g x)
      (metricRm04 (I := I) (M := M) g x) :=
    rm04LowersRm13At_of_realizes (I := I) g
      (metricCov (I := I) (M := M) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.rm13Realizes K.rm04Realizes x
  have hRicTrace : ∀ i j,
      metricRicciAt (I := I) (M := M) g x
          (vec2 (basis i) (basis j)) =
        ∑ a, metricRm04At (I := I) (M := M) g x
          (vec4 (basis a) (basis i) (basis j) (basis a)) := by
    intro i j
    simpa using ricci_apply_eq_sum_riemannCurvature_diag_of_orthonormal
      (I := I) (M := M) g basis
      (metricRicci (I := I) (M := M) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.ricciRealizes hLower hON i j
  have hscalar : metricScalarAt (I := I) (M := M) g x =
      ∑ i, metricRicciAt (I := I) (M := M) g x
        (vec2 (basis i) (basis i)) := by
    calc
      metricScalarAt (I := I) (M := M) g x =
          DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g
            (metricRicciAt (I := I) (M := M) g x) :=
        metricScalarAt_def (I := I) g x
      _ = ∑ i, metricRicciAt (I := I) (M := M) g x
          (vec2 (basis i) (basis i)) := by
        rw [DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis
          (I := I) g basis (identityInvMetric (Idx := s)) hinv]
        simp [identityInvMetric, diagonalInvMetric]
  let R : MultilinearMap (RingHom.id Real) (fun _ : Fin 4 => TangentSpace I x) Real :=
    (metricRm04At (I := I) (M := M) g x).toMultilinearMap
  have hRform : IsAlgCurvForm (fun a b c d => R ![a, b, c, d]) := by
    have h := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (M := M) g x)
    have hfun : (fun a b c d =>
        tensor04StandardAt (I := I) (M := M)
          (metricRm04At (I := I) (M := M) g x) a b c d) =
        (fun a b c d => metricRm04At (I := I) (M := M) g x
          ![a, b, c, d]) := by
      funext a b c d
      change metricRm04At (I := I) (M := M) g x
          (vec4 (I := I) a b c d) =
        metricRm04At (I := I) (M := M) g x ![a, b, c, d]
      rw [vec4_eq_vecFin]
    change IsAlgCurvForm (fun a b c d =>
      tensor04StandardAt (I := I) (M := M)
        (metricRm04At (I := I) (M := M) g x) a b c d) at h
    rw [hfun] at h
    exact h
  have hnonneg : ∀ (n : Nat) (c : Fin n → Real)
      (v w : Fin n → TangentSpace I x),
      0 ≤ ∑ i, ∑ j, c i * c j * R ![v i, w i, w j, v j] := by
    intro n c v w
    have h := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (M := M) g x).mp hR n c v w
    have hsum : (∑ i, ∑ j, c i * c j *
        metricRm04StandardAt (I := I) (M := M) g x
          (v i) (w i) (w j) (v j)) =
        ∑ i, ∑ j, c i * c j *
          metricRm04At (I := I) (M := M) g x
            ![v i, w i, w j, v j] := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [metricRm04StandardAt_apply, vec4_eq_vecFin]
    rw [hsum] at h
    change 0 ≤ ∑ i, ∑ j, c i * c j *
      metricRm04At (I := I) (M := M) g x ![v i, w i, w j, v j]
    exact h
  have hAlgTrace : ∀ i j,
      algebraicRicciForm D R (basis i) (basis j) =
        ∑ a, R ![basis a, basis i, basis j, basis a] := by
    intro i j
    exact algebraicRicciForm_eq_sum D R basis hON (basis i) (basis j)
  have hRicBasis : ∀ i j,
      metricRicciAt (I := I) (M := M) g x
          (vec2 (basis i) (basis j)) =
        algebraicRicciForm D R (basis i) (basis j) := by
    intro i j
    rw [hRicTrace i j, hAlgTrace i j]
    apply Finset.sum_congr rfl
    intro a _
    change metricRm04At (I := I) (M := M) g x
        (vec4 (basis a) (basis i) (basis j) (basis a)) =
      (metricRm04At (I := I) (M := M) g x).toMultilinearMap
        ![basis a, basis i, basis j, basis a]
    rw [vec4_eq_vecFin]
    rfl
  have hScalarAlg : metricScalarAt (I := I) (M := M) g x =
      ∑ i, algebraicRicciForm D R (basis i) (basis i) := by
    rw [hscalar]
    apply Finset.sum_congr rfl
    intro i _
    exact hRicBasis i i
  have hInner : D.inner u u = g.inner x u u :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) u u
  have hbounds := algebraic_curvature_operator_ricci_bounds
    D R hRform hnonneg basis hON u
  have hRicU : metricRicciAt (I := I) (M := M) g x (vec2 u u) =
      algebraicRicciForm D R u u := by
    rw [← hbu]
    exact hRicBasis iu iu
  rw [← hRicU, ← hScalarAlg, hInner, hu, mul_one] at hbounds
  exact hbounds

omit [SigmaCompactSpace M] in
theorem metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M)
    (hR : metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (v : TangentSpace I x) :
    metricRicciAt (I := I) (M := M) g x (vec2 v v) ≤
      (metricScalarAt (I := I) (M := M) g x / 2) * g.inner x v v := by
  by_cases hv : v = 0
  · subst v
    have hzero : metricRicciAt (I := I) (M := M) g x
        (vec2 (0 : TangentSpace I x) 0) = 0 := by
      exact (metricRicciAt (I := I) (M := M) g x).map_coord_zero
        (i := 0) (by simp [vec2])
    rw [hzero, (g.inner x).map_zero, zero_apply, mul_zero]
  · have hpos : 0 < g.inner x v v := g.pos x v hv
    let r := Real.sqrt (g.inner x v v)
    let u := r⁻¹ • v
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hu : g.inner x u u = 1 := by
      dsimp [u]
      rw [(g.inner x).map_smul]
      change r⁻¹ * ((g.inner x v) (r⁻¹ • v)) = 1
      rw [(g.inner x v).map_smul]
      simp only [smul_eq_mul]
      have hrSq : r ^ 2 = g.inner x v v := by
        dsimp [r]
        exact Real.sq_sqrt hpos.le
      rw [← hrSq]
      field_simp [ne_of_gt hr]
    have hunit := (metricRicciAt_le_half_metricScalarAt_of_unit_of_curvatureOperatorNonnegative
      (I := I) (M := M) g x hR u hu).2
    have hvEq : v = r • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
    rw [hvEq]
    have hricScale := tensor02_smul2 (I := I) (M := M)
      (metricRicciAt (I := I) (M := M) g x) r u
    have hricScale' : metricRicciAt (I := I) (M := M) g x
        (vec2 (r • u) (r • u)) =
        r * r * metricRicciAt (I := I) (M := M) g x (vec2 u u) := by
      have hru : vec2 (I := I) (r • u) (r • u) =
          fun _ : Fin 2 => r • u := by
        funext i
        fin_cases i <;> rfl
      have hu' : vec2 (I := I) u u = fun _ : Fin 2 => u := by
        funext i
        fin_cases i <;> rfl
      rw [hru, hu']
      simpa [tensorQuadraticForm] using hricScale
    rw [hricScale']
    have hinnerScale : g.inner x (r • u) (r • u) = r ^ 2 := by
      rw [(g.inner x).map_smul]
      change r * ((g.inner x u) (r • u)) = r ^ 2
      rw [(g.inner x u).map_smul]
      simp [smul_eq_mul, hu, pow_two]
    rw [hinnerScale]
    simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hunit (sq_nonneg r)

omit [SigmaCompactSpace M] in
theorem metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M)
    (hR : metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (v : TangentSpace I x) :
    0 ≤ metricRicciAt (I := I) (M := M) g x (vec2 v v) := by
  by_cases hv : v = 0
  · subst v
    exact le_of_eq ((metricRicciAt (I := I) (M := M) g x).map_coord_zero
      (i := 0) (by simp [vec2])).symm
  · have hpos : 0 < g.inner x v v := g.pos x v hv
    let r := Real.sqrt (g.inner x v v)
    let u := r⁻¹ • v
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hu : g.inner x u u = 1 := by
      dsimp [u]
      rw [(g.inner x).map_smul]
      change r⁻¹ * ((g.inner x v) (r⁻¹ • v)) = 1
      rw [(g.inner x v).map_smul]
      simp only [smul_eq_mul]
      have hrSq : r ^ 2 = g.inner x v v := by
        dsimp [r]
        exact Real.sq_sqrt hpos.le
      rw [← hrSq]
      field_simp [ne_of_gt hr]
    have hunit := (metricRicciAt_le_half_metricScalarAt_of_unit_of_curvatureOperatorNonnegative
      (I := I) (M := M) g x hR u hu).1
    have hvEq : v = r • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
    rw [hvEq]
    have hscale := tensor02_smul2 (I := I) (M := M)
      (metricRicciAt (I := I) (M := M) g x) r u
    have hscale' : metricRicciAt (I := I) (M := M) g x
        (vec2 (r • u) (r • u)) =
        r * r * metricRicciAt (I := I) (M := M) g x (vec2 u u) := by
      have hru : vec2 (I := I) (r • u) (r • u) =
          fun _ : Fin 2 => r • u := by
        funext i
        fin_cases i <;> rfl
      have hu' : vec2 (I := I) u u = fun _ : Fin 2 => u := by
        funext i
        fin_cases i <;> rfl
      rw [hru, hu']
      simpa [tensorQuadraticForm] using hscale
    rw [hscale']
    exact mul_nonneg (mul_nonneg hr.le hr.le) hunit

omit [SigmaCompactSpace M] in
theorem metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M)
    (hR : metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    0 ≤ metricScalarAt (I := I) (M := M) g x := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x)
      _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let orthBasis := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := orthBasis.toBasis
  have hON : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0 := by
    intro i j
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x)]
    change D.inner (orthBasis i) (orthBasis j) = if i = j then (1 : Real) else 0
    rw [← DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D]
    exact orthBasis.inner_eq_ite i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) :=
    metricInverseInBasis_of_orthonormal (I := I) g basis hON
  calc
    metricScalarAt (I := I) (M := M) g x =
        DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g
          (metricRicciAt (I := I) (M := M) g x) :=
      metricScalarAt_def (I := I) g x
    _ = ∑ i, metricRicciAt (I := I) (M := M) g x
        (vec2 (basis i) (basis i)) := by
      rw [DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis
        (I := I) g basis
        (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x))))
        hinv]
      simp [identityInvMetric, diagonalInvMetric]
    _ ≥ 0 := Finset.sum_nonneg fun i _ =>
      metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
        (I := I) (M := M) g x hR (basis i)

end DifferentialGeometry.Geometry.Curvature

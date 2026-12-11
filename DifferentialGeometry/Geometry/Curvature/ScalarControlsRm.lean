module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorCone
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.TensorField.Evaluation

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped BigOperators ContDiff Manifold

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem scalarControlsRm_lower
    (g : SmoothRiemannianMetric I M) (x : M) :
    Rm04LowersRm13At (I := I) g x (metricRm13At g x) (metricRm04At g x) := by
  simpa only [metricRm13_apply, metricRm04_apply] using
    (rm04LowersRm13At_of_realizes
      (I := I) g (leviCivitaConnection g)
      (metricRm13 g) (metricRm04 g)
      (metricCurvatureSections g).rm13Realizes
      (metricCurvatureSections g).rm04Realizes x)

private theorem scalarControlsRm_firstTrace
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hB : OrthonormalBasisAt (I := I) g x B) :
    RiemannFromRicci3DTraceDataAt g
      (-metricRicciAt g x) (-metricScalarAt g x) (metricRm04At g x) B := by
  have hcurv : AlgebraicCurvatureSymmetries3
      (standardRmCompAt B (metricRm04 g x)) :=
    algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
      (g := g) (Rm04 := metricRm04 g)
      (hRm04 := (metricCurvatureSections g).rm04Realizes) B
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis g x B delta3 :=
    orthonormal_invBasis3 g B hB
  have hRicFirst : RicciRealizesRm04FirstTraceAt
      (metricRicciAt g x) (metricRm04At g x) delta3 B :=
    ricciFirstTraceAt_of_rm13 g B delta3 hinv
      (metricRicciAt g x) (metricRm13At g x) (metricRm04At g x)
      (metricRicciAt_eq_trace g x) (scalarControlsRm_lower g x)
  have hScalar : ScalarRealizesRicciTraceAt
      (metricScalarAt g x) (metricRicciAt g x) delta3 B := by
    unfold ScalarRealizesRicciTraceAt
    exact metricTracePair0SAt_eq_sum_basis g B delta3 hinv (metricRicciAt g x)
  apply traceDataOfFirst hB
  · simpa only [metricRm04_apply] using hcurv
  · exact hRicFirst
  · exact hScalar

private theorem scalarControlsRm_ricci_nonneg
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hB : OrthonormalBasisAt (I := I) g x B)
    (hRm : metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone) :
    RicciNonnegAt (I := I) (metricRicciAt g x) := by
  classical
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis g x B delta3 :=
    orthonormal_invBasis3 g B hB
  have hcoord (i : Fin 3) :
      B.coord i = DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x (B i) := by
    ext v
    simpa [delta3, DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatLinear_apply] using
      (basis_coord_eq_sum_inv_inner (I := I) g B delta3 hinv i v)
  intro v
  have htrace : metricRicciAt g x (vec2 (I := I) v v) =
      ∑ i : Fin 3, metricRm04At g x (vec4 (I := I) (B i) v v (B i)) := by
    rw [metricRicciAt_eq_trace,
      ricciFromRm13At_apply_basis_trace B (metricRm13At g x) v v]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord i]
    exact (scalarControlsRm_lower g x (B i) v v (B i)).symm
  rw [htrace]
  simpa only [tensor04StandardAt, metricRm04StandardAt,
    metricAlgebraicCurvatureTensorAt_coe] using
    ricci_nonneg_of_curvatureOperator_nonneg (I := I) (M := M) hRm B v

theorem normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hRm : metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 (metricRm04 g x) ≤ 100 ^ 2 * (metricScalarAt g x) ^ 2 := by
  have hdimx : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt g x hdimx
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis g x B delta3 :=
    orthonormal_invBasis3 g B hB
  have hsymm : RicciSymAt (I := I) (metricRicciAt g x) :=
    ricciSym_of_basis B (metricRicciAt g x)
      (fun i j => metricRicciSymm g B delta3 hinv i j)
  have hnonneg := scalarControlsRm_ricci_nonneg g x B hB hRm
  have hbound := normSqLeOfFirstTrace (g := g)
    (Ric := metricRicciAt g x) (scalar := metricScalarAt g x)
    (Rm04 := metricRm04At g x) hdimx hsymm hnonneg
    (scalarControlsRm_firstTrace g x)
  simpa only [metricRm04_apply] using hbound

omit [T2Space M] in
theorem metricRicciAt_le_scalar_of_unit_of_ricci_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hRic : RicciNonnegAt (I := I) (metricRicciAt (I := I) (M := M) g x))
    (u : TangentSpace I x) (hu : g.inner x u u = 1) :
    metricRicciAt (I := I) (M := M) g x (vec2 u u) ≤
      metricScalarAt (I := I) (M := M) g x := by
  classical
  have hdimx : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have huInner : Inner.inner ℝ u u = 1 := by
    calc Inner.inner ℝ u u = D.inner u u := DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D u u
      _ = g.inner x u u := DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) u u
      _ = 1 := hu
  have huON : Orthonormal ℝ ((↑) : ({u} : Set (TangentSpace I x)) → TangentSpace I x) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : TangentSpace I x) = u := i.2
    have hj : (j : TangentSpace I x) = u := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    rw [hi, hj, huInner, ite_eq_left hij]
  obtain ⟨s, orthBasis, hus, horthBasis⟩ := huON.exists_orthonormalBasis_extension
  let basis := orthBasis.toBasis
  let iu : s := ⟨u, hus (Set.mem_singleton u)⟩
  have hbasis (i : s) : basis i = (i : TangentSpace I x) := congrFun horthBasis i
  have hbu : basis iu = u := by rw [hbasis]
  have hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x)]
    change D.inner (basis i) (basis j) = _
    rw [← DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D]
    exact orthonormal_iff_ite.mp orthBasis.orthonormal i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (identityInvMetric (Idx := s)) := by
    have h := metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  have hscalar : metricScalarAt (I := I) (M := M) g x =
      ∑ i, metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis i)) := by
    calc metricScalarAt (I := I) (M := M) g x =
        DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g
          (metricRicciAt (I := I) (M := M) g x) := metricScalarAt_def (I := I) g x
      _ = ∑ i, metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis i)) := by
        rw [DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis
          (I := I) g basis (identityInvMetric (Idx := s)) hinv]
        simp [identityInvMetric, diagonalInvMetric]
  have hrow : metricRicciAt (I := I) (M := M) g x (vec2 (basis iu) (basis iu)) ≤
      ∑ i, metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis i)) :=
    Finset.single_le_sum
      (s := (Finset.univ : Finset s))
      (f := fun i => metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis i)))
      (fun i _ => hRic (basis i)) (Finset.mem_univ iu)
  rw [← hscalar] at hrow
  rwa [hbu] at hrow

omit [T2Space M] in
theorem metricRicciAt_le_scalar_mul_inner_of_ricci_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hRic : RicciNonnegAt (I := I) (metricRicciAt (I := I) (M := M) g x))
    (v : TangentSpace I x) :
    metricRicciAt (I := I) (M := M) g x (vec2 v v) ≤
      metricScalarAt (I := I) (M := M) g x * g.inner x v v := by
  by_cases hv : v = 0
  · subst hv
    have hzero : metricRicciAt (I := I) (M := M) g x
        (vec2 (0 : TangentSpace I x) 0) = 0 :=
      (metricRicciAt (I := I) (M := M) g x).map_coord_zero (i := 0) (by simp [vec2])
    rw [hzero, (g.inner x).map_zero, zero_apply, mul_zero]
  · have hpos : 0 < g.inner x v v := g.pos x v hv
    let r := Real.sqrt (g.inner x v v)
    let u := r⁻¹ • v
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hu : g.inner x u u = 1 := by
      dsimp only [u]
      rw [(g.inner x).map_smul]
      change r⁻¹ * ((g.inner x v) (r⁻¹ • v)) = 1
      rw [(g.inner x v).map_smul]
      simp only [smul_eq_mul]
      have hrSq : r ^ 2 = g.inner x v v := by
        dsimp only [r]
        exact Real.sq_sqrt hpos.le
      rw [← hrSq]
      field_simp [ne_of_gt hr]
    have hunit := metricRicciAt_le_scalar_of_unit_of_ricci_nonnegative
      (I := I) g x hdim hRic u hu
    have hvEq : v = r • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
    rw [hvEq]
    have hricScale := tensor02_smul2 (I := I) (M := M)
      (metricRicciAt (I := I) (M := M) g x) r u
    have hricScale' : metricRicciAt (I := I) (M := M) g x
        (vec2 (r • u) (r • u)) =
        r * r * metricRicciAt (I := I) (M := M) g x (vec2 u u) := by
      have hru : vec2 (I := I) (r • u) (r • u) = fun _ : Fin 2 => r • u := by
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

end DifferentialGeometry.Geometry.Curvature

end

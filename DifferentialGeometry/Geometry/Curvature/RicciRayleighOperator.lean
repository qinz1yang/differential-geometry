module

public import DifferentialGeometry.Geometry.Curvature.RicciRayleigh
public import DifferentialGeometry.Geometry.Curvature.TraceNormalizedOperator
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature

abbrev RicciRayleighOperator.E3 := EuclideanSpace ℝ (Fin 3)

private theorem shiftedRayleigh_tangent_eq_upper
    (g : SmoothRiemannianMetric (𝓡 3) RicciRayleighOperator.E3) (x : RicciRayleighOperator.E3)
    (v : TangentSpace (𝓡 3) x) :
    ((metricScalarAt g x / 2) * g.inner x v v -
        metricRicciAt g x (vec2 (I := 𝓡 3) v v)) / g.inner x v v =
      upperRicciRayleighAt g x
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : RicciRayleighOperator.E3) v) := by
  rw [upperRicciRayleighAt, metricRicciAt_apply_eq_ricciTensor]
  have h : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : RicciRayleighOperator.E3) v = v := rfl
  rw [h]

private theorem sInf_shiftedRicci_eq_leastUpperRicciAt
    (g : SmoothRiemannianMetric (𝓡 3) RicciRayleighOperator.E3) (x : RicciRayleighOperator.E3) :
    sInf (Set.range fun v : {v : TangentSpace (𝓡 3) x // v ≠ 0} =>
      ((metricScalarAt g x / 2) * g.inner x v.1 v.1 -
        metricRicciAt g x (vec2 (I := 𝓡 3) v.1 v.1)) /
          g.inner x v.1 v.1) = leastUpperRicciAt g x := by
  classical
  let e : TangentSpace (𝓡 3) x ≃L[ℝ] RicciRayleighOperator.E3 :=
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : RicciRayleighOperator.E3)
  let f : {v : TangentSpace (𝓡 3) x // v ≠ 0} → ℝ := fun v =>
    ((metricScalarAt g x / 2) * g.inner x v.1 v.1 -
      metricRicciAt g x (vec2 (I := 𝓡 3) v.1 v.1)) / g.inner x v.1 v.1
  obtain ⟨s, hs, _hmin⟩ := exists_unitSphere_minimizer_upperRicciRayleighAt g x
  have hf_eq (v : {v : TangentSpace (𝓡 3) x // v ≠ 0}) :
      f v = upperRicciRayleighAt g x (e v.1) :=
    shiftedRayleigh_tangent_eq_upper g x v.1
  have hs_ne : s.1 ≠ 0 := Metric.ne_of_mem_sphere s.2 one_ne_zero
  have hes_ne : e.symm s.1 ≠ 0 := by
    intro h
    apply hs_ne
    have h' := congrArg e h
    simpa using h'
  have hf_min : f ⟨e.symm s.1, hes_ne⟩ = leastUpperRicciAt g x := by
    rw [hf_eq, ContinuousLinearEquiv.apply_symm_apply, hs]
  have hnonempty : (Set.range f).Nonempty :=
    ⟨f ⟨e.symm s.1, hes_ne⟩, Set.mem_range_self _⟩
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨leastUpperRicciAt g x, ?_⟩
    rintro y ⟨v, rfl⟩
    rw [hf_eq v]
    exact leastUpperRicciAt_le_rayleigh g x (e v.1) (by
      intro h
      exact v.2 (e.injective (by simpa using h)))
  apply le_antisymm
  · calc
      sInf (Set.range f) ≤ f ⟨e.symm s.1, hes_ne⟩ :=
        csInf_le hbdd (Set.mem_range_self _)
      _ = leastUpperRicciAt g x := hf_min
  · apply le_csInf hnonempty
    rintro y ⟨v, rfl⟩
    rw [hf_eq v]
    exact leastUpperRicciAt_le_rayleigh g x (e v.1) (by
      intro h
      exact v.2 (e.injective (by simpa using h)))

theorem leastCurvatureOperatorEigenvalueAt_eq_leastUpperRicciAt
    (g : SmoothRiemannianMetric (𝓡 3) RicciRayleighOperator.E3) (x : RicciRayleighOperator.E3) :
    leastCurvatureOperatorEigenvalueAt g x
        (metricAlgebraicCurvatureTensorAt g x) =
      leastUpperRicciAt g x := by
  rw [leastCurvatureOperatorEigenvalue_eq_least_shiftedRicci
    (I := 𝓡 3) (M := RicciRayleighOperator.E3) g x
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)),
    sInf_shiftedRicci_eq_leastUpperRicciAt]

theorem curvatureOperatorLowerBoundAt_iff_neg_leastUpperRicciAt_le
    (g : SmoothRiemannianMetric (𝓡 3) RicciRayleighOperator.E3) (x : RicciRayleighOperator.E3) (K : ℝ) :
    curvatureOperatorLowerBoundAt g x
        (metricAlgebraicCurvatureTensorAt g x) K ↔
      -leastUpperRicciAt g x ≤ K := by
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt g x
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  rw [curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      (g := g) (x := x) B hB (K := K),
    leastCurvatureOperatorEigenvalueAt_eq_leastUpperRicciAt g x]

theorem algebraicCurvatureOperatorQuadraticEval_pos_of_leastUpperRicciAt_pos
    (g : SmoothRiemannianMetric (𝓡 3) RicciRayleighOperator.E3) (x : RicciRayleighOperator.E3)
    (hpos : 0 < leastUpperRicciAt g x)
    (n : ℕ) (c : Fin n → ℝ)
    (v w : Fin n → TangentSpace (𝓡 3) x)
    (hvw : 0 < algebraicCurvatureIdentityQuadraticEval g c v w) :
    0 < algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt g x) c v w := by
  have hbound :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastUpperRicciAt_le
      g x (-leastUpperRicciAt g x)).mpr le_rfl
  have hh := hbound n c v w
  have hp := mul_pos hpos hvw
  nlinarith only [hh, hp]

theorem iInf_rayleigh_traceNormalizedCurvatureOperatorAt_eq_two_mul_leastUpperRicciAt
    (g : SmoothRiemannianMetric (𝓡 3) RicciRayleighOperator.E3) (x : RicciRayleighOperator.E3)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hB : OrthonormalBasisAt g x B) :
    (⨅ v : {v : RicciRayleighOperator.E3 // v ≠ 0},
      (traceNormalizedCurvatureOperatorAt g x B).rayleighQuotient v) =
        2 * leastUpperRicciAt g x := by
  rw [iInf_rayleigh_traceNormalizedCurvatureOperatorAt g x B hB,
    leastCurvatureOperatorEigenvalueAt_eq_leastUpperRicciAt]

local instance instLC017_DifferentialGeometry_Geometry_Curvature_RicciRayleighOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff g

open DifferentialGeometry.Geometry.Riemannian in
theorem two_mul_leastUpperRicciAt_mul_inner_le_ricciTensor
    (g : SmoothRiemannianMetric (𝓡 3) RicciRayleighOperator.E3) (x : RicciRayleighOperator.E3) (v : TangentSpace (𝓡 3) x) :
    2 * leastUpperRicciAt g x * g.inner x v v ≤ ricciTensor g x v v := by
  classical
  have hbound := (curvatureOperatorLowerBoundAt_iff_neg_leastUpperRicciAt_le
    g x (-leastUpperRicciAt g x)).mpr le_rfl
  have hsec (a b : TangentSpace (𝓡 3) x) :
      leastUpperRicciAt g x * (g.inner x a a * g.inner x b b -
        g.inner x a b * g.inner x b a) ≤ metricRm04StandardAt g x a b b a := by
    have hh := hbound 1 (fun _ => 1) (fun _ => a) (fun _ => b)
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      Fin.sum_univ_one, one_mul] at hh
    change 0 ≤ metricRm04StandardAt g x a b b a + -leastUpperRicciAt g x * _ at hh
    linarith
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have hparse : g.inner x v v =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        g.inner x v (B i) * g.inner x (B i) v :=
    g_inner_eq_orthonormal_parseval_sum g x v v B hB
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsec (B i) v)
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x))) :
      leastUpperRicciAt g x *
        (g.inner x (B i) (B i) * g.inner x v v - g.inner x (B i) v * g.inner x v (B i)) =
      leastUpperRicciAt g x * g.inner x v v -
        leastUpperRicciAt g x * (g.inner x v (B i) * g.inner x (B i) v) := by
    simp only [hB i i, ite_true, one_mul]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hparse] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have htrace : ricciTensor g x v v =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        g.inner x (riemannOp (leviCivitaConnection g) x (B i) v v) (B i) :=
    ricciTensor_eq_orthonormal_trace g x v v B hB
  have hcurv (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x))) :
      metricRm04StandardAt g x (B i) v v (B i) =
        g.inner x (riemannOp (leviCivitaConnection g) x (B i) v v) (B i) := by
    rw [DifferentialGeometry.CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp, g.symm]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hcurv i), ← htrace] at hsum
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
  rw [hdim] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  linarith

end DifferentialGeometry.Geometry.Curvature

module

public import DifferentialGeometry.Analysis.Convex.MatrixRayleigh
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Region
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ScalarCurvature
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Dim3Reaction
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

section KulkarniAndTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem scalar_eq_trace_orthonormal_basis
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    {basis : Module.Basis (Fin 3) ℝ (TangentSpace I x)}
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis) :
    S.scalar t x =
      S.ricciAt t x (vec2 (I := I) (basis 0) (basis 0))
        + S.ricciAt t x (vec2 (I := I) (basis 1) (basis 1))
        + S.ricciAt t x (vec2 (I := I) (basis 2) (basis 2)) := by
  classical
  have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis delta3 :=
    orthonormal_invBasis3 (I := I) (S.base.metric t) basis horth
  have h : metricTracePair0SAt (I := I) (S.base.metric t) (S.ricciAt t x) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        delta3 i j * S.ricciAt t x (vec2 (I := I) (basis i) (basis j)) :=
    metricTracePair0SAt_eq_sum_basis (I := I) (S.base.metric t) basis delta3 hinv (S.ricciAt t x)
  rw [show S.scalar t x =
        metricTracePair0SAt (I := I) (S.base.metric t) (S.ricciAt t x) from
      SolutionOn.scalar_eq_metricTrace (I := I) S t x, h]
  simp [delta3, Fin.sum_univ_three]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem rm04_eq_kulkarni_of_orthonormalBasis
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    {basis : Module.Basis (Fin 3) ℝ (TangentSpace I x)}
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis)
    (X Y Z W : TangentSpace I x) :
    S.base.rm04 t x (vec4 (I := I) X Y Z W) =
      -(S.ricciAt t x (vec2 (I := I) X Z)) * (S.base.metric t).inner x Y W
        + S.ricciAt t x (vec2 (I := I) Y Z) * (S.base.metric t).inner x X W
        + S.ricciAt t x (vec2 (I := I) X W) * (S.base.metric t).inner x Y Z
        - S.ricciAt t x (vec2 (I := I) Y W) * (S.base.metric t).inner x X Z
        + (S.scalar t x / 2)
          * ((S.base.metric t).inner x X Z * (S.base.metric t).inner x Y W
              - (S.base.metric t).inner x Y Z * (S.base.metric t).inner x X W) := by
  have h := kn_gform (I := I)
    (metricRiemannFromRicci3DTraceDataAt (I := I) (S.base.metric t) x basis horth) X Y Z W
  simp only [neg_apply] at h
  change S.base.rm04 t x (vec4 (I := I) X Y Z W) = _
  rw [SolutionFamily.rm04, metricRm04_apply]
  change metricRm04At (I := I) (M := M) (S.base.metric t) x (vec4 (I := I) X Y Z W) = _
  rw [h]
  simp only [SolutionOn.ricciAt, SolutionFamily.ricciAt, SolutionOn.scalar, SolutionFamily.scalar]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem rm04_eq_kulkarni_of_finrank_three
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s : ℝ) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (X Y Z W : TangentSpace I x) :
    S.base.rm04 s x (vec4 (I := I) X Y Z W) =
      -(S.ricciAt s x (vec2 (I := I) X Z)) * (S.base.metric s).inner x Y W
        + S.ricciAt s x (vec2 (I := I) Y Z) * (S.base.metric s).inner x X W
        + S.ricciAt s x (vec2 (I := I) X W) * (S.base.metric s).inner x Y Z
        - S.ricciAt s x (vec2 (I := I) Y W) * (S.base.metric s).inner x X Z
        + (S.scalar s x / 2)
          * ((S.base.metric s).inner x X Z * (S.base.metric s).inner x Y W
              - (S.base.metric s).inner x Y Z * (S.base.metric s).inner x X W) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric s) x hdim
  exact rm04_eq_kulkarni_of_orthonormalBasis (I := I) S s x horth X Y Z W

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem rm04_apply_eq_kulkarni_of_finrank_three
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s : ℝ) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (v : Fin 4 → TangentSpace I x) :
    S.base.rm04 s x v =
      -(S.ricciAt s x (vec2 (I := I) (v 0) (v 2))) * (S.base.metric s).inner x (v 1) (v 3)
        + S.ricciAt s x (vec2 (I := I) (v 1) (v 2)) * (S.base.metric s).inner x (v 0) (v 3)
        + S.ricciAt s x (vec2 (I := I) (v 0) (v 3)) * (S.base.metric s).inner x (v 1) (v 2)
        - S.ricciAt s x (vec2 (I := I) (v 1) (v 3)) * (S.base.metric s).inner x (v 0) (v 2)
        + (S.scalar s x / 2)
          * ((S.base.metric s).inner x (v 0) (v 2) * (S.base.metric s).inner x (v 1) (v 3)
              - (S.base.metric s).inner x (v 1) (v 2) * (S.base.metric s).inner x (v 0) (v 3)) := by
  have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
    funext q
    fin_cases q <;> rfl
  rw [hv]
  exact rm04_eq_kulkarni_of_finrank_three (I := I) S s x hdim (v 0) (v 1) (v 2) (v 3)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem rm04_comp_kn_ortho
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : ℝ → Tensor04Section (I := I) (M := M))
    (frame : Fin 3 → (x : M) → TangentSpace I x)
    (t : ℝ) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hsec : ∀ v : Fin 4 → TangentSpace I x, Rm04 t x v = S.base.rm04 t x v)
    (horthf : ∀ i j : Fin 3,
      (S.base.metric t).inner x (frame i x) (frame j x) = (if i = j then (1 : ℝ) else 0))
    (R : Fin 3 → Fin 3 → ℝ)
    (hRdef : ∀ i j : Fin 3,
      R i j = S.ricciAt t x (vec2 (I := I) (frame i x) (frame j x)))
    (htr : S.scalar t x = sc R)
    (i k j l : Fin 3) :
    rm04Comp (I := I) (Rm04 t) frame x i k j l = rm R i k j l := by
  have hR' : ∀ a b : Fin 3,
      S.ricciAt t x (vec2 (I := I) (frame a x) (frame b x)) = R a b :=
    fun a b => (hRdef a b).symm
  unfold rm04Comp
  rw [hsec, rm04_eq_kulkarni_of_finrank_three (I := I) S t x hdim, htr]
  simp only [horthf, hR']
  unfold rm kd
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem rm04_ortho_basis_eq_dim3_rm
    {x : M}
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (f : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (I0 : Fin 4 → Fin 3) :
    S.base.rm04 t x (fun p : Fin 4 => f (I0 p)) =
      rm (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
        (I0 0) (I0 1) (I0 2) (I0 3) := by
  classical
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j =>
    S.ricciAt t x (vec2 (I := I) (f i) (f j))
  have horth' : OrthonormalBasisAt (I := I) (S.base.metric t) x f := by
    intro i j
    simpa [OrthonormalBasisAt, delta3, kd] using horth i j
  have hsc : metricScalarAt (I := I) (S.base.metric t) x = sc Rf := by
    have h := scalar_eq_trace_orthonormal_basis (I := I) S t x horth'
    simpa [Rf, sc, SolutionFamily.scalar, SolutionOn.scalar] using h
  have hvec : (fun p : Fin 4 => f (I0 p)) =
      vec4 (I := I) (f (I0 0)) (f (I0 1)) (f (I0 2)) (f (I0 3)) := by
    funext p
    fin_cases p <;> rfl
  rw [hvec]
  have h := metricRm04StdAt_eq_ricci3 (I := I) (S.base.metric t) x hdim
    (f (I0 0)) (f (I0 1)) (f (I0 2)) (f (I0 3))
  rw [metricRm04StandardAt_apply] at h
  rw [SolutionFamily.rm04, metricRm04_apply]
  rw [h]
  simp only [SolutionFamily.ricciAt, SolutionOn.ricciAt, Rf, rm, sc, kd, horth, hsc]

end KulkarniAndTrace

section Pinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : ℝ} {x : M}
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis) :
    S.scalar t x =
      2 * ∑ i : Fin 3,
        orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ i := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨metricRm04At (I := I) (M := M) (S.base.metric t) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩
  change S.scalar t x =
    2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i
  have htrace := traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt
    (I := I) (M := M) (S.base.metric t) x basis horth
  calc
    S.scalar t x = metricScalarAt (I := I) (M := M) (S.base.metric t) x := rfl
    _ = (traceNormalizedMetricCurvatureOperatorMatrixAt (I := I) (M := M)
          (S.base.metric t) x basis).trace := htrace.symm
    _ = 2 * (curvatureOperatorMatrixAt (I := I) x basis
          (metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.base.metric t) x)).trace := by
          rw [traceNormalizedMetricCurvatureOperatorMatrixAt,
            traceNormalizedCurvatureOperatorMatrixAt,
            traceNormalizedCurvatureOperatorMatrix3,
            Matrix.trace_smul]
          norm_num
    _ = 2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i := by
          rw [curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt]
          simp only [A, metricAlgebraicCurvatureTensorAt]

omit [SigmaCompactSpace M] in
theorem curvatureOperatorMatrixAt_mem_hamiltonIveyConvexMatrixRegion_of_lowerBound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 K : ℝ} (hK : 0 < K)
    {x : M} (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t0) x basis)
    (hinit : curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ K) :
    curvatureOperatorMatrixAt (I := I) x basis
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ ∈
      hamiltonIveyConvexMatrixRegion K 0 := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t0) x⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := curvatureOperatorMatrixAt (I := I) x basis A
  have hM : M.IsHermitian := by
    dsimp [M]
    exact curvatureOperatorMatrixAt_isHermitian (I := I) x basis A
  have hM_canonical :
      hM = (show M.IsHermitian from
        curvatureOperatorMatrixAt_isHermitian (I := I) x basis A) :=
    Subsingleton.elim _ _
  have hmin : -K ≤ orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
    have h := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
      (I := I) (S.base.metric t0) basis horth).mp hinit
    linarith
  have htrace : -3 * K ≤ M.trace := by
    dsimp only [M]
    rw [curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt]
    rw [Fin.sum_univ_three]
    have h21 := orderedSectionalCurvaturesAt_two_le_one (I := I) x basis A
    have h20 : orderedSectionalCurvaturesAt (I := I) x basis A 2 ≤
        orderedSectionalCurvaturesAt (I := I) x basis A 0 :=
      h21.trans (orderedSectionalCurvaturesAt_one_le_zero (I := I) x basis A)
    linarith
  have hMQ : DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3 M =
      orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
    rw [DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3_eq_min_eigenvalue hM,
      hM_canonical]
    rfl
  have hlog : DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3 M ≤ -K →
      (-DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3 M) *
        (Real.log ((-DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3 M) / K) - 3)
          ≤ M.trace := by
    intro hle
    have hge : -K ≤ DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3 M := by
      rw [hMQ]
      exact hmin
    have hEq : DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3 M = -K :=
      le_antisymm hle hge
    rw [hEq]
    have hlog1 : Real.log (K / K) = 0 := by
      rw [div_self hK.ne', Real.log_one]
    norm_num [hlog1]
    linarith
  change M ∈ hamiltonIveyConvexMatrixRegion K 0
  exact (mem_hamiltonIveyConvexMatrixRegion_initial_iff hK).mpr ⟨hM, htrace, hlog⟩

end Pinching

end DifferentialGeometry.RicciFlow

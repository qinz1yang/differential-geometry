module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation.Defs
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.TensorNorm
public import DifferentialGeometry.Geometry.Metric.Family.DimensionThree

public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

universe u uE uH

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators

section FlowForm

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.metric t) x basis) {a : Real}
    (ha : ∀ i : Fin 3, |orderedSectionalCurvaturesAt (I := I) x basis
        ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.metric t) x⟩ i| ≤ a) :
    Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := I) S t x) ≤ 2 * Real.sqrt 3 * a :=
  sqrt_normSq0S_le_of_abs_orderedSectionalCurvaturesAt_le (I := I) (S.metric t) x basis
    horth ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩ ha

end FlowForm

section Packaged

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]

theorem exists_rmNormLeOfCurvatureOperatorBounds (I : ModelWithCorners Real E H) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
        (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
        OrthonormalBasisAt (I := I) (S.metric t) x basis →
        ∀ a : Real,
          (∀ i : Fin 3, |orderedSectionalCurvaturesAt (I := I) x basis
              ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.metric t) x⟩ i| ≤ a) →
            Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := I) S t x) ≤ C * a := by
  refine ⟨2 * Real.sqrt 3, by positivity, ?_⟩
  intro M _ _ _ _ _ _ S t x basis horth a ha
  exact sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (I := I) S t x basis horth ha

end Packaged

section NonnegativeOperator

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hdim : Module.finrank Real E = 3)
    (t : Real) (x : M)
    (hnn : curvatureOperatorLowerBoundAt (I := I) (S.metric t) x
      ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ 0) :
    Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := I) S t x) ≤ Real.sqrt 3 * S.scalar t x := by
  have hdimT : Module.finrank Real (TangentSpace I x) = 3 := by
    calc Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
      _ = 3 := hdim
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.metric t) x hdimT
  have hmin := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
    (S.metric t) basis horth
    (A := ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩) (K := 0)).mp hnn
  have hanti := orderedSectionalCurvaturesAt_antitone (I := I) x basis
    (⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩ :
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
  have hnonneg : ∀ i : Fin 3, 0 ≤ orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ i := by
    intro i
    have hi : i ≤ (2 : Fin 3) := by
      fin_cases i <;> decide
    have hle := hanti hi
    linarith
  have hscal := DifferentialGeometry.Geometry.Metric.Family.scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt (I := I) S basis horth
  rw [Fin.sum_univ_three] at hscal
  have hub : ∀ i : Fin 3, |orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ i| ≤ S.scalar t x / 2 := by
    intro i
    rw [abs_of_nonneg (hnonneg i)]
    have hi0 := hanti (Fin.zero_le i)
    have h1 := hnonneg 1
    have h2 := hnonneg 2
    linarith
  have hmain := sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le
    (I := I) S t x basis horth hub
  have hval : 2 * Real.sqrt 3 * (S.scalar t x / 2) = Real.sqrt 3 * S.scalar t x := by
    ring
  linarith [hmain, hval]

end NonnegativeOperator

section PointedFlow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]

theorem rmNormBoundedByScalarCurvature_of_finrank_three (I : ModelWithCorners Real E H)
    (hdim : Module.finrank Real E = 3) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (F : PointedFlowData.{u, uE, uH} (I := I) D),
        (∀ t ∈ D.carrier,
          letI : TopologicalSpace F.M := F.topology
          letI : ChartedSpace H F.M := F.charted
          letI : IsManifold I ∞ F.M := F.smooth
          letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
            change IsManifold I ∞ F.M
            infer_instance
          letI : SigmaCompactSpace F.M := F.sigmaCompact
          letI : T2Space F.M := F.t2
          ∀ x : F.M, ∀ (n : Nat) (c : Fin n → Real) (v w : Fin n → TangentSpace I x),
            0 ≤ ∑ i, ∑ j, c i * c j *
              (F.S.rm04 t x (vec4 (I := I) (v i) (w i) (w j) (v j)) +
                (0 : Real) *
                  ((F.S.metric t).inner x (v i) (v j) *
                      (F.S.metric t).inner x (w i) (w j) -
                    (F.S.metric t).inner x (v i) (w j) *
                      (F.S.metric t).inner x (w i) (v j)))) →
          letI : TopologicalSpace F.M := F.topology
          letI : ChartedSpace H F.M := F.charted
          letI : IsManifold I ∞ F.M := F.smooth
          letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
            change IsManifold I ∞ F.M
            infer_instance
          letI : SigmaCompactSpace F.M := F.sigmaCompact
          letI : T2Space F.M := F.t2
          ∀ t ∈ D.carrier, ∀ x : F.M,
            Real.sqrt (F.rmNormSq (I := I) t x) ≤ C * F.S.scalar t x := by
  refine ⟨Real.sqrt 3, Real.sqrt_nonneg 3, ?_⟩
  intro D F hlow
  let : TopologicalSpace F.M := F.topology
  let : ChartedSpace H F.M := F.charted
  let : IsManifold I ∞ F.M := F.smooth
  let : IsManifold I 1 F.M :=
    IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
    change IsManifold I ∞ F.M
    infer_instance
  let : SigmaCompactSpace F.M := F.sigmaCompact
  let : T2Space F.M := F.t2
  intro t ht x
  have hnn : curvatureOperatorLowerBoundAt (I := I) (F.S.metric t) x
      ⟨F.S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (F.S.metric t) x⟩ 0 := by
    intro n c v w
    have h := hlow t ht x n c v w
    simpa [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      tensor04StandardAt] using h
  have hbound := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (I := I) F.S hdim t x hnn
  have hrm : F.rmNormSq (I := I) t x = Noncollapsing.FlowMetricBall.rmNormSq (I := I) F.S t x := by
    simp [PointedFlowData.rmNormSq, Noncollapsing.FlowMetricBall.rmNormSq]
  rw [hrm]
  exact hbound

end PointedFlow

end

section Wiring

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]

theorem rmNormLeOfCurvatureOperatorBounds (I : ModelWithCorners Real E H) :
    RmNormLeOfCurvatureOperatorBounds.{u} I :=
  exists_rmNormLeOfCurvatureOperatorBounds I

theorem rmNormBoundedByScalarCurvature_dim_three (I : ModelWithCorners Real E H)
    (hdim : Module.finrank Real E = 3) :
    RmNormBoundedByScalarCurvature.{u} I :=
  rmNormBoundedByScalarCurvature_of_finrank_three I hdim

end Wiring

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

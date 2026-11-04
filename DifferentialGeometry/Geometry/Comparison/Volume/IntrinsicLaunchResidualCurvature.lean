module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJet

@[expose] public section

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem CurvatureJetTerm.finSum_eval
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) {n : ℕ}
    (terms : Fin n → DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm)
    (q : ℝ × ℝ) :
    (DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum terms).eval
        (I := I) g hEnorm p u a b q =
      ∑ i, (terms i).eval (I := I) g hEnorm p u a b q := by
  induction n with
  | zero =>
      rw [DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum]
      change (0 : TangentSpace I
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))) =
          ∑ i : Fin 0, (terms i).eval (I := I) g hEnorm p u a b q
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
      rw [DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum]
      change
        (terms 0).eval (I := I) g hEnorm p u a b q +
            (DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum
              (fun i ↦ terms i.succ)).eval (I := I) g hEnorm p u a b q =
          ∑ i, (terms i).eval (I := I) g hEnorm p u a b q
      rw [Fin.sum_univ_succ, ih]

end DifferentialGeometry.CheegerGromovCompactness

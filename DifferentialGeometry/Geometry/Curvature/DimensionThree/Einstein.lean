import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

noncomputable section

open scoped InnerProductSpace Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem eq_scalar_div_six_formula_of_einstein_finrank_eq_three {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
    (h : Module.finrank Real V = 3) (R : V -> V -> V -> V -> Real)
    (hR : IsAlgCurvForm R) (Ric : V -> V -> Real) (S : Real)
    (b : OrthonormalBasis (Fin 3) Real V)
    (hRic : forall x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (hS : S = ∑ i, Ric (b i) (b i))
    (hEin : forall x z, Ric x z = (S / 3) * inner Real x z) :
    forall x y z w, R x y z w =
      (S / 6) * (inner Real x z * inner Real y w - inner Real y z * inner Real x w) := by
  intro x y z w
  rw [eq_ricci_formula_of_finrank_eq_three h R hR Ric S b hRic hS x y z w]
  rw [hEin x z, hEin y z, hEin x w, hEin y w]
  ring

noncomputable def operatorNormSq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
    (Ric : V →L[Real] V) : Real :=
  LinearMap.trace Real V
    (Ric.toLinearMap.comp (ContinuousLinearMap.adjoint Ric).toLinearMap)

theorem normSq_ricci_eq_scalar_sq_div_three_of_einstein {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
    (hdim : Module.finrank Real V = 3) {R : Real} {Ric : V →L[Real] V}
    (hRic : Ric = (R / 3) • ContinuousLinearMap.id Real V) :
    operatorNormSq Ric = R ^ 2 / 3 := by
  rw [hRic]
  unfold operatorNormSq
  have hadj : ContinuousLinearMap.adjoint ((R / 3) • ContinuousLinearMap.id Real V) =
      (R / 3) • ContinuousLinearMap.id Real V := by
    ext v
    simp [ContinuousLinearMap.adjoint_id]
  rw [hadj]
  change LinearMap.trace Real V
    (((R / 3) • LinearMap.id).comp ((R / 3) • LinearMap.id)) = R ^ 2 / 3
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.id_comp, smul_smul]
  rw [LinearMap.map_smul, LinearMap.trace_id, hdim]
  ring

omit [T2Space M] in
private theorem ricciEnd_diagVec_fin3 {x : M}
    (g : SmoothRiemannianMetric I M)
    {Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x}
    {scalar l1 l2 l3 : Real}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt (I := I) g x basis)
    (hdiag : DifferentialGeometry.Geometry.Curvature.RicciDiagAt
      (I := I) Ric scalar l1 l2 l3 basis) :
    DifferentialGeometry.Geometry.Curvature.ricciEndAt (I := I) g Ric (basis 0) = l1 • basis 0 /\
      DifferentialGeometry.Geometry.Curvature.ricciEndAt (I := I) g Ric (basis 1) = l2 • basis 1 /\
      DifferentialGeometry.Geometry.Curvature.ricciEndAt (I := I) g Ric (basis 2) = l3 • basis
        2 := by
  classical
  let T := DifferentialGeometry.Geometry.Curvature.ricciEndAt (I := I) g Ric
  have hdiagComp := hdiag.2
  have h0 : T (basis 0) = l1 • basis 0 := by
    apply eq_of_inner_basis_eq (I := I) g x basis
    intro j
    calc
      g.inner x (T (basis 0)) (basis j) =
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 0) (basis j)) := by
            exact DifferentialGeometry.Geometry.Curvature.ricciEnd_inner (I := I) g Ric (basis 0)
              (basis j)
      _ = DifferentialGeometry.Geometry.Curvature.ricciDiag3 l1 l2 l3 0 j := by
            simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply] using hdiagComp 0 j
      _ = g.inner x (l1 • basis 0) (basis j) := by
            fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.ricciDiag3,
              DifferentialGeometry.Geometry.Curvature.delta3, horth 0 0, horth 0 1, horth 0 2]
  have h1 : T (basis 1) = l2 • basis 1 := by
    apply eq_of_inner_basis_eq (I := I) g x basis
    intro j
    calc
      g.inner x (T (basis 1)) (basis j) =
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 1) (basis j)) := by
            exact DifferentialGeometry.Geometry.Curvature.ricciEnd_inner (I := I) g Ric (basis 1)
              (basis j)
      _ = DifferentialGeometry.Geometry.Curvature.ricciDiag3 l1 l2 l3 1 j := by
            simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply] using hdiagComp 1 j
      _ = g.inner x (l2 • basis 1) (basis j) := by
            fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.ricciDiag3,
              DifferentialGeometry.Geometry.Curvature.delta3, horth 1 0, horth 1 1, horth 1 2]
  have h2 : T (basis 2) = l3 • basis 2 := by
    apply eq_of_inner_basis_eq (I := I) g x basis
    intro j
    calc
      g.inner x (T (basis 2)) (basis j) =
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 2) (basis j)) := by
            exact DifferentialGeometry.Geometry.Curvature.ricciEnd_inner (I := I) g Ric (basis 2)
              (basis j)
      _ = DifferentialGeometry.Geometry.Curvature.ricciDiag3 l1 l2 l3 2 j := by
            simpa [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply] using hdiagComp 2 j
      _ = g.inner x (l3 • basis 2) (basis j) := by
            fin_cases j <;> simp [DifferentialGeometry.Geometry.Curvature.ricciDiag3,
              DifferentialGeometry.Geometry.Curvature.delta3, horth 2 0, horth 2 1, horth 2 2]
  exact ⟨h0, h1, h2⟩


theorem ricci_eq_smul_metric_of_traceFreeRicciNormSq_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {x : M}
    (Ric : Tensor02At (I := I) (M := M) x)
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (l1 l2 l3 : Real)
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (hdiag : RicciDiagAt (I := I) Ric (ricciEigenScalar3 l1 l2 l3) l1 l2 l3 basis)
    (h : tracefreeRicciEigenNormSq3 l1 l2 l3 = 0) :
    forall v w : TangentSpace I x,
      Ric (vec2 (I := I) v w) = (ricciEigenScalar3 l1 l2 l3 / 3) * g.inner x v w := by
  classical
  have heq := (tracefreeRicciEigenNormSq3_eq_zero_iff l1 l2 l3).1 h
  rcases heq with ⟨h12, h23⟩
  have hscalar_l1 : ricciEigenScalar3 l1 l2 l3 / 3 = l1 := by
    rw [h12, h23]
    unfold ricciEigenScalar3
    ring
  let T := ricciEndAt (I := I) g Ric
  rcases ricciEnd_diagVec_fin3 (I := I) g horth hdiag with ⟨hT0, hT1, hT2⟩
  have hT_basis : forall i : Fin 3, T (basis i) = l1 • basis i := by
    intro i
    fin_cases i
    · simpa [T] using hT0
    · simpa [T, h12] using hT1
    · simpa [T, h12, h23] using hT2
  have hT_all : forall v : TangentSpace I x, T v = l1 • v := by
    intro v
    calc
      T v = T (∑ i : Fin 3, basis.repr v i • basis i) := by
        rw [basis.sum_repr]
      _ = ∑ i : Fin 3, T (basis.repr v i • basis i) := by
        exact map_sum T (fun i : Fin 3 => basis.repr v i • basis i) Finset.univ
      _ = ∑ i : Fin 3, basis.repr v i • T (basis i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = ∑ i : Fin 3, basis.repr v i • (l1 • basis i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hT_basis i]
      _ = l1 • (∑ i : Fin 3, basis.repr v i • basis i) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [smul_smul, mul_comm]
      _ = l1 • v := by
        rw [basis.sum_repr]
  intro v w
  calc
    Ric (vec2 (I := I) v w) = g.inner x (T v) w := by
      exact (ricciEnd_inner (I := I) g Ric v w).symm
    _ = g.inner x (l1 • v) w := by rw [hT_all]
    _ = l1 * g.inner x v w := by simp
    _ = (ricciEigenScalar3 l1 l2 l3 / 3) * g.inner x v w := by rw [hscalar_l1]

private theorem metricRm04LowersRm13At_leviCivita
    (g : SmoothRiemannianMetric I M) (x : M) :
    Rm04LowersRm13At (I := I) g x (metricRm13At g x) (metricRm04At g x) := by
  simpa only [metricRm13_apply, metricRm04_apply] using
    (rm04LowersRm13At_of_realizes
      (I := I) g (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g)
      (metricRm13 g) (metricRm04 g)
      (metricCurvatureSections g).rm13Realizes
      (metricCurvatureSections g).rm04Realizes x)

private theorem riemannFromRicci3DTraceDataAt_metric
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
  have hinv : MetricInverseInBasis g x B delta3 :=
    orthonormal_invBasis3 g B hB
  have hRicFirst : RicciRealizesRm04FirstTraceAt
      (metricRicciAt g x) (metricRm04At g x) delta3 B :=
    ricciFirstTraceAt_of_rm13 g B delta3 hinv
      (metricRicciAt g x) (metricRm13At g x) (metricRm04At g x)
      (metricRicciAt_eq_trace (I := I) g x) (metricRm04LowersRm13At_leviCivita g x)
  have hScalar : ScalarRealizesRicciTraceAt
      (metricScalarAt g x) (metricRicciAt g x) delta3 B := by
    unfold ScalarRealizesRicciTraceAt
    exact DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis (I := I) g B delta3 hinv (metricRicciAt g x)
  apply traceDataOfFirst hB
  · simpa only [metricRm04_apply] using hcurv
  · exact hRicFirst
  · exact hScalar


theorem constantPositiveSectionalCurvatureMetric_of_einstein_of_pos_scalar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [I.Boundaryless] [T2Space M]
    {g : SmoothRiemannianMetric I M}
    (hdim : Module.finrank Real E = 3)
    (hRic : forall x : M, forall v w : TangentSpace I x,
      metricRicciAt g x (vec2 (I := I) v w) =
        (metricScalarAt g x / 3) * g.inner x v w)
    {x0 : M} (hpos : 0 < metricScalarAt g x0) :
    constantPositiveSectionalCurvatureMetric g := by
  classical
  have hdScalar : forall x : M, forall X : TangentSpace I x,
      DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
          (fun y : M => metricScalarAt g y) x (fun _ : Fin 1 => X) = 0 := by
    intro x X
    have hdimT : Module.finrank Real (TangentSpace I x) = 3 := by
      rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
      exact hdim
    have hsym : RicciSymAt (I := I) (metricRicciAt g x) :=
      metricRicciAt_symm (I := I) g x
    rcases ricciEigen3 (I := I) g (metricRicciAt g x) hdimT hsym with
      ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩
    have hinv : MetricInverseInBasis (I := I) g x basis delta3 :=
      orthonormal_invBasis3 (I := I) g basis horth
    exact dScalar_zero_ein3_at (I := I) g basis delta3 hinv hRic X
  rcases metricScalar_const_of_dScalar_zero (I := I) g hdScalar with ⟨R0, hR0_metric⟩
  have hR0_pos : 0 < R0 := by
    rw [hR0_metric x0] at hpos
    exact hpos
  refine ⟨R0 / 6, by positivity, ?_⟩
  intro x X Y
  have hdimT : Module.finrank Real (TangentSpace I x) = 3 := by
    rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
    exact hdim
  have hsym : RicciSymAt (I := I) (metricRicciAt g x) :=
    metricRicciAt_symm (I := I) g x
  rcases ricciEigen3 (I := I) g (metricRicciAt g x) hdimT hsym with
    ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩
  have htrace := riemannFromRicci3DTraceDataAt_metric (I := I) g x basis horth
  have hEinCompNeg : forall i j : Fin 3,
      ricciCompAt (I := I) basis (-(metricRicciAt g x)) i j =
        ((-metricScalarAt g x) / 3) * delta3 i j := by
    intro i j
    have hij := hRic x (basis i) (basis j)
    rw [ricciCompAt_apply]
    change -(metricRicciAt g x (vec2 (I := I) (basis i) (basis j))) =
      ((-metricScalarAt g x) / 3) * delta3 i j
    rw [hij, horth i j]
    ring
  have hRm := rm04_einstein3_at (I := I) htrace hEinCompNeg X Y
  rw [metricRm04StandardAt_apply]
  rw [hRm]
  rw [hR0_metric x]
  ring

namespace DimensionThree

theorem scalarDerivative_eq_zero_of_einstein {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
    (basis : Module.Basis (Fin 3) Real V) (gInv : Fin 3 -> Fin 3 -> Real)
    (nablaRic : V -> V -> V -> Real) (dScalar : V →ₗ[Real] Real)
    (hBianchi : forall X : V,
      (∑ i : Fin 3, ∑ j : Fin 3, gInv i j * nablaRic (basis i) (basis j) X) =
        (1 / 2 : Real) * dScalar X)
    (hEinNabla : forall A B C : V,
      nablaRic A B C = (1 / 3 : Real) * dScalar A * inner Real B C)
    (hinv : forall X : V,
      (∑ i : Fin 3, (∑ j : Fin 3, gInv i j * inner Real (basis j) X) • basis i) = X)
    (X : V) : dScalar X = 0 := by
  classical
  have hX : dScalar X =
      ∑ i : Fin 3, (∑ j : Fin 3, gInv i j * inner Real (basis j) X) * dScalar (basis i) := by
    conv_lhs => rw [← hinv X]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  have hmain : (1 / 3 : Real) * dScalar X = (1 / 2 : Real) * dScalar X := by
    calc
      (1 / 3 : Real) * dScalar X =
          (1 / 3 : Real) *
            ∑ i : Fin 3, (∑ j : Fin 3, gInv i j * inner Real (basis j) X) *
              dScalar (basis i) := by rw [hX]
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            (1 / 3 : Real) * (gInv i j * inner Real (basis j) X * dScalar (basis i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            gInv i j * nablaRic (basis i) (basis j) X := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hEinNabla]
        ring
      _ = (1 / 2 : Real) * dScalar X := hBianchi X
  linarith


end DimensionThree

end DifferentialGeometry.Geometry.Curvature

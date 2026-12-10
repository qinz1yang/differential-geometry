module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciDiag
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

noncomputable section

open scoped InnerProductSpace Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem eq_scalar_div_six_formula_of_einstein_finrank_eq_three {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace Real V]
    (R : V -> V -> V -> V -> Real)
    (hR : IsAlgCurvForm R) (Ric : V -> V -> Real) (S : Real)
    (b : OrthonormalBasis (Fin 3) Real V)
    (hRic : forall x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (hS : S = ∑ i, Ric (b i) (b i))
    (hEin : forall x z, Ric x z = (S / 3) * inner Real x z) :
    forall x y z w, R x y z w =
      (S / 6) * (inner Real x z * inner Real y w - inner Real y z * inner Real x w) := by
  intro x y z w
  rw [eq_ricci_formula_of_finrank_eq_three R hR Ric S b hRic hS x y z w]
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

theorem ricci_eq_smul_metric_of_traceFreeRicciNormSq_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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
  rcases ricciEndAt_orthonormal_of_ricciDiagAt (I := I) g horth hdiag with ⟨hT0, hT1, hT2⟩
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

open DifferentialGeometry.Topology.Manifold.Background in
theorem ricci_eq_of_normSq_le {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (x : M)
    (h : normSq0S g x 2 (metricRicciAt g x) ≤ (metricScalarAt g x) ^ 2 / 3) :
    ∀ v w : TangentSpace ThreeModel x,
      ricciTensor g x v w = metricScalarAt g x / 3 * g.inner x v w := by
  classical
  intro v w
  let Ric := metricRicciAt g x
  have hdimT : Module.finrank ℝ (TangentSpace ThreeModel x) = 3 := by
    change Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3
    simp
  have hsym : RicciSymAt (I := ThreeModel) Ric := fun X Y => metricRicciAt_symm g x X Y
  obtain ⟨basis, l1, l2, l3, horth, hdiag⟩ := ricciEigen3 (I := ThreeModel) g Ric hdimT hsym
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := ThreeModel) g x basis delta3 :=
    orthonormal_invBasis3 (I := ThreeModel) g basis horth
  have hdiagComp := hdiag.2
  simp only [ricciCompAt_apply] at hdiagComp
  have hscalar : metricScalarAt (I := ThreeModel) g x = ricciEigenScalar3 l1 l2 l3 := by
    rw [metricScalarAt_def,
      metricTracePair0SAt_eq_sum_basis (I := ThreeModel) g basis delta3 hinv Ric]
    simp only [hdiagComp]
    simp [delta3, ricciDiag3, ricciEigenScalar3, Fin.sum_univ_three]
  have hdiagFun : ∀ i j : Fin 3,
      Ric (fun a : Fin 2 => if a = 0 then basis i else basis j) = ricciDiag3 l1 l2 l3 i j := by
    intro i j
    have h := hdiagComp i j
    change Ric (fun a : Fin 2 => if a = 0 then basis i else basis j) =
      ricciDiag3 l1 l2 l3 i j at h
    exact h
  have hdiagDiag : ∀ i : Fin 3, Ric (fun _ : Fin 2 => basis i) =
      (if i = 0 then l1 else if i = 1 then l2 else l3) := by
    intro i
    have h := hdiagFun i i
    have h' : (fun a : Fin 2 => if a = 0 then basis i else basis i) = (fun _ => basis i) := by
      funext a
      by_cases ha : a = 0 <;> simp [ha]
    rw [h'] at h
    simpa [ricciDiag3] using h
  have hnorm : normSq0S (I := ThreeModel) g x 2 Ric = ricciEigenNormSq3 l1 l2 l3 := by
    rw [normSq0S_two_eq_coord (I := ThreeModel) g x basis delta3 hinv Ric]
    simp only [Fin.sum_univ_three]
    simp only [Fin.isValue, ite_self, delta3]
    rw [hdiagDiag 0, hdiagDiag 1, hdiagDiag 2,
      hdiagFun 0 1, hdiagFun 0 2, hdiagFun 1 0, hdiagFun 1 2,
      hdiagFun 2 0, hdiagFun 2 1]
    simp [ricciDiag3, ricciEigenNormSq3]
    ring
  have hle : l1 ^ 2 + l2 ^ 2 + l3 ^ 2 ≤ (l1 + l2 + l3) ^ 2 / 3 := by
    have h' := h
    rw [hnorm, hscalar] at h'
    simpa [ricciEigenNormSq3, ricciEigenScalar3] using h'
  have h12 : l1 = l2 := by
    nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l1 - l3), sq_nonneg (l2 - l3)]
  have h23 : l2 = l3 := by
    nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l1 - l3), sq_nonneg (l2 - l3)]
  have hzero : tracefreeRicciEigenNormSq3 l1 l2 l3 = 0 := by
    subst l2
    subst l3
    simp [tracefreeRicciEigenNormSq3, ricciEigenPairwiseGapSq3]
  have hmain := ricci_eq_smul_metric_of_traceFreeRicciNormSq_eq_zero (I := ThreeModel)
    Ric l1 l2 l3 horth hdiag hzero v w
  rw [metricRicciAt_apply_eq_ricciTensor] at hmain
  rw [hscalar]
  exact hmain

private theorem metricRm04LowersRm13At_leviCivita
    (g : SmoothRiemannianMetric I M) (x : M) :
    Rm04LowersRm13At (I := I) g x (metricRm13At g x) (metricRm04At g x) := by
  simpa only [metricRm13_apply, metricRm04_apply] using
    (rm04LowersRm13At_of_realizes
      (I := I) g (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
      (metricRm13 g) (metricRm04 g)
      (metricCurvatureSections g).rm13Realizes
      (metricCurvatureSections g).rm04Realizes x)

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
    have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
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
  have htrace := metricRiemannFromRicci3DTraceDataAt (I := I) g x basis horth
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
  have hRm := riemannTensor_apply_eq_neg_scalar_div_six_of_einstein (I := I) htrace hEinCompNeg X Y
  rw [metricRm04StandardAt_apply]
  rw [hRm]
  rw [hR0_metric x]
  ring

namespace DimensionThree

theorem scalarDerivative_eq_zero_of_einstein {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace Real V]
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

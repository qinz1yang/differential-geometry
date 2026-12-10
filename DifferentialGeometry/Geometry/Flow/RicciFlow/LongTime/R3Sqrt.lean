module

public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DuhamelWindow
public import DifferentialGeometry.Geometry.Hyperbolic.CuspCurvatureFields
public import DifferentialGeometry.Topology.Order.Interval
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Order.IsLUB
public import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalSplitting

public section
section

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci DifferentialGeometry.RicciFlow
open Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem defectJet0_apply (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := M))
    (h : SmoothRiemannianMetric (𝓡 3) M) (r : ℝ) (x : M) (slots : Fin 2 → TangentSpace (𝓡 3) x) :
    defectJet S h 0 r x slots =
      (S.metric r).inner x (slots 0) (slots 1) +
        2 * r * ricciTensor (S.metric r) x (slots 0) (slots 1) := by
  have e1 : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := 𝓡 3) (S.metric r) h 0 x slots =
      (S.metric r).inner x (slots 0) (slots 1) := by
    simp [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv, MetricCompatibility.Tensor.metricTensorField]
  have e2 : nablaRicReal (I := 𝓡 3) (fun _ s => S.metric s) h 0 0 r x slots =
      ricciTensor (S.metric r) x (slots 0) (slots 1) := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    unfold nablaRicReal Bounds.ricCovTower
    have hv : vec2 (slots 0) (slots 1) = slots := by
      funext a; fin_cases a <;> rfl
    rw [hv]
    change ((CovariantDerivative.ricciSection (I := 𝓡 3) (M := M)
      (leviCivitaConnection (S.metric r)) _ x).domDomCongr (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv 0)) slots = _
    rw [CovariantDerivative.ricciSection_apply]
    rfl
  have e3 : defectJet S h 0 r x slots = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := 𝓡 3) (S.metric r) h 0 x slots +
      (2 * r) * nablaRicReal (I := 𝓡 3) (fun _ s => S.metric s) h 0 0 r x slots := rfl
  rw [e3, e1, e2]

end DifferentialGeometry.RicciFlow.LongTime
end
end

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem sqrt_normSq0S_defect0_le (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := M))
    (h : SmoothRiemannianMetric (𝓡 3) M) (r : ℝ) (x : M) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ w : TangentSpace (𝓡 3) x,
      |(S.metric r).inner x w w + 2 * r * ricciTensor (S.metric r) x w w| ≤
        c * h.inner x w w) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S h x 2 (defectJet S h 0 r x)) ≤ 3 * c := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := 𝓡 3) h x
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := 𝓡 3) h x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)))) := by
    intro i j
    constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) := ⟨h.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace (𝓡 3) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : M => TangentSpace (𝓡 3) y) x
  let : InnerProductSpace ℝ (TangentSpace (𝓡 3) x) :=
    Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace (𝓡 3) y) x
  have hinner : ∀ u v : TangentSpace (𝓡 3) x, (inner ℝ u v : ℝ) = h.inner x u v :=
    fun _ _ => rfl
  have hon : Orthonormal ℝ (fun i => basis i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    exact hON i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range basis) := le_of_eq basis.span_eq.symm
  let ob : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x))) ℝ
      (TangentSpace (𝓡 3) x) := OrthonormalBasis.mk hon hsp
  have hob : (⇑ob : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) → TangentSpace (𝓡 3) x) = basis :=
    OrthonormalBasis.coe_mk hon hsp
  let B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) x) :=
    LinearMap.mk₂ ℝ
      (fun v w => (S.metric r).inner x v w + 2 * r * ricciTensor (S.metric r) x v w)
      (fun v v' w => by simp only [map_add, add_apply]; ring)
      (fun a v w => by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
      (fun v w w' => by simp only [map_add]; ring)
      (fun a v w => by simp only [map_smul]; ring)
  have hp := fun v w : TangentSpace (𝓡 3) x => (S.metric r).symm x v w
  have hR := fun v w : TangentSpace (𝓡 3) x => ricciTensor_symm (S.metric r) x v w
  have hBs : LinearMap.BilinForm.IsSymm B := by
    refine ⟨fun v w => ?_⟩
    simp only [B, LinearMap.mk₂_apply]
    rw [hp v w, hR v w]
  have hqB : ∀ w : TangentSpace (𝓡 3) x, |B w w| ≤ c * inner ℝ w w := by
    intro w
    simpa only [B, LinearMap.mk₂_apply, hinner] using hq w
  have hsum := LinearMap.BilinForm.sum_sq_le_card_sq_of_quadratic_bound B hBs hc hqB ob
  have hcomp : ∀ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
      component0S basis (defectJet S h 0 r x) slots =
        B (basis (slots 0)) (basis (slots 1)) := by
    intro slots
    rw [component0S_apply, defectJet0_apply]
    change (S.metric r).inner x (basis (slots 0)) (basis (slots 1)) +
      2 * r * ricciTensor (S.metric r) x (basis (slots 0)) (basis (slots 1)) =
      B (basis (slots 0)) (basis (slots 1))
    simp only [B, LinearMap.mk₂_apply]
  have hdouble : (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        (component0S basis (defectJet S h 0 r x) slots) ^ 2) =
      ∑ i, ∑ j, (B (basis i) (basis j)) ^ 2 := by
    simp_rw [hcomp]
    rw [show (∑ i, ∑ j, (B (basis i) (basis j)) ^ 2) =
        ∑ p : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
          (B (basis p.1)) (basis p.2) ^ 2 from
      (Fintype.sum_prod_type (fun p : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) =>
        (B (basis p.1)) (basis p.2) ^ 2)).symm]
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)))) _ _ ?_
    intro slots
    rfl
  have hcompSum : (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        (component0S basis (defectJet S h 0 r x) slots) ^ 2) ≤
      ((Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) * c) ^ 2 := by
    rw [hdouble]
    simpa only [hob] using hsum
  have hcard : (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) = 3 := by
    rw [hdim]; norm_num
  have hbound : Real.sqrt (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        (component0S basis (defectJet S h 0 r x) slots) ^ 2) ≤ 3 * c := by
    calc
      Real.sqrt (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
          (component0S basis (defectJet S h 0 r x) slots) ^ 2)
          ≤ Real.sqrt (((Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) * c) ^ 2) :=
            Real.sqrt_le_sqrt hcompSum
      _ = (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) * c :=
            Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)
      _ = 3 * c := by rw [hcard]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := 𝓡 3) h x 2 basis hinv (defectJet S h 0 r x)]
  exact hbound

end DifferentialGeometry.RicciFlow.LongTime

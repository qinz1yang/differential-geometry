module

public import DifferentialGeometry.Geometry.Coordinates.Tensor.BasisEvaluation
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Geometry.Coordinates.Tensor
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator.Tensor


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_right_sum (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x) {d : ℕ} (c : Fin d → ℝ) (v : Fin d → TangentSpace I x) :
    g.inner x u (∑ b, c b • v b) = ∑ b, c b * g.inner x u (v b) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun b _ => by rw [map_smul, smul_eq_mul])

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_left_sum (g : SmoothRiemannianMetric I M) (x : M)
    {d : ℕ} (c : Fin d → ℝ) (v : Fin d → TangentSpace I x) (u : TangentSpace I x) :
    g.inner x (∑ a, c a • v a) u = ∑ a, c a * g.inner x (v a) u := by
  have h1 : g.inner x (∑ a, c a • v a) = ∑ a, c a • g.inner x (v a) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [map_smul])
  rw [h1, sum_apply]
  exact Finset.sum_congr rfl (fun a _ => by
    rw [smul_apply, smul_eq_mul])

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_orthonormal_pair (g₁ : SmoothRiemannianMetric I M) (x : M)
    {d : ℕ} (B : Fin d → TangentSpace I x)
    (hB : ∀ a b, g₁.inner x (B a) (B b) = if a = b then (1 : ℝ) else 0)
    (c c' : Fin d → ℝ) :
    g₁.inner x (∑ a, c a • B a) (∑ b, c' b • B b) = ∑ a, c a * c' a := by
  rw [metric_inner_left_sum (I := I) (M := M) g₁ x c B]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [metric_inner_right_sum (I := I) (M := M) g₁ x (B a) c' B]
  congr 1
  rw [Finset.sum_congr rfl (fun b _ => by rw [hB a b, mul_ite, mul_one, mul_zero])]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_univ a)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem weight_row_g0norm_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {δ δW : ℝ}
    (h1mδ : (0 : ℝ) < 1 - δ) (hδW0 : 0 ≤ δW)
    (hcomp : ∀ u : TangentSpace I x,
      (1 - δ) * g₀.inner x u u ≤ g₁.inner x u u)
    {d : ℕ} (B : Fin d → TangentSpace I x)
    (hB : ∀ a b, g₁.inner x (B a) (B b) = if a = b then (1 : ℝ) else 0)
    (Wx : Tensor0SSpace 2 I x)
    (hWx : ∀ v w : TangentSpace I x,
      |Tensor0SSpace.eval Wx ![v, w]| ≤
        δW * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w))
    (a : Fin d) :
    g₀.inner x
        (∑ b, Tensor0SSpace.eval Wx ![B a, B b] • B b)
        (∑ b, Tensor0SSpace.eval Wx ![B a, B b] • B b) ≤
      δW ^ 2 / (1 - δ) ^ 3 := by
  classical
  have hB0 : ∀ a, g₀.inner x (B a) (B a) ≤ 1 / (1 - δ) := by
    intro a
    have hdiag : g₁.inner x (B a) (B a) = 1 := by
      simpa using hB a a
    have h := hcomp (B a)
    rw [le_div_iff₀ h1mδ]
    nlinarith
  set c : Fin d → ℝ := fun b => Tensor0SSpace.eval Wx ![B a, B b] with hc_def
  set w : TangentSpace I x := ∑ b, c b • B b with hw_def
  set X : ℝ := g₁.inner x w w with hX_def
  have hX_sum : X = ∑ b, c b * c b := by
    rw [hX_def, hw_def]
    exact metric_inner_orthonormal_pair (I := I) (M := M) g₁ x B hB c c
  have hX0 : 0 ≤ X := by
    rw [hX_sum]
    exact Finset.sum_nonneg (fun b _ => mul_self_nonneg _)
  have hupd : ∀ z : TangentSpace I x, (![B a, z] : Fin 2 → TangentSpace I x) =
      Function.update ![B a, B a] 1 z := by
    intro z
    funext i
    fin_cases i <;> simp [Function.update]
  have hWaw : Tensor0SSpace.eval Wx ![B a, w] = X := by
    rw [hupd w, hw_def]
    have hms : Tensor0SSpace.eval Wx
        (Function.update ![B a, B a] 1 (∑ b, c b • B b)) =
        ∑ b, Tensor0SSpace.eval Wx
          (Function.update ![B a, B a] 1 (c b • B b)) :=
      Wx.toMultilinearMap.map_update_sum Finset.univ (1 : Fin 2)
        (fun b => c b • B b) ![B a, B a]
    rw [hms]
    have hterm : ∀ b : Fin d,
      Tensor0SSpace.eval Wx
            (Function.update ![B a, B a] 1 (c b • B b)) =
          c b * c b := by
      intro b
      have hcb : Wx ![B a, B b] = c b := by
        change Tensor0SSpace.eval Wx ![B a, B b] = c b
        exact (congrFun hc_def b).symm
      change Wx (Function.update ![B a, B a] 1 (c b • B b)) = c b * c b
      rw [Tensor0SSpace.map_update_smul Wx ![B a, B a]
        (1 : Fin 2) (c b) (B b), ← hupd (B b),
        smul_eq_mul, hcb]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), ← hX_sum]
  have hg0w : g₀.inner x w w ≤ X / (1 - δ) := by
    have h1 := hcomp w
    rw [← hX_def] at h1
    rw [le_div_iff₀ h1mδ]
    nlinarith [h1]
  have hkey : X ≤ (δW / (1 - δ)) * Real.sqrt X := by
    have h1 : |Tensor0SSpace.eval Wx ![B a, w]| ≤
        δW * Real.sqrt (g₀.inner x (B a) (B a)) * Real.sqrt (g₀.inner x w w) :=
      hWx (B a) w
    rw [hWaw, abs_of_nonneg hX0] at h1
    have h2 : Real.sqrt (g₀.inner x (B a) (B a)) ≤ Real.sqrt (1 / (1 - δ)) :=
      Real.sqrt_le_sqrt (hB0 a)
    have h3 : Real.sqrt (g₀.inner x w w) ≤ Real.sqrt (X * (1 / (1 - δ))) := by
      refine Real.sqrt_le_sqrt ?_
      rw [mul_one_div]
      exact hg0w
    have h4 : Real.sqrt (X * (1 / (1 - δ))) =
        Real.sqrt X * Real.sqrt (1 / (1 - δ)) := Real.sqrt_mul hX0 _
    have h1mδ_inv_nonneg : (0 : ℝ) ≤ 1 / (1 - δ) := by positivity
    have h5 : X ≤ δW * Real.sqrt (1 / (1 - δ)) *
        (Real.sqrt X * Real.sqrt (1 / (1 - δ))) := by
      calc X ≤ δW * Real.sqrt (g₀.inner x (B a) (B a)) * Real.sqrt (g₀.inner x w w) := h1
        _ ≤ δW * Real.sqrt (1 / (1 - δ)) * Real.sqrt (g₀.inner x w w) := by
            have h6 := mul_le_mul_of_nonneg_left h2 hδW0
            exact mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
        _ ≤ δW * Real.sqrt (1 / (1 - δ)) *
            (Real.sqrt X * Real.sqrt (1 / (1 - δ))) := by
            rw [← h4]
            exact mul_le_mul_of_nonneg_left h3
              (mul_nonneg hδW0 (Real.sqrt_nonneg _))
    calc X ≤ δW * Real.sqrt (1 / (1 - δ)) *
          (Real.sqrt X * Real.sqrt (1 / (1 - δ))) := h5
      _ = δW * (Real.sqrt (1 / (1 - δ)) * Real.sqrt (1 / (1 - δ))) * Real.sqrt X := by
          ring
      _ = δW * (1 / (1 - δ)) * Real.sqrt X := by
          rw [Real.mul_self_sqrt h1mδ_inv_nonneg]
      _ = (δW / (1 - δ)) * Real.sqrt X := by ring
  have hXle : X ≤ (δW / (1 - δ)) ^ 2 := by
    have hc_nn : (0 : ℝ) ≤ δW / (1 - δ) := div_nonneg hδW0 (le_of_lt h1mδ)
    nlinarith [hkey, Real.sq_sqrt hX0, Real.sqrt_nonneg X,
      sq_nonneg (Real.sqrt X - δW / (1 - δ))]
  calc g₀.inner x w w ≤ X / (1 - δ) := hg0w
    _ ≤ (δW / (1 - δ)) ^ 2 / (1 - δ) := by gcongr
    _ = δW ^ 2 / (1 - δ) ^ 3 := by
        field_simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem cometricBasis_trace_eq_chartInvGram (g₁ : SmoothRiemannianMetric I M) (x : M)
    (F : E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k : Fin (Module.finrank ℝ E),
        F (cometricLmodel (I := I) g₁ x
            (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k l •
          F ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) := by
  classical
  set L₁ : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (cometricLmodel (I := I) g₁ x).comp
      (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)) with hL₁
  set F' : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := F.comp L₁ with hF'
  have hFapp : ∀ (φ : E →L[ℝ] ℝ) (v : E),
      F' φ v = F (cometricLmodel (I := I) g₁ x
          (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)) v := by
    intro φ v
    rfl
  have htrace :=
    (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.cDualBasis_trace_basis_indep
      (E := E) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) F').symm
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        F (cometricLmodel (I := I) g₁ x
            (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k)) =
      ∑ k : Fin (Module.finrank ℝ E),
        F' ((Module.finBasis ℝ E).cDualBasis k) ((Module.finBasis ℝ E) k) from
    Finset.sum_congr rfl (fun k _ => (hFapp _ _).symm)]
  rw [htrace]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hFapp ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis k)
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)]
  rw [cometricLmodel_covectorOfCLM_cDualBasis_eq_chartBasis_sum (I := I) g₁ x k]
  change F (tangentSpaceModelContinuousLinearEquiv (I := I) x
      (∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k l • DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x l))
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) = _
  rw [map_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_smul, map_smul, smul_apply, DifferentialGeometry.Geometry.Coordinates.Frame.tangent_model_equiv_centered_chart_basis]


end DifferentialGeometry.Geometry.Operator.Tensor

end

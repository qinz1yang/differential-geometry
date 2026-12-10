module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sqrt_normSq0S_sub_le_of_hasDerivWithinAt
    (g : SmoothRiemannianMetric I M) (x : M) (q : ℕ)
    (A B : ℝ → TensorField.Tensor0SSpace q I x) {a b L : ℝ}
    (hderiv : ∀ t ∈ Icc a b, ∀ v : Fin q → TangentSpace I x,
      HasDerivWithinAt (fun r => A r v) (B t v) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, Real.sqrt (FiberMetric.normSq0S g x q (B t)) ≤ L)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Real.sqrt (FiberMetric.normSq0S g x q (A s - A t)) ≤ L * |s - t| := by
  classical
  obtain ⟨basis, horth⟩ := Coordinates.exists_orthonormal_basis g x
  have hinv := Coordinates.metricInverseInBasis_of_orthonormal g basis horth
  let c := fun slots r => TensorField.Coordinates.component0S basis (A r) slots
  let c' := fun slots r => TensorField.Coordinates.component0S basis (B r) slots
  have hc (slots) (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (c slots) (c' slots r) (Icc a b) r :=
    hderiv r hr (fun i => basis (slots i))
  have hb (r : ℝ) (hr : r ∈ Icc a b) : Real.sqrt (∑ slots, (c' slots r) ^ 2) ≤ L := by
    rw [← Coordinates.normSq0S_identity_eq_sum_sq g x q basis hinv]
    exact hbound r hr
  let e := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : (Fin q → Fin (Module.finrank ℝ (TangentSpace I x))) => ℝ)
  let F : ℝ → EuclideanSpace ℝ
      (Fin q → Fin (Module.finrank ℝ (TangentSpace I x))) :=
    fun r => e.symm (fun slots => c slots r)
  let F' : ℝ → EuclideanSpace ℝ
      (Fin q → Fin (Module.finrank ℝ (TangentSpace I x))) :=
    fun r => e.symm (fun slots => c' slots r)
  have hn (d : (Fin q → Fin (Module.finrank ℝ (TangentSpace I x))) → ℝ) :
      ‖(e.symm d : EuclideanSpace ℝ
        (Fin q → Fin (Module.finrank ℝ (TangentSpace I x))))‖ =
        Real.sqrt (∑ slots, (d slots) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro slots _
    rw [PiLp.continuousLinearEquiv_symm_apply, Real.norm_eq_abs, sq_abs]
  have hd (r : ℝ) (hr : r ∈ Icc a b) : HasDerivWithinAt F (F' r) (Icc a b) r := by
    have hh : HasDerivWithinAt
        (fun r : ℝ => (fun slots => c slots r :
          (Fin q → Fin (Module.finrank ℝ (TangentSpace I x))) → ℝ))
        (fun slots => c' slots r) (Icc a b) r := by
      rw [hasDerivWithinAt_pi]
      exact fun slots => hc slots r hr
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt r hh
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun r hr => (hn _).trans_le (hb r hr)) (convex_Icc a b) ht hs
  have hsub : F s - F t = e.symm (fun slots => c slots s - c slots t) := by
    simp only [F, ← map_sub]
    rfl
  rw [hsub, hn, Real.norm_eq_abs] at hm
  rw [Coordinates.normSq0S_identity_eq_sum_sq g x q basis hinv]
  exact hm

end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S

module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart.JetNormEquivalence
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
theorem fiberNorm_smul (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (t : ℝ)
    (A : Tensor0SSpace s I x) :
    tensor0SFiberNorm g x s (t • A) = |t| * tensor0SFiberNorm g x s A := by
  unfold tensor0SFiberNorm normSq0S
  rw [inner0S_smul_left, inner0S_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

variable [T2Space M]

theorem chartCovModelRevUnif_iter (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I c).target) (s j : ℕ) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Set M, IsOpen W → K ⊆ (extChartAt I c).symm ⁻¹' W →
      ∀ T : (p : M) → Tensor0SSpace s I p,
      ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
        (fun p => (⟨p, T p⟩ : TotalSpace (Tensor0SModel s ℝ E)
          (fun q => Tensor0SSpace s I q))) W →
      ∀ y ∈ K,
        ‖iteratedFDeriv ℝ k (tensor0SModelInChart (s + j) c
          (iteratedMetricCovariantDerivative g s T j)) y‖ ≤
        C * ∑ i ∈ Finset.range (j + k + 1), ‖iteratedFDeriv ℝ i
          (tensor0SModelInChart (s + 0) c (iteratedMetricCovariantDerivative g s T 0)) y‖ := by
  induction j with
  | zero =>
    intro k
    refine ⟨1, zero_le_one, fun W _ _ T _ y _ => ?_⟩
    rw [one_mul]
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i
      (tensor0SModelInChart (s + 0) c (iteratedMetricCovariantDerivative g s T 0)) y‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  | succ j ih =>
    intro k
    choose Cf hCf0 hCf using ih
    obtain ⟨MΓ, hMΓ, hΓ⟩ := connChart_bound g c hK hKt k
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    set b := ‖corrBilin (E := E) (s + j)‖
    have hb : 0 ≤ b := norm_nonneg (corrBilin (E := E) (s + j))
    set A := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf (k - i)
    have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hCf0 _))
    refine ⟨Cf (k + 1) + b * MΓ * A,
      add_nonneg (hCf0 _) (mul_nonneg (mul_nonneg hb hMΓ) hA0),
      fun W hW hKW T hT y hy => ?_⟩
    have hV := isOpen_chartSet (I := I) c hW
    have hyV : y ∈ (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W := ⟨hKt hy, hKW hy⟩
    set G : ℕ → ℝ := fun n => ‖iteratedFDeriv ℝ n
      (tensor0SModelInChart (s + 0) c (iteratedMetricCovariantDerivative g s T 0)) y‖ with hGdef
    have hG : ∀ n, 0 ≤ G n := fun n => norm_nonneg _
    set S := ∑ i ∈ Finset.range (j + 1 + k + 1), G i
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => hG i)
    have hstep := (iter_step g s T c hW hT hyV j k).2
    simp only at hstep
    rw [iteratedFDerivWithin_of_isOpen k hV hyV,
      iteratedFDerivWithin_of_isOpen (k + 1) hV hyV] at hstep
    have h1 : ‖iteratedFDeriv ℝ (k + 1) (tensor0SModelInChart (s + j) c
        (iteratedMetricCovariantDerivative g s T j)) y‖ ≤ Cf (k + 1) * S := by
      refine (hCf (k + 1) W hW hKW T hT y hy).trans (le_of_eq ?_)
      rw [show j + (k + 1) + 1 = j + 1 + k + 1 by omega]
    have hR : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (connectionEndomorphismInChartL
          (leviCivitaConnection g) c)
          ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) y‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (tensor0SModelInChart (s + j) c
          (iteratedMetricCovariantDerivative g s T j))
          ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) y‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf (k - i) * (MΓ * S) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : i ≤ k := by simp at hi; omega
      have hΓi : ‖iteratedFDerivWithin ℝ i (connectionEndomorphismInChartL
          (leviCivitaConnection g) c)
          ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) y‖ ≤ MΓ := by
        rw [iteratedFDerivWithin_of_isOpen i hV hyV]
        exact hΓ i hi' y hy
      have hFi := (hCf (k - i) W hW hKW T hT y hy).trans
        (mul_le_mul_of_nonneg_left (sum_mono G hG (show j + (k - i) + 1 ≤ j + 1 + k + 1 by omega))
          (hCf0 _))
      rw [← iteratedFDerivWithin_of_isOpen (k - i) hV hyV] at hFi
      have hc : (0 : ℝ) ≤ k.choose i := Nat.cast_nonneg _
      have hFn : (0 : ℝ) ≤ ‖iteratedFDerivWithin ℝ (k - i) (tensor0SModelInChart (s + j) c
          (iteratedMetricCovariantDerivative g s T j))
          ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) y‖ := norm_nonneg _
      calc (k.choose i : ℝ) * _ * _ ≤ (k.choose i : ℝ) * MΓ * (Cf (k - i) * S) := mul_le_mul (mul_le_mul_of_nonneg_left hΓi hc) hFi hFn (mul_nonneg hc hMΓ)
        _ = _ := by ring
    rw [← Finset.sum_mul] at hR
    have hbR := mul_le_mul_of_nonneg_left hR hb
    calc _ ≤ _ := hstep
      _ ≤ Cf (k + 1) * S + b * (A * (MΓ * S)) := add_le_add h1 hbR
      _ = _ := by ring

theorem chartCovModelRevUnif (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I c).target) (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Set M, IsOpen W → K ⊆ (extChartAt I c).symm ⁻¹' W →
      ∀ T : (p : M) → Tensor0SSpace s I p,
      ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
        (fun p => (⟨p, T p⟩ : TotalSpace (Tensor0SModel s ℝ E)
          (fun q => Tensor0SSpace s I q))) W →
      ∀ y ∈ K, ‖tensor0SModelInChart (s + j) c (iteratedMetricCovariantDerivative g s T j) y‖ ≤
        C * ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (tensor0SModelInChart s c T) y‖ := by
  obtain ⟨C, hC, h⟩ := chartCovModelRevUnif_iter g c hK hKt s j 0
  refine ⟨C, hC, fun W hW hKW T hT y hy => ?_⟩
  have h0 := h W hW hKW T hT y hy
  rw [norm_iteratedFDeriv_zero] at h0
  exact h0

end DifferentialGeometry.RicciFlow.LongTime

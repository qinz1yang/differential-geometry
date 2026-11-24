module

public import Mathlib.Analysis.Normed.Group.Tannery
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.WeylSummability
public import DifferentialGeometry.Analysis.Spectral.HilbertScale.Continuity

import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_tsum_weighted_sq_of_coeff_of_summable_bound {ι α : Type*} {l : Filter α}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f : α → ι → ℝ} {v : ι → ℝ}
    (hcoeff : ∀ i, Tendsto (fun x => f x i) l (𝓝 (v i)))
    {B : ι → ℝ} (hB : Summable B)
    (hbound : ∀ᶠ x in l, ∀ i, w i * (f x i) ^ 2 ≤ B i)
    (hv : Summable (fun i => w i * (v i) ^ 2)) :
    Tendsto (fun x => ∑' i, w i * (f x i - v i) ^ 2) l (𝓝 0) := by
  have hsum : Summable (fun i => 2 * B i + 2 * (w i * (v i) ^ 2)) :=
    (hB.mul_left 2).add (hv.mul_left 2)
  have hlim : Tendsto
      (fun x => ∑' i, w i * (f x i - v i) ^ 2) l (𝓝 (0 : ℝ)) := by
    have hlim := tendsto_tsum_of_dominated_convergence hsum
      (fun i => ((hcoeff i).sub_const (v i)).pow 2 |>.const_mul (w i))
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, tsum_zero] at hlim
    apply hlim
    filter_upwards [hbound] with x hx i
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw i) (sq_nonneg _))]
    have hsq : (f x i - v i) ^ 2 ≤ 2 * (f x i) ^ 2 + 2 * (v i) ^ 2 := by
      nlinarith [sq_nonneg (f x i + v i)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (hw i), hx i]
  exact hlim

end DifferentialGeometry.Analysis
end

section
open DifferentialGeometry.Geometry.Curvature
open Manifold Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

theorem tendsto_of_coeff_of_summable_bound {α : Type*} {l : Filter α}
    {f : α → TensorHs (I := I) (M := M) g r s σ}
    {v : TensorHs (I := I) (M := M) g r s σ}
    (hcoeff : ∀ i, Tendsto (fun x => (f x).coeff i) l (𝓝 (v.coeff i)))
    {B : TensorEigenIdx (I := I) (M := M) g r s → ℝ} (hB : Summable B)
    (hbound : ∀ᶠ x in l, ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * ((f x).coeff i) ^ 2 ≤ B i) :
    Tendsto f l (𝓝 v) := by
  have hlim : Tendsto
      (fun x => ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        ((f x).coeff i - v.coeff i) ^ 2) l (𝓝 (0 : ℝ)) :=
    DifferentialGeometry.Analysis.tendsto_tsum_weighted_sq_of_coeff_of_summable_bound
      (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ) hcoeff hB hbound
      v.weighted_summable
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hlim
  have hsub : ∀ x i, (f x - v).coeff i = (f x).coeff i - v.coeff i := by
    intro x i
    simp only [sub_eq_add_neg, add_coeff, neg_coeff]
  simpa only [Real.sqrt_zero, Function.comp_def, norm_eq_sqrt_tsum, hsub] using hroot

theorem continuousOn_of_coeff_of_summable_bound {α : Type*} [TopologicalSpace α]
    {K : Set α} {f : α → TensorHs (I := I) (M := M) g r s σ}
    (hcoeff : ∀ i, ContinuousOn (fun x => (f x).coeff i) K)
    {B : TensorEigenIdx (I := I) (M := M) g r s → ℝ} (hB : Summable B)
    (hbound : ∀ x ∈ K, ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * ((f x).coeff i) ^ 2 ≤ B i) :
    ContinuousOn f K := by
  intro x hx
  exact tendsto_of_coeff_of_summable_bound (fun i => hcoeff i x hx) hB
    (mem_of_superset self_mem_nhdsWithin fun y hy => hbound y hy)

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs
end

section
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry

open _root_.Bundle _root_.Manifold MeasureTheory Set Filter
open scoped _root_.Manifold _root_.Topology ContDiff ENNReal BigOperators

namespace Analysis
namespace Parabolic
namespace TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem tensorHs_continuousOn_of_coeff_of_higher_mass
    (g : SmoothRiemannianMetric I M) {σ σ' : ℝ}
    (hσσ' : ((weylSobolevExp (E := E) : ℕ) : ℝ) < σ' - σ)
    {s : Set ℝ} (W : ℝ → TensorHs (I := I) (M := M) g 0 2 σ)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hcoeff : ∀ t ∈ s, ∀ i, (W t).coeff i = φ i t)
    (hφ_cont : ∀ i, ContinuousOn (φ i) s)
    {Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ} (hCmaj : Summable Cmaj)
    (hmass : ∀ i, ∀ t ∈ s,
      tensorSobolevWeight (I := I) (M := M) i σ' * (φ i t) ^ 2 ≤ Cmaj i) :
    ContinuousOn W s := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hs
    have hCmaj_nn : ∀ i, 0 ≤ Cmaj i := by
      intro i
      exact (mul_nonneg
        (tensorSobolevWeight_nonneg (I := I) (M := M) i σ')
        (sq_nonneg (φ i t₀))).trans (hmass i t₀ ht₀)
    let C : ℝ := Real.sqrt (∑' i, Cmaj i)
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    have hC2 : C ^ 2 = ∑' i, Cmaj i :=
      Real.sq_sqrt (tsum_nonneg hCmaj_nn)
    have hw : ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
        0 < tensorSobolevWeight (I := I) (M := M) i σ :=
      fun i => tensorSobolevWeight_pos (I := I) (M := M) i σ
    have hw' : ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
        0 < tensorSobolevWeight (I := I) (M := M) i σ' :=
      fun i => tensorSobolevWeight_pos (I := I) (M := M) i σ'
    have hratio_eq : (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
        tensorSobolevWeight (I := I) (M := M) i σ /
          tensorSobolevWeight (I := I) (M := M) i σ') =
        fun i => tensorSobolevWeight (I := I) (M := M) i (-(σ' - σ)) := by
      funext i
      have hbase : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
        lt_of_lt_of_le one_pos (one_le_one_add_lambda (I := I) (M := M) i)
      unfold tensorSobolevWeight
      rw [← Real.rpow_sub hbase, show σ - σ' = -(σ' - σ) by ring]
    have hratio : Summable (fun i =>
        tensorSobolevWeight (I := I) (M := M) i σ /
          tensorSobolevWeight (I := I) (M := M) i σ') :=
      hratio_eq ▸ tensorEigen_summable_negpow (I := I) (M := M) g (σ' - σ) hσσ'
    have hmass_le : ∀ t ∈ s, ∀ i,
        tensorSobolevWeight (I := I) (M := M) i σ' * (φ i t) ^ 2 ≤ C ^ 2 := by
      intro t ht i
      have hsum : Summable (fun j =>
          tensorSobolevWeight (I := I) (M := M) j σ' * (φ j t) ^ 2) :=
        Summable.of_nonneg_of_le
          (fun j => mul_nonneg
            (tensorSobolevWeight_nonneg (I := I) (M := M) j σ')
            (sq_nonneg (φ j t)))
          (fun j => hmass j t ht) hCmaj
      have hterm_le := Summable.le_tsum hsum i
        (fun j _ => mul_nonneg
          (tensorSobolevWeight_nonneg (I := I) (M := M) j σ')
          (sq_nonneg (φ j t)))
      have htotal_le : (∑' j,
          tensorSobolevWeight (I := I) (M := M) j σ' * (φ j t) ^ 2) ≤ C ^ 2 := by
        rw [hC2]
        exact hsum.tsum_le_tsum (fun j => hmass j t ht) hCmaj
      exact hterm_le.trans htotal_le
    have hbound : ∀ t ∈ s, Summable (fun i =>
        tensorSobolevWeight (I := I) (M := M) i σ' * (φ i t) ^ 2) ∧
        (∑' i, tensorSobolevWeight (I := I) (M := M) i σ' * (φ i t) ^ 2) ≤ C ^ 2 := by
      intro t ht
      refine ⟨Summable.of_nonneg_of_le
        (fun i => mul_nonneg
          (tensorSobolevWeight_nonneg (I := I) (M := M) i σ')
          (sq_nonneg (φ i t)))
        (fun i => hmass i t ht) hCmaj, ?_⟩
      rw [hC2]
      exact (Summable.of_nonneg_of_le
        (fun i => mul_nonneg
          (tensorSobolevWeight_nonneg (I := I) (M := M) i σ')
          (sq_nonneg (φ i t)))
        (fun i => hmass i t ht) hCmaj).tsum_le_tsum (fun i => hmass i t ht) hCmaj
    have hscalar : ContinuousOn (fun t => ∑' i,
        tensorSobolevWeight (I := I) (M := M) i σ * (φ i t) ^ 2) s := by
      exact DifferentialGeometry.Analysis.Spectral.continuousOn_tsum_weighted_sq_of_coeff_of_summable_weight_ratio
        (w := fun i => tensorSobolevWeight (I := I) (M := M) i σ)
        (w' := fun i => tensorSobolevWeight (I := I) (M := M) i σ')
        hw hw' hratio (x := fun t i => φ i t) hφ_cont
        (fun t ht => by
          simpa only [hcoeff t ht] using (W t).weighted_summable)
        hC hbound
    let B : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ := fun i =>
      C ^ 2 * (tensorSobolevWeight (I := I) (M := M) i σ /
        tensorSobolevWeight (I := I) (M := M) i σ')
    have hB : Summable B := by
      exact hratio.mul_left (C ^ 2)
    refine TensorHs.continuousOn_of_coeff_of_summable_bound ?_ hB ?_
    · intro i
      exact (hφ_cont i).congr (fun t ht => hcoeff t ht i)
    · intro t ht i
      rw [hcoeff t ht i]
      have hle := hmass_le t ht i
      have hratio_nonneg : 0 ≤ tensorSobolevWeight (I := I) (M := M) i σ /
          tensorSobolevWeight (I := I) (M := M) i σ' :=
        div_nonneg
          (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
          (tensorSobolevWeight_nonneg (I := I) (M := M) i σ')
      calc
        tensorSobolevWeight (I := I) (M := M) i σ * (φ i t) ^ 2 =
            (tensorSobolevWeight (I := I) (M := M) i σ /
              tensorSobolevWeight (I := I) (M := M) i σ') *
              (tensorSobolevWeight (I := I) (M := M) i σ' * (φ i t) ^ 2) := by
          field_simp [ne_of_gt (hw' i)]
        _ ≤ (tensorSobolevWeight (I := I) (M := M) i σ /
              tensorSobolevWeight (I := I) (M := M) i σ') * C ^ 2 :=
          mul_le_mul_of_nonneg_left hle hratio_nonneg
        _ = B i := by ring
  · intro t ht
    exact False.elim (hs ⟨t, ht⟩)

omit [NeZero (Module.finrank ℝ E)] in
theorem mass_le_of_compact
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {σ σ' : ℝ}
    (hneg_sum : Summable (fun i : TensorEigenIdx
      (I := I) (M := M) g r s =>
        tensorSobolevWeight (I := I) (M := M) i (-(σ' - σ))))
    {K : Set ℝ}
    (hK : IsCompact K)
    (W : ℝ → TensorHs (I := I) (M := M) g r s σ')
    (hW : ContinuousOn W K)
    (φ : TensorEigenIdx (I := I) (M := M) g r s → ℝ → ℝ)
    (hcoeff : ∀ t ∈ K, ∀ i, (W t).coeff i = φ i t) :
    ∃ B : TensorEigenIdx (I := I) (M := M) g r s → ℝ,
      Summable B ∧
        ∀ i, ∀ t ∈ K,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (φ i t) ^ 2 ≤ B i := by
  classical
  have hnorm : ContinuousOn (fun t => ‖W t‖) K :=
    continuous_norm.comp_continuousOn hW
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnorm
  let C0 : ℝ := max C 0
  have hC0 : 0 ≤ C0 := by
    exact le_max_right _ _
  let negWeight : TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => tensorSobolevWeight (I := I) (M := M) i (-(σ' - σ))
  have hneg_sum' : Summable negWeight := by
    simpa only [negWeight] using hneg_sum
  let B : TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => C0 ^ 2 * negWeight i
  have hB : Summable B := by
    exact hneg_sum'.mul_left (C0 ^ 2)
  refine ⟨B, hB, ?_⟩
  intro i t ht
  have hCt : ‖W t‖ ≤ C0 := by
    exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hterm :
      tensorSobolevWeight (I := I) (M := M) i σ' *
          ((W t).coeff i) ^ 2 ≤ ‖W t‖ ^ 2 := by
    rw [TensorHs.norm_sq_eq_tsum]
    refine Summable.le_tsum (W t).weighted_summable i (fun j _ => ?_)
    exact mul_nonneg
      (tensorSobolevWeight_nonneg (I := I) (M := M) j σ')
      (sq_nonneg _)
  have htermC :
      tensorSobolevWeight (I := I) (M := M) i σ' *
          ((W t).coeff i) ^ 2 ≤ C0 ^ 2 := by
    exact hterm.trans ((sq_le_sq₀ (norm_nonneg _) hC0).2 hCt)
  have hneg : 0 ≤ negWeight i := by
    exact tensorSobolevWeight_nonneg (I := I) (M := M) i _
  have hbase : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    lt_of_lt_of_le one_pos (one_le_one_add_lambda (I := I) (M := M) i)
  have hsplit :
      tensorSobolevWeight (I := I) (M := M) i σ =
        negWeight i * tensorSobolevWeight (I := I) (M := M) i σ' := by
    dsimp only [negWeight]
    unfold tensorSobolevWeight
    rw [← Real.rpow_add hbase,
      show -(σ' - σ) + σ' = σ from by ring]
  rw [← hcoeff t ht i, hsplit]
  calc
    (negWeight i *
          tensorSobolevWeight (I := I) (M := M) i σ') *
          ((W t).coeff i) ^ 2 =
        negWeight i *
          (tensorSobolevWeight (I := I) (M := M) i σ' *
            ((W t).coeff i) ^ 2) := by ring
    _ ≤ negWeight i * C0 ^ 2 :=
      mul_le_mul_of_nonneg_left htermC hneg
    _ = B i := by
      simp only [B]
      ring

end TensorHeatEquation
end Parabolic
end Analysis
end DifferentialGeometry
end

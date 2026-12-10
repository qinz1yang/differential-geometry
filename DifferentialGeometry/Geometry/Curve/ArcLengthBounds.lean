module

public import Mathlib.Data.Nat.Choose.Sum
public import DifferentialGeometry.Geometry.Curve.Curvature
public import DifferentialGeometry.Geometry.Curve.Frenet
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative

namespace DifferentialGeometry.Geometry.Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def iteratedDs (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (m : ℕ)
    (V : (x : ℝ) → TangentSpace I (γ x)) : (x : ℝ) → TangentSpace I (γ x) :=
  (Ds g γ)^[m] V

def normSq (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : (x : ℝ) → TangentSpace I (γ x)) (x : ℝ) : ℝ :=
  g.inner (γ x) (V x) (V x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem inner_contDiff (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : (x : ℝ) → TangentSpace I (γ x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (V x)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (W x))) :
    ContDiff ℝ ∞ (fun x => g.inner (γ x) (V x) (W x)) := by
  have htotal : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (γ x) (g.inner (γ x) (V x) (W x))) := by
    apply ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact g.contMDiff.comp hγ
    · exact hV
    · exact hW
  apply contMDiff_iff_contDiff.mp
  intro x
  have hx := htotal x
  simp only [contMDiffAt_totalSpace_iff] at hx
  exact hx.2

omit [T2Space M] in
private theorem Ds_contMDiff (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : (x : ℝ) → TangentSpace I (γ x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hi : ∀ x, DifferentialGeometry.Geometry.Curve.Curvature.velocity (I := I) γ x ≠ 0)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (V x))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (Ds g γ V x)) := by
  have hspos (x : ℝ) : 0 < speed g γ x :=
    Real.sqrt_pos.mpr (g.pos _ _ (hi x))
  have hs : ContDiff ℝ ∞ (fun x => (speed g γ x)⁻¹) :=
    (contDiff_speed g hγ hi).inv (fun x => (hspos x).ne')
  exact hs.contMDiff.smul_bundle (contMDiff_covDerivAlong g hV)

omit [T2Space M] in
theorem iteratedDs_contMDiff (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : (x : ℝ) → TangentSpace I (γ x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hi : ∀ x, DifferentialGeometry.Geometry.Curve.Curvature.velocity (I := I) γ x ≠ 0)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (V x))) (m : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (iteratedDs g γ m V x)) := by
  induction m with
  | zero => exact hV
  | succ m ih =>
    simpa only [iteratedDs, Function.iterate_succ_apply'] using
      Ds_contMDiff g γ (iteratedDs g γ m V) hγ hi ih

omit [T2Space M] in
private theorem ds_inner (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : (x : ℝ) → TangentSpace I (γ x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (V x)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (W x))) (x : ℝ) :
    ds g γ (fun y => g.inner (γ y) (V y) (W y)) x =
      g.inner (γ x) (Ds g γ V x) (W x) +
        g.inner (γ x) (V x) (Ds g γ W x) := by
  have hd := DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.inner_deriv_at
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) g γ V W x hγ.contMDiffAt
    (chartRep_diff (I := I) γ V hV x) (chartRep_diff (I := I) γ W hW x)
  rw [ds, hd.deriv]
  simp only [Ds, map_smul, smul_apply, smul_eq_mul]
  ring

omit [T2Space M] in
private theorem differentiableAt_inner_slice (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : (x : ℝ) → TangentSpace I (γ x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (V x)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (W x))) (x : ℝ) :
    DifferentiableAt ℝ (fun y => g.inner (γ y) (V y) (W y)) x :=
  (DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.inner_deriv_at
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) g γ V W x hγ.contMDiffAt
    (chartRep_diff (I := I) γ V hV x) (chartRep_diff (I := I) γ W hW x)).differentiableAt

omit [T2Space M] in
private theorem iterated_ds_inner (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : (x : ℝ) → TangentSpace I (γ x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hi : ∀ x, DifferentialGeometry.Geometry.Curve.Curvature.velocity (I := I) γ x ≠ 0)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (V x)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (W x))) (m : ℕ) (x : ℝ) :
    (ds g γ)^[m] (fun y => g.inner (γ y) (V y) (W y)) x =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        g.inner (γ x) (iteratedDs g γ i V x) (iteratedDs g γ (m - i) W x) := by
  let Vj := fun i => iteratedDs g γ i V
  let Wj := fun i => iteratedDs g γ i W
  let f := fun i j y => g.inner (γ y) (Vj i y) (Wj j y)
  have hVs (i : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => TotalSpace.mk' E (γ y) (Vj i y)) :=
    iteratedDs_contMDiff g γ V hγ hi hV i
  have hWs (i : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => TotalSpace.mk' E (γ y) (Wj i y)) :=
    iteratedDs_contMDiff g γ W hγ hi hW i
  have hd (i j : ℕ) (y : ℝ) : DifferentiableAt ℝ (fun z => f i j z) y :=
    differentiableAt_inner_slice g γ (Vj i) (Wj j) hγ (hVs i) (hWs j) y
  have hds (i j : ℕ) (y : ℝ) : ds g γ (f i j) y = f (i + 1) j y + f i (j + 1) y := by
    have hh := ds_inner g γ (Vj i) (Wj j) hγ (hVs i) (hWs j) y
    simpa only [f, Vj, Wj, iteratedDs, Function.iterate_succ_apply'] using hh
  change (ds g γ)^[m] (f 0 0) x =
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * f i (m - i) x
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change (speed g γ x)⁻¹ * deriv (fun y => (ds g γ)^[m] (f 0 0) y) x = _
    rw [funext ih, deriv_fun_sum (fun i _ => (hd i (m - i) x).const_mul (m.choose i : ℝ)),
      Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (ds g γ (f i (m - i)) x) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [deriv_const_mul_field]
        dsimp only [ds]
        ring
      _ = ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (f (i + 1) (m - i) x + f i (m - i + 1) x) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hds]
      _ = _ := by
        rw [Finset.sum_choose_succ_mul (fun i j => f i j x) m, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [show m + 1 - i = m - i + 1 by omega]
        ring

omit [T2Space M] in
theorem exists_iterated_ds_inner_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ℝ → M) {J : Set ℝ}
    (hc : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => γ x t))
    (hi : ∀ t ∈ J, ∀ x,
      DifferentialGeometry.Geometry.Curve.Curvature.velocity (I := I) (fun y => γ y t) x ≠ 0)
    (V W : (x t : ℝ) → TangentSpace I (γ x t))
    (hV : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x t) (V x t)))
    (hW : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x t) (W x t)))
    (hVB : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq (g t) (fun y => γ y t)
        (iteratedDs (g t) (fun y => γ y t) m (fun y => V y t)) x) ≤ C)
    (hWB : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq (g t) (fun y => γ y t)
        (iteratedDs (g t) (fun y => γ y t) m (fun y => W y t)) x) ≤ C) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      |(ds (g t) (fun y => γ y t))^[m]
        (fun y => (g t).inner (γ y t) (V y t) (W y t)) x| ≤ C := by
  classical
  choose A hA using hVB
  choose B hB using hWB
  intro m
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i), ?_⟩
  intro x t ht
  rw [iterated_ds_inner (g t) (fun y => γ y t) (fun y => V y t) (fun y => W y t)
    (hc t ht) (hi t ht) (hV t ht) (hW t ht) m x]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi'
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hinner := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt
    (g t) (γ x t) (iteratedDs (g t) (fun y => γ y t) i (fun y => V y t) x)
    (iteratedDs (g t) (fun y => γ y t) (m - i) (fun y => W y t) x)
  have hprod : Real.sqrt (normSq (g t) (fun y => γ y t)
      (iteratedDs (g t) (fun y => γ y t) i (fun y => V y t)) x) *
      Real.sqrt (normSq (g t) (fun y => γ y t)
        (iteratedDs (g t) (fun y => γ y t) (m - i) (fun y => W y t)) x) ≤
      A i * B (m - i) :=
    mul_le_mul (hA i x t ht) (hB (m - i) x t ht) (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans (hA i x t ht))
  exact (mul_le_mul_of_nonneg_left (hinner.trans hprod) (Nat.cast_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm

end DifferentialGeometry.Geometry.Curve

end

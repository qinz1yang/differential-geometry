module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RefJetScale
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Tail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DuhamelWindow
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Nat.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section
section RefJetWindow
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
theorem qSeq_equiv (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (h : SmoothRiemannianMetric I M) {t u Λ : ℝ} (ht : 0 < t) (hΛ : 1 ≤ Λ) {V : Set M}
    (hequiv : ∀ r ∈ Icc t u, ∀ x ∈ V, ∀ v : TangentSpace I x,
      Λ⁻¹ * (r * h.inner x v v) ≤ (S.metric r).inner x v v ∧
        (S.metric r).inner x v v ≤ Λ * (r * h.inner x v v))
    {τ : ℝ} (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 2) (htτ : t * τ ∈ Icc t u) :
    Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) V h (qSeq S t ht 0 τ) (2 * Λ) := by
  refine ⟨by linarith, fun x hx v => ?_⟩
  have hh : 0 ≤ h.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (h.pos x v hv).le
  obtain ⟨h1, h2⟩ := hequiv (t * τ) htτ x hx v
  have hΛ0 : 0 < Λ := by linarith
  have hΛi : 0 ≤ Λ⁻¹ := inv_nonneg.2 hΛ0.le
  simp only [qSeq, scaleMetric_inner]
  constructor
  · calc (2 * Λ)⁻¹ * h.inner x v v = Λ⁻¹ * (1 / 2) * h.inner x v v := by field_simp
      _ ≤ Λ⁻¹ * τ * h.inner x v v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΛi) hh
      _ = t⁻¹ * (Λ⁻¹ * (t * τ * h.inner x v v)) := by field_simp
      _ ≤ t⁻¹ * (S.metric (t * τ)).inner x v v :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
  · calc t⁻¹ * (S.metric (t * τ)).inner x v v ≤ t⁻¹ * (Λ * (t * τ * h.inner x v v)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht.le)
      _ = Λ * τ * h.inner x v v := by field_simp
      _ ≤ 2 * Λ * h.inner x v v :=
          mul_le_mul_of_nonneg_right (by nlinarith) hh

omit [CompleteSpace E] [I.Boundaryless] in
theorem qSeq_shi (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    {t u KShi : ℝ} (ht : 0 < t) (hKShi : 0 ≤ KShi) {V : Set M} (N : ℕ)
    (hShi : ∀ s ≤ N, ∀ r ∈ Icc t u, ∀ x ∈ V,
      normSq0S (S.metric r) x (2 + s)
        (Bounds.ricCovTower (I := I) (S.metric r) (S.metric r) s x) * r ^ (2 + s) ≤ KShi ^ 2)
    {τ : ℝ} (hτ1 : 1 ≤ τ) (htτ : t * τ ∈ Icc t u) {s : ℕ} (hs : s ≤ N) {x : M} (hx : x ∈ V) :
    Real.sqrt (normSq0S (qSeq S t ht 0 τ) x (2 + s)
      (Bounds.ricCovTower (I := I) (qSeq S t ht 0 τ) (qSeq S t ht 0 τ) s x)) ≤ KShi := by
  have hshi := hShi s hs (t * τ) htτ x hx
  simp only [qSeq]
  rw [Bounds.ricCovTower_scaleMetric_left, Bounds.ricCovTower_scaleMetric_right, TensorInner.Tensor0S.normSq0S_scale]
  rw [Real.sqrt_le_iff]
  refine ⟨hKShi, ?_⟩
  have h0 : 0 ≤ normSq0S (S.metric (t * τ)) x (2 + s)
      (Bounds.ricCovTower (I := I) (S.metric (t * τ)) (S.metric (t * τ)) s x) :=
    normSq0S_nonneg _ _ _ _
  have hpow : (t⁻¹)⁻¹ ^ (2 + s) ≤ (t * τ) ^ (2 + s) := by
    rw [inv_inv]
    exact pow_le_pow_left₀ ht.le (by nlinarith) _
  calc (t⁻¹)⁻¹ ^ (2 + s) * normSq0S (S.metric (t * τ)) x (2 + s)
        (Bounds.ricCovTower (I := I) (S.metric (t * τ)) (S.metric (t * τ)) s x)
      ≤ (t * τ) ^ (2 + s) * normSq0S (S.metric (t * τ)) x (2 + s)
        (Bounds.ricCovTower (I := I) (S.metric (t * τ)) (S.metric (t * τ)) s x) :=
        mul_le_mul_of_nonneg_right hpow h0
    _ ≤ KShi ^ 2 := by rw [mul_comm]; exact hshi

end DifferentialGeometry.RicciFlow.LongTime
end RefJetWindow

section RefJetMain
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem refJets_window (h : SmoothRiemannianMetric I M) {K V : Set M} (hKc : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) (N : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) {KShi : ℝ} (hKShi : 0 ≤ KShi)
    (Cinit : ℕ → ℝ) (hC : ∀ q, 0 ≤ Cinit q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I) (M := M)), IsSolutionOn S D →
      ∀ {t u : ℝ}, 0 < t → u ≤ 2 * t → Icc t u ⊆ D.regular →
      (∀ r ∈ Icc t u, ∀ x ∈ V, ∀ v : TangentSpace I x,
        Λ⁻¹ * (r * h.inner x v v) ≤ (S.metric r).inner x v v ∧
          (S.metric r).inner x v v ≤ Λ * (r * h.inner x v v)) →
      (∀ s ≤ N, ∀ r ∈ Icc t u, ∀ x ∈ V,
        normSq0S (S.metric r) x (2 + s)
          (Bounds.ricCovTower (I := I) (S.metric r) (S.metric r) s x) * r ^ (2 + s) ≤ KShi ^ 2) →
      (∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ V,
        Real.sqrt (normSq0S h x (q + 2) (Convergence.CovariantDerivative.metricCovDeriv (I := I) (S.metric t) h q x)) ≤
          Cinit q * t) →
      ∀ j ≤ N, ∀ r ∈ Icc t u, ∀ x ∈ K,
        Real.sqrt (normSq0S h x (j + 2) (defectJet S h j r x)) ≤ B * r := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨L, hLc, hKL, hLV⟩ := exists_compact_between hKc hV hKV
  have hBm : 1 ≤ 2 * Λ := by linarith
  have key := fun (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ N) =>
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.covOrder_tower_const (gRef := h) hLc hV hLV N (2 * Λ) hBm KShi hKShi Cinit hC 1 r h1 h2
  choose! Cw hCw using key
  let d := Module.finrank ℝ E
  let cj : ℕ → ℝ := fun j => if j = 0 then 2 * Λ * Real.sqrt (d : ℝ) else Cw j
  let rj : ℕ → ℝ := fun j => if j = 0 then 2 * Λ * KShi else
    (ricTowerCoeffs d j (2 * Λ) Cw KShi).slope * Cw j + (ricTowerCoeffs d j (2 * Λ) Cw KShi).offset
  refine ⟨∑ j ∈ Finset.range (N + 1), (|cj j| + 2 * |rj j|), ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ => by positivity
  intro D S hS t u ht hu hreg hequiv hShi hinit j hj r hr x hx
  have htu : t ≤ u := hr.1.trans hr.2
  set ψ : ℝ := u / t with hψ
  have hψ1 : 1 ≤ ψ := by rw [hψ, le_div_iff₀ ht]; linarith
  have hψ2 : ψ ≤ 2 := by rw [hψ, div_le_iff₀ ht]; linarith
  have hmem : ∀ τ ∈ Icc (1 : ℝ) ψ, t * τ ∈ Icc t u := by
    intro τ hτ
    refine ⟨by nlinarith [hτ.1], ?_⟩
    have := mul_le_mul_of_nonneg_left hτ.2 ht.le
    rwa [hψ, mul_div_cancel₀ _ ht.ne'] at this
  have hτr : r / t ∈ Icc (1 : ℝ) ψ :=
    ⟨by rw [le_div_iff₀ ht]; linarith [hr.1], div_le_div_of_nonneg_right hr.2 ht.le⟩
  have htτ : t * (r / t) = r := by field_simp
  have hequivW : Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) V 1 ψ h (qSeq S t ht)
      (fun _ => 2 * Λ) :=
    fun i τ hτ => qSeq_equiv S h ht hΛ hequiv hτ.1 (hτ.2.trans hψ2) (hmem τ hτ)
  have hShiW : ∀ N' ≤ N, MovingShiBoundOn (I := I) V 1 ψ (qSeq S t ht) N' KShi :=
    fun N' hN' s hs i τ hτ x hx =>
      qSeq_shi S ht hKShi N hShi hτ.1 (hmem τ hτ) (hs.trans hN') hx
  have hW : ∀ r', 1 ≤ r' → r' ≤ N →
      Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) L 1 ψ (qSeq S t ht) h r' (Cw r') := by
    intro r' h1 h2
    refine hCw r' h1 h2 (fun _ => 2 * Λ) hequivW (fun _ _ => le_rfl) (hShiW N le_rfl)
      ⟨le_rfl, hψ1⟩ ?_ ?_ ?_
    · intro q hq1 hqN i x _ s hs v
      exact qSeq_hasDerivAt S hS h ht q i (hreg (hmem s hs)) x v
    · intro q hq1 hqN i x hx
      have := hinit q hq1 hqN x hx
      simp only [qSeq, mul_one, metricCovDerivNorm_scaleMetric_left]
      change t⁻¹ * Real.sqrt (normSq0S h x (q + 2)
        (Convergence.CovariantDerivative.metricCovDeriv (I := I) (S.metric t) h q x)) ≤ _
      calc _ ≤ t⁻¹ * (Cinit q * t) := mul_le_mul_of_nonneg_left this (inv_nonneg.2 ht.le)
        _ = Cinit q := by field_simp
    · intro τ hτ
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2]
  have hxI : x ∈ interior L := hKL hx
  have hxL : x ∈ L := interior_subset hxI
  have hxV : x ∈ V := hLV hxL
  have hterm : |cj j| + 2 * |rj j| ≤ ∑ j ∈ Finset.range (N + 1), (|cj j| + 2 * |rj j|) :=
    Finset.single_le_sum (f := fun j => |cj j| + 2 * |rj j|) (fun j _ => by positivity)
      (Finset.mem_range.2 (by omega))
  have hr0 : 0 < r := lt_of_lt_of_le ht hr.1
  have hQeq := qSeq_equiv S h ht hΛ hequiv hτr.1 (hτr.2.trans hψ2) (hmem _ hτr)
  have hnormQ : Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (qSeq S t ht 0 (r / t)) h x =
      t⁻¹ * Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (S.metric r) h x := by
    simp only [qSeq, metricCovDerivNorm_scaleMetric_left, htτ]
  have hQnorm : Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (qSeq S t ht 0 (r / t)) h x ≤ cj j := by
    by_cases hj0 : j = 0
    · subst hj0
      simp only [cj, ite_true]
      exact Convergence.CovariantDerivative.covOrder_zero_le (I := I) (qSeq S t ht 0 (r / t)) h hQeq x hxV
    · simp only [cj, hj0, ite_false]
      exact hW j (by omega) hj 0 (r / t) hτr x hxL
  have hA : Real.sqrt (normSq0S h x (j + 2) (Convergence.CovariantDerivative.metricCovDeriv (I := I) (S.metric r) h j x)) ≤
      r * |cj j| := by
    have e : Real.sqrt (normSq0S h x (j + 2) (Convergence.CovariantDerivative.metricCovDeriv (I := I) (S.metric r) h j x)) =
        Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (S.metric r) h x := rfl
    rw [e]
    have e2 : Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (S.metric r) h x =
        t * Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (qSeq S t ht 0 (r / t)) h x := by
      rw [hnormQ]; field_simp
    rw [e2]
    calc t * Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (qSeq S t ht 0 (r / t)) h x ≤ t * |cj j| :=
          mul_le_mul_of_nonneg_left (hQnorm.trans (le_abs_self _)) ht.le
      _ ≤ r * |cj j| := mul_le_mul_of_nonneg_right hr.1 (abs_nonneg _)
  have hric : nablaRicReal (I := I) (fun _ s => S.metric s) h j 0 r x =
      nablaRicReal (I := I) (qSeq S t ht) h j 0 (r / t) x := by
    have e := nablaRicReal_qSeq S h ht j 0 (r / t) x
    rw [htτ] at e
    exact e.symm
  have hB : Real.sqrt (normSq0S h x (j + 2)
      (nablaRicReal (I := I) (fun _ s => S.metric s) h j 0 r x)) ≤ |rj j| := by
    rw [hric]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [rj, ite_true]
      rw [nablaRicReal_normSq]
      have hshi := qSeq_shi S ht hKShi N hShi hτr.1 (hmem _ hτr) (s := 0) (Nat.zero_le _) hxV
      have hsym := (Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (I := I) hQeq).2 x hxV
      have := TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv (I := I) (qSeq S t ht 0 (r / t)) h x 2
        (C := 2 * Λ) hBm hsym
        (Bounds.ricCovTower (I := I) (qSeq S t ht 0 (r / t)) h 0 x)
      have e3 : Real.sqrt ((2 * Λ) ^ 2) = 2 * Λ := Real.sqrt_sq (by linarith)
      rw [e3] at this
      refine (le_trans this ?_).trans (le_abs_self _)
      exact mul_le_mul_of_nonneg_left hshi (by linarith)
    · simp only [rj, hj0, ite_false]
      have hbd := ric_bound_field_on (I := I) (U := interior L) (β := 1) (ψ := ψ)
        (gSeq := qSeq S t ht) (gRef := h) isOpen_interior j (by omega) (2 * Λ) hBm
        (fun i τ hτ => ⟨hBm, fun y hy => (hequivW i τ hτ).2 y (hLV (interior_subset hy))⟩)
        Cw (fun r' h1 h2 => Convergence.CovariantDerivative.metricCovOrderWindow_mono (interior_subset)
          (hW r' h1 (by omega))) KShi hKShi
        (fun s hs i τ hτ y hy => hShiW j hj s hs i τ hτ y (hLV (interior_subset hy)))
        0 (r / t) hτr x hxI
      have hco := ricCoeffs_nonneg d j (2 * Λ) Cw KShi hBm hKShi
      have hc2 := hW j (by omega) hj 0 (r / t) hτr x hxL
      refine (le_trans hbd ?_).trans (le_abs_self _)
      have := mul_le_mul_of_nonneg_left hc2 hco.1
      linarith
  have hdef : defectJet S h j r x =
      Convergence.CovariantDerivative.metricCovDeriv (I := I) (S.metric r) h j x +
        (2 * r) • nablaRicReal (I := I) (fun _ s => S.metric s) h j 0 r x := rfl
  rw [hdef]
  refine (sqrt_normSq0S_add_le h x (j + 2) _ _).trans ?_
  rw [TensorInner.Tensor0S.sqrt_normSq0S_smul, abs_of_nonneg (by positivity)]
  have h2 : 2 * r * Real.sqrt (normSq0S h x (j + 2)
      (nablaRicReal (I := I) (fun _ s => S.metric s) h j 0 r x)) ≤ 2 * r * |rj j| :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  calc _ ≤ r * |cj j| + 2 * r * |rj j| := add_le_add hA h2
    _ = r * (|cj j| + 2 * |rj j|) := by ring
    _ ≤ r * ∑ j ∈ Finset.range (N + 1), (|cj j| + 2 * |rj j|) :=
        mul_le_mul_of_nonneg_left hterm hr0.le
    _ = _ := by ring

end DifferentialGeometry.RicciFlow.LongTime
end RefJetMain

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem hReferenceJets (H : FiniteVolumeHyperbolicModel.{u}) (U : Opens H.Carrier) (Nord : ℕ)
    (K : ℕ → Set U) (hKc : IsCompact (K 0)) (V : Set U) (hV : IsOpen V) (hKV : K 0 ⊆ V)
    {Λ KShi : ℝ} (hΛ : 1 ≤ Λ) (hKShi : 0 ≤ KShi) (Cinit : ℕ → ℝ) (hC : ∀ q, 0 ≤ Cinit q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : Type u} [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (g : ℝ → SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N)
      (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
      (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) (t u : ℝ), 0 < t → u ≤ 2 * t →
      (∀ r ∈ Icc t u, ∀ x ∈ V, ∀ v : TangentSpace (𝓡 3) x,
        Λ⁻¹ * (r * (H.metric.restrictOpen U).inner x v v) ≤
            (pullbackRestrict H (g r) f U hF hinj).inner x v v ∧
          (pullbackRestrict H (g r) f U hF hinj).inner x v v ≤
            Λ * (r * (H.metric.restrictOpen U).inner x v v)) →
      (∀ s ≤ Nord + 1, ∀ r ∈ Icc t u, ∀ x ∈ V,
        normSq0S (pullbackRestrict H (g r) f U hF hinj) x (2 + s)
          (Bounds.ricCovTower (pullbackRestrict H (g r) f U hF hinj)
            (pullbackRestrict H (g r) f U hF hinj) s x) * r ^ (2 + s) ≤ KShi ^ 2) →
      (∀ q, 1 ≤ q → q ≤ Nord + 1 → ∀ x ∈ V,
        Real.sqrt (normSq0S (H.metric.restrictOpen U) x (q + 2)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (pullbackRestrict H (g t) f U hF hinj) (H.metric.restrictOpen U) q x)) ≤
          Cinit q * t) →
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := U)),
      IsSolutionOn S' D → Icc t u ⊆ D.regular →
      (∀ r ∈ Icc t u, S'.metric r = pullbackRestrict H (g r) f U hF hinj) →
      ∀ j ≤ Nord + 1, ∀ r ∈ Ioo t u, ∀ x ∈ K 0,
        Real.sqrt (normSq0S (H.metric.restrictOpen U) x (j + 2)
          (defectJet S' (H.metric.restrictOpen U) j r x)) ≤ B * r := by
  obtain ⟨B, hB0, hB⟩ := refJets_window (I := 𝓡 3) (H.metric.restrictOpen U) hKc hV hKV
    (Nord + 1) hΛ hKShi Cinit hC
  refine ⟨B, hB0, ?_⟩
  intro N _ _ _ g f hF hinj t u ht hu hequiv hShi hinit D S' hS' hreg hmet j hj r hr x hx
  have htu : t ≤ u := hr.1.le.trans hr.2.le
  have htmem : t ∈ Icc t u := ⟨le_rfl, htu⟩
  refine hB S' hS' ht hu hreg ?_ ?_ ?_ j hj r (Ioo_subset_Icc_self hr) x hx
  · intro r' hr' x' hx' v
    rw [hmet r' hr']
    exact hequiv r' hr' x' hx' v
  · intro s hs r' hr' x' hx'
    rw [hmet r' hr']
    exact hShi s hs r' hr' x' hx'
  · intro q hq1 hqN x' hx'
    rw [hmet t htmem]
    exact hinit q hq1 hqN x' hx'

end DifferentialGeometry.RicciFlow.LongTime

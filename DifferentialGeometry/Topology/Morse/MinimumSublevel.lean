module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Topology.Morse.NormalForm.Manifold
public import DifferentialGeometry.Topology.Morse.QuadraticSublevel
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Finset.BooleanAlgebra
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.QuadraticForm.Signature
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Pseudo.Pi

public section

open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Morse

open Set DifferentialGeometry.Topology.Morse.Attachment.ModelCell

variable {n : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
  [IsManifold I ∞ M] {f : M → ℝ} {p : M}

private theorem minimum_morse_index_eq_zero (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmin : ∀ x, f p ≤ f x) :
    sigNeg (chartHessianAt
      (g := fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0 := by
  classical
  let Q := chartHessianAt (g := fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)
  let k := sigNeg Q
  have hk : k ≤ n := by
    have hdim : Module.finrank ℝ (MorseModel n) = n := by simp [MorseModel]
    exact hdim ▸ sigPos_le_finrank (-Q)
  obtain ⟨R, hR, Φ, _, _, _, _, hnormal, _⟩ := morse_lemma I f hf p k hk hnd rfl
  by_contra hzero
  have hkpos : 0 < k := Nat.pos_of_ne_zero hzero
  let u : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hkpos⟩ 1
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.single, PiLp.norm_single]
  have hsqrt : Real.sqrt (2 * (R ^ 2 / 2)) = R := by
    rw [show 2 * (R ^ 2 / 2) = R ^ 2 by ring, Real.sqrt_sq hR.le]
  have hbound : morseNorm n (cellMap R u) ≤ R := by
    have h := Attachment.norm_cellMap_le hk (R ^ 2 / 2) R (hsqrt.le) u hu.le
    rw [hsqrt] at h
    exact h
  have heq := hnormal (cellMap R u) hbound
  rw [Attachment.morseNormalForm_cellMap, hu] at heq
  have hle := hmin (Φ (cellMap R u))
  linarith only [hle, heq, sq_pos_of_pos hR]

private theorem exists_minimum_morse_chart (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmin : ∀ x, f p ≤ f x) :
    ∃ R : ℝ, 0 < R ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 R ∧ Φ 0 = p ∧
          ∀ y ∈ Φ.source, f (Φ y) = f p + ‖y‖ ^ 2 / 2 := by
  obtain ⟨R, hR, Φ, _, _, hΦ0, hsource, hnormal, _, _, R', hR', hΦ, hΦinv⟩ :=
    morse_lemma I f hf p 0 (Nat.zero_le n) hnd (minimum_morse_index_eq_zero hf hnd hmin)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let e := L.toHomeomorph.toOpenPartialHomeomorph.trans Φ
  let r := min R R'
  have hr : 0 < r := lt_min hR hR'
  have hLnorm (y : EuclideanSpace ℝ (Fin n)) : morseNorm n (L y) = ‖y‖ := rfl
  have hball (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.ball 0 r) :
      morseNorm n (L y) < r := by simpa only [hLnorm, Metric.mem_ball, dist_zero_right] using hy
  have hsub : Metric.ball 0 r ⊆ e.source := by
    intro y hy
    exact ⟨mem_univ _, hsource (L y) ((hball y hy).le.trans (min_le_left _ _))⟩
  let e' := e.restrOpen (Metric.ball 0 r) Metric.isOpen_ball
  have he'S : e'.source = Metric.ball 0 r := inter_eq_right.mpr hsub
  have hLball : MapsTo L (Metric.ball 0 r) (Metric.ball 0 R') := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    exact (morseNorm_piNorm_le (L y)).trans_lt ((hball y hy).trans_le (min_le_right _ _))
  have hforward : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ e' e'.source := by
    rw [he'S]
    exact hΦ.comp L.contDiff.contMDiff.contMDiffOn hLball
  have hinvsub : e'.target ⊆ Φ '' Metric.ball 0 R' := by
    intro x hx
    have hy : e'.symm x ∈ Metric.ball 0 r := he'S ▸ e'.map_target hx
    exact ⟨L (e'.symm x), hLball hy, e'.right_inv hx⟩
  have hinverse : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e'.symm e'.target := by
    exact L.symm.contDiff.contMDiff.comp_contMDiffOn (hΦinv.mono hinvsub)
  refine ⟨r, hr, ⟨e'.toPartialEquiv, e'.open_source, e'.open_target, hforward, hinverse⟩,
    he'S, ?_, ?_⟩
  · change Φ (L 0) = p
    simpa only [map_zero] using hΦ0
  · intro y hy
    change f (Φ (L y)) = f p + ‖y‖ ^ 2 / 2
    have heq := hnormal (L y) ((hball y (he'S ▸ hy)).le.trans (min_le_left _ _))
    rw [morseNormalForm] at heq
    have hsum : (∑ j : Fin (n - 0), (L y (posIdx (Nat.zero_le n) j)) ^ 2) = ‖y‖ ^ 2 := by
      simpa [posIdx, L] using (EuclideanSpace.real_norm_sq_eq y).symm
    rw [hsum] at heq
    simpa [div_eq_mul_inv, mul_comm] using heq

theorem exists_sublevel_closedBall_chart_of_unique_minimum [CompactSpace M]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hnd : IsNondegenerateCriticalPointAt I f p)
    (hmin : ∀ x, x ≠ p → f p < f x) :
    ∃ R : ℝ, 0 < R ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (EuclideanSpace ℝ (Fin n)) M ∞,
        Metric.ball 0 R ⊆ Φ.source ∧ Φ 0 = p ∧
          (∀ y ∈ Φ.source, f (Φ y) = f p + ‖y‖ ^ 2 / 2) ∧
          ∀ r : ℝ, 0 ≤ r → r < R →
            Φ '' Metric.closedBall 0 r = sublevel f (f p + r ^ 2 / 2) := by
  classical
  have hle (x : M) : f p ≤ f x := by
    by_cases hx : x = p
    · exact hx ▸ le_rfl
    · exact (hmin x hx).le
  obtain ⟨R, hR, Φ, hsource, hΦ0, hnormal⟩ := exists_minimum_morse_chart hf hnd hle
  let χ := Φ.toOpenPartialHomeomorph
  have hχ0 : χ 0 = p := by
    simpa only [χ, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using hΦ0
  have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ χ.source := by
    change (0 : EuclideanSpace ℝ (Fin n)) ∈ Φ.source
    rw [hsource]
    exact Metric.mem_ball_self hR
  have hnormal' : ∀ y ∈ χ.source, f (χ y) = f (χ 0) + (1 : ℝ) / 2 * ‖y‖ ^ 2 := by
    intro y hy
    have h := hnormal y hy
    rw [hχ0]
    calc
      f (χ y) = f p + ‖y‖ ^ 2 / 2 := by
        simpa only [χ, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using h
      _ = f p + (1 : ℝ) / 2 * ‖y‖ ^ 2 := by ring
  have hmin' : ∀ x, x ≠ χ 0 → f (χ 0) < f x := by
    intro x hx
    rw [hχ0] at hx ⊢
    exact hmin x hx
  obtain ⟨R', hR', hsource', hlevels⟩ :=
    χ.exists_closedBall_image_sublevel_of_unique_minimum hzero hf.continuous
      (by norm_num : (0 : ℝ) < 1) hnormal' hmin'
  refine ⟨R', hR', Φ, ?_, hΦ0, hnormal, ?_⟩
  · exact (Metric.ball_subset_closedBall).trans hsource'
  · intro r hr hrR
    have hlevel : f (χ 0) + (1 : ℝ) / 2 * r ^ 2 = f p + r ^ 2 / 2 := by
      rw [hχ0]
      ring
    have h := (hlevels r hr hrR.le).1
    rw [hlevel] at h
    simpa only [χ, sublevel, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using h

end DifferentialGeometry.Topology.Morse

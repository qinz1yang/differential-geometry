import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA2
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA4
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5EvolutionDecay
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5EvolutionRate
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Tower

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.Integral.Measure
open Bundle Filter Topology Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance a5EvolutionMeasurable : MeasurableSpace M := borel M
private local instance a5EvolutionBorel : BorelSpace M := ⟨rfl⟩

def tracelessHessField [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  covStep g 1 (duSec f f.contMDiff) -
    tensor0SFieldSmulByFun ∞ (fun y => ΔG g f y / 2) ((Δ_g_contMDiff g f).div_const 2)
      (metricTensorField g)

theorem tracelessHessField_apply [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) : tracelessHessField g f x = tracelessHessAt g f x := by
  refine tensor0SSpace_ext 2 x fun v => ?_
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have hv2 : v = vec2 (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  rw [tracelessHessField, ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, metricTensorField_apply, hv,
    covStep_duSec_apply_vec, ← hv, hv2, tracelessHessAt_vec2, smul_eq_mul]
  rfl

omit [I.Boundaryless] in
theorem kInf_bounds_of_rate [CompactSpace M] (g0 kInf : SmoothRiemannianMetric I M)
    (k : ℝ → SmoothRiemannianMetric I M) {t₀ Tst lam B β : ℝ} (ht₀ : t₀ < Tst) (hlam : 0 < lam)
    (hβ : 0 < β)
    (hlow : ∀ t ∈ Ico t₀ Tst, ∀ x (v : TangentSpace I x), lam * g0.inner x v v ≤ (k t).inner x v v)
    (hbdd : ∀ t ∈ Ico t₀ Tst, ∀ x, ∀ q ≤ 2, metricCovDerivNorm q (k t) g0 x ≤ B)
    (hrate : ∀ t ∈ Ico t₀ Tst, ∀ q ≤ 2, ∀ x,
      metricDerivNorm q (k t) kInf g0 x ≤ B * (Tst - t) ^ β) :
    (∀ x (v : TangentSpace I x), lam / 2 * g0.inner x v v ≤ kInf.inner x v v) ∧
      ∀ x, ∀ q ≤ 2, metricCovDerivNorm q kInf g0 x ≤ B + B * (Tst - t₀) ^ β := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · intro x v
    set B' := max B 1 with hB'
    have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set ε := min ((Tst - t₀) / 2) ((lam / (2 * B')) ^ (1 / β)) with hε
    have hεpos : 0 < ε := lt_min (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
    have hεle : ε ≤ (Tst - t₀) / 2 := min_le_left _ _
    have ht : Tst - ε ∈ Ico t₀ Tst := ⟨by linarith, by linarith⟩
    have hpow : ε ^ β ≤ lam / (2 * B') := by
      calc ε ^ β ≤ ((lam / (2 * B')) ^ (1 / β)) ^ β :=
            Real.rpow_le_rpow hεpos.le (min_le_right _ _) hβ.le
        _ = lam / (2 * B') := by
            rw [one_div, Real.rpow_inv_rpow (by positivity) hβ.ne']
    have hd : metricDerivNorm 0 (k (Tst - ε)) kInf g0 x ≤ lam / 2 := by
      have h := hrate _ ht 0 (by norm_num) x
      rw [show Tst - (Tst - ε) = ε by ring] at h
      calc metricDerivNorm 0 (k (Tst - ε)) kInf g0 x ≤ B * ε ^ β := h
        _ ≤ B' * ε ^ β := mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hεpos.le _)
        _ ≤ B' * (lam / (2 * B')) := mul_le_mul_of_nonneg_left hpow hB'pos.le
        _ = lam / 2 := by field_simp
    have habs := metricDifference_abs_le (k (Tst - ε)) kInf g0 x v v
    have hg0 : 0 ≤ g0.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g0.pos x v hv).le
    rw [mul_assoc, Real.mul_self_sqrt hg0] at habs
    have hk := hlow _ ht x v
    have h2 : metricDerivNorm 0 (k (Tst - ε)) kInf g0 x * g0.inner x v v ≤
        lam / 2 * g0.inner x v v := mul_le_mul_of_nonneg_right hd hg0
    have := (abs_le.mp habs).2
    nlinarith
  · intro x q hq
    have ht : t₀ ∈ Ico t₀ Tst := ⟨le_rfl, ht₀⟩
    have hsplit : metricCovDeriv kInf g0 q x =
        metricCovDeriv (k t₀) g0 q x - metricDiffCovDerivAt q (k t₀) kInf g0 x := by
      rw [metricDiffCovDerivAt, sub_sub_cancel]
    have h := sqrt_normSq0S_sub_le g0 x (q + 2) (metricCovDeriv (k t₀) g0 q x)
      (metricDiffCovDerivAt q (k t₀) kInf g0 x)
    rw [← hsplit] at h
    have h1 := hbdd t₀ ht x q hq
    have h2 := hrate t₀ ht q hq x
    unfold metricCovDerivNorm
    unfold metricCovDerivNorm at h1
    unfold metricDerivNorm at h2
    linarith

end DifferentialGeometry.Geometry

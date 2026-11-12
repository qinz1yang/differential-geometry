module

public import DifferentialGeometry.Topology.Sequences.RatioRegime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBadSequence

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_prepared_scalar_bad_regimes
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters) {delta : ℝ → ℝ} {alpha : ℝ → ℝ → ℝ}
    {A : ℝ} (hA : 0 < A) (hnot : ¬ LargerBallScalarAt F delta alpha A) :
    ∃ (idx : ℕ → ℕ)
      (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).horizon)
      (p x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
      (r : ℕ → ℝ),
      let R := fun i => metricScalarAt
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
      (∀ i, 0 < r i) ∧ (∀ i, 0 < (t i : ℝ)) ∧
      (∀ i, 2 * r i ^ 2 < (t i : ℝ)) ∧
      (∀ i, ∀ s ∈ Icc ((t i : ℝ) / 2) (t i), delta s < alpha A s) ∧
      (∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory
        (t i) (p i) (r i)) ∧
      (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤ ballVolume
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (r i)) ∧
      (∀ i, r i ≤ Real.sqrt (t i : ℝ) / ((i : ℝ) + 1)) ∧
      (∀ i, x i ∈ riemannianBallOf
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (A * r i)) ∧
      (∀ i : ℕ, (i : ℝ) + 1 < R i * r i ^ 2) ∧
      Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun i => R i * r i ^ 2) atTop atTop ∧
      Tendsto (fun i => (t i : ℝ)) atTop atTop ∧
      ((∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ i, r i ≤ Λ * q.neckRadius (t i)) ∨
        ((∀ i, q.neckRadius (t i) ≤ r i) ∧
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop atTop)) := by
  obtain ⟨idx, t, p, x, r, hr, ht, htime, hacc, hsmall, hvol, hscale,
    hx, hbad, hratio, hescape, hlate⟩ :=
    exists_prepared_scalar_bad_sequence S F hTower hA hnot
  obtain ⟨φ, hφ, hregime⟩ := DifferentialGeometry.Topology.Sequences.exists_ratio_bdd_or_reverse
    (r := r) (nr := fun i => q.neckRadius (t i))
    (fun i => q.neckRadius_pos _ (t i).2.1)
  refine ⟨idx ∘ φ, (fun i => t (φ i)), (fun i => p (φ i)),
    (fun i => x (φ i)), r ∘ φ, (fun i => hr (φ i)), (fun i => ht (φ i)),
    (fun i => htime (φ i)), (fun i => hacc (φ i)), (fun i => hsmall (φ i)),
    (fun i => hvol (φ i)), ?_, (fun i => hx (φ i)), ?_,
    hratio.comp hφ.tendsto_atTop, hescape.comp hφ.tendsto_atTop,
    hlate.comp hφ.tendsto_atTop, hregime⟩
  · intro i
    exact (hscale (φ i)).trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ.id_le i) 1))
  · intro i
    have hle : (i : ℝ) + 1 ≤ (φ i : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ.id_le i) 1
    exact hle.trans_lt (hbad (φ i))

end DifferentialGeometry.RicciFlow.LongTime

end

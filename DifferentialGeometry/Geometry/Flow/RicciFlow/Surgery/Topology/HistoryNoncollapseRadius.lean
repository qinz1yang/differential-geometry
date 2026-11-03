module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Metric.Noncollapsing

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_noncollapsedBefore_radius_enlargement
    {κ ρ σ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ (H : RetainedCoreHistory.{u}) (t₀ : ℝ),
      H.NoncollapsedBefore κ ρ t₀ → H.NoncollapsedBefore κ' σ t₀ := by
  let a : ℝ := min 1 (ρ / σ)
  have ha : 0 < a := lt_min one_pos (div_pos hρ hσ)
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  refine ⟨κ * a ^ 3, mul_pos hκ ha3, ?_⟩
  intro H t₀ hnc t p r ht hr hball
  let : MeasurableSpace (H.toHistory.stageAt t).Carrier :=
    borel (H.toHistory.stageAt t).Carrier
  let : BorelSpace (H.toHistory.stageAt t).Carrier := ⟨rfl⟩
  let g := H.toHistory.stageMetric (H.toHistory.activeStage t) t
  let μ : MeasureTheory.Measure (H.toHistory.stageAt t).Carrier :=
    riemannianVolumeMeasure ThreeModel (H.toHistory.stageAt t).Carrier g
  obtain ⟨κ', hκ', hκ'eq, hbound⟩ :=
    exists_noncollapsed_radius_enlargement_of_monotone_balls
      (μ := μ) 3 (fun q s => riemannianBallOf g q s)
      (fun q s => H.toHistory.isParabolicallyRmControlledBall t q s)
      (fun q r s hrs => riemannianBallOf_mono g q hrs)
      (fun q r s hs hrs hP => hP.mono_radius H.toHistory hs hrs)
      hκ hρ hσ
  have hsmall : ∀ q s, 0 < s → s ≤ ρ →
      H.toHistory.isParabolicallyRmControlledBall t q s →
      ENNReal.ofReal (κ * s ^ 3) ≤ μ (riemannianBallOf g q s) := by
    intro q s hs hsρ hcontrolled
    rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hs.le]
    exact hnc t q s ht hsρ hcontrolled
  have hlarge := hbound hsmall p r hball.1 hr hball
  have hκ'a : κ' = κ * a ^ 3 := by simpa only [a] using hκ'eq
  rw [hκ'a, ENNReal.ofReal_mul (mul_pos hκ ha3).le, ENNReal.ofReal_pow hball.1.le]
    at hlarge
  simpa only [μ, g] using hlarge

end DifferentialGeometry.RicciFlow.Surgery.Topology

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNbhdLarge
public import DifferentialGeometry.Geometry.Comparison.NoncollapsedAlmostEuclideanSubball
public import DifferentialGeometry.Geometry.Comparison.Volume.LargeTriggerSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AlmostEuclideanScalarBound

@[expose] public section

open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Riemannian.VolumeComparison

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem mem_riemannianBallOf_self {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {r : ℝ} (hr : 0 < r) :
    p ∈ riemannianBallOf g p r := by
  have hT_keep : T2Space M := ‹T2Space M›
  have hSigma_keep : SigmaCompactSpace M := ‹SigmaCompactSpace M›
  change riemannianEDistOf g p p < ENNReal.ofReal r
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hr

theorem micro_low_scalar_point (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (w : ℝ) (hw : 0 < w) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ s : RegularSlice F.observation, ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        ρ ≤ Hp.parameters.neckRadius s.time →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ Geometry.Collapse.ballVolume s.metric p ρ →
        ∃ y ∈ riemannianBallOf s.metric p (ρ / 8), metricScalarAt s.metric y ≤ D / ρ ^ 2 := by
  obtain ⟨c, hc, hBG⟩ := seed_scale_down.{u}
  obtain ⟨θ, hθ, hAE⟩ := almost_euclidean_subball.{u} (c * w) (by positivity) (1 / 4)
    (by norm_num)
  obtain ⟨A, hA, hS⟩ := scalar_le_of_almost_euclidean.{u} Hp.C1 Hp.C2
  refine ⟨max 1 (64 * A / θ ^ 2), le_max_left _ _, ?_⟩
  intro s p ρ hρ hrad _hneg hsec hvol
  have hρ8 : 0 < ρ / 8 := by positivity
  obtain ⟨hsec8, hvol8⟩ := hBG s.stage.Carrier s.metric p w ρ (ρ / 8) hw hρ8 (by linarith)
    hsec hvol
  obtain ⟨y, hsub, hEuc⟩ := hAE s.stage.Carrier s.metric p (ρ / 8) hρ8 hsec8 hvol8
  have hr0 : 0 < θ * (ρ / 8) := by positivity
  have hyy : y ∈ riemannianBallOf s.metric y (θ * (ρ / 8)) :=
    mem_riemannianBallOf_self s.metric y hr0
  refine ⟨y, hsub hyy, ?_⟩
  have hcan : ∀ x : s.stage.Carrier, (Hp.parameters.neckRadius s.time ^ 2)⁻¹ <
      metricScalarAt s.metric x →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon :=
    fun x hx => slice_canonical_above_neck Hp s x hx
  have hcomplete : RiemannianMetricComplete (I := ThreeModel) s.metric :=
    RiemannianMetricComplete.of_compact _
  have hy34 : y ∈ riemannianBallOf s.metric y (3 * (θ * (ρ / 8)) / 4) :=
    mem_riemannianBallOf_self s.metric y (by positivity)
  have h := hS s.metric hcomplete Hp.epsilon_small _ hcan (ε := 1 / 4) (by norm_num) y hr0 hEuc
    y hy34
  refine h.trans (max_le ?_ ?_)
  · have hsq : ρ ^ 2 ≤ Hp.parameters.neckRadius s.time ^ 2 := pow_le_pow_left₀ hρ.le hrad 2
    calc (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = 1 / ρ ^ 2 := by rw [one_div]
      _ ≤ max 1 (64 * A / θ ^ 2) / ρ ^ 2 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have e : A / (θ * (ρ / 8)) ^ 2 = 64 * A / θ ^ 2 / ρ ^ 2 := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

theorem micro_low_scalar_point_T (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (w : ℝ) (hw : 0 < w) :
    ∃ (D T : ℝ), 1 ≤ D ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
        ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        ρ ≤ Hp.parameters.neckRadius s.time →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ Geometry.Collapse.ballVolume s.metric p ρ →
        ∃ y ∈ riemannianBallOf s.metric p (ρ / 8), metricScalarAt s.metric y ≤ D / ρ ^ 2 := by
  obtain ⟨D, hD, h⟩ := micro_low_scalar_point Hp w hw
  exact ⟨D, 0, hD, fun s _ => h s⟩

end DifferentialGeometry.RicciFlow.LongTime

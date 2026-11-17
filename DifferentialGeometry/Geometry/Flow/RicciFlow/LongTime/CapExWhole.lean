module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialBoundedCurvatureAtDistance
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal
public import DifferentialGeometry.Geometry.Metric.Convergence.Path

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set Filter Topology
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Bundle
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem ray_continuousOn {LM : Type u} [TopologicalSpace LM] [ChartedSpace ThreeSpace LM]
    [IsManifold ThreeModel ∞ LM] [T2Space LM] (gL : SmoothRiemannianMetric ThreeModel LM)
    {γ : ℝ → LM} {ρ : ℝ}
    (hγ : ∀ t₁ ∈ Ico (0 : ℝ) ρ, ∀ t₂ ∈ Ico (0 : ℝ) ρ,
      riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) :
    ContinuousOn γ (Ico (0 : ℝ) ρ) := by
  let _ : LocallyCompactSpace LM :=
    Manifold.locallyCompact_of_finiteDimensional (M := LM) ThreeModel
  let _ : Bundle.RiemannianBundle (TangentSpace Manifold.ThreeSpaceModel : LM → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (TangentSpace Manifold.ThreeSpaceModel : LM → Type _) :=
    ⟨gL.inner, gL.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : PseudoEMetricSpace LM := PseudoEMetricSpace.ofRiemannianMetric ThreeModel LM
  have hiso : Isometry (fun t : Ico (0 : ℝ) ρ => γ t) := by
    intro a b
    have h := hγ a a.2 b b.2
    change riemannianEDistOf gL (γ a) (γ b) = _
    rw [h, Subtype.edist_eq, edist_dist, Real.dist_eq]
  have hc : Continuous (fun t : Ico (0 : ℝ) ρ => γ t) := hiso.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hc

variable {N : ℕ → Type u} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace ThreeSpace (N k)]
  [∀ k, IsManifold ThreeModel ∞ (N k)]
  {LM : Type u} [TopologicalSpace LM] [ChartedSpace ThreeSpace LM] [IsManifold ThreeModel ∞ LM]

theorem noWhole_eventually [∀ k, T2Space (N k)] [∀ k, SigmaCompactSpace (N k)]
    (g : ∀ k, SmoothRiemannianMetric ThreeModel (N k)) (y : ∀ k, N k)
    (hy : Tendsto (fun k => metricScalarAt (g k) (y k)) atTop atTop)
    (gL : SmoothRiemannianMetric ThreeModel LM) (x₀ : LM) (φ : ∀ k, LM → N k)
    (src : ℕ → Set LM) (hsrc : ∀ K : Set LM, IsCompact K → ∀ᶠ k in atTop, K ⊆ src k)
    (hφ : ∀ k, ContinuousOn (φ k) (src k))
    (hconv : ∀ K : Set LM, IsCompact K → ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, ∀ x ∈ K,
      |metricScalarAt (g k) (φ k x) / metricScalarAt (g k) (y k) - metricScalarAt gL x| < e ∧
      |Real.sqrt (metricScalarAt (g k) (y k)) *
          (riemannianEDistOf (g k) (y k) (φ k x)).toReal -
        (riemannianEDistOf gL x₀ x).toReal| < e)
    {γ : ℝ → LM} {t t' : ℝ} (hx₀ : γ 0 = x₀) (ht : 0 ≤ t) (htt' : t ≤ t')
    (hγc : ContinuousOn γ (Icc (0 : ℝ) t'))
    (hγd : ∀ s ∈ Icc (0 : ℝ) t', ∀ s' ∈ Icc (0 : ℝ) t',
      riemannianEDistOf gL (γ s) (γ s') = ENNReal.ofReal |s - s'|)
    (ε C1 C2 : ℝ)
    (hbig : C2 * (metricScalarAt gL (γ t) + 1) + 1 < metricScalarAt gL (γ t')) :
    ∀ᶠ k in atTop, ∀ W : Geometry.Neck.SpatialCanonicalWitness (g k) ε C1 C2 (φ k (γ t)),
      ¬ W.alternative.isWholeComponent := by
  filter_upwards [DifferentialGeometry.Geometry.path_data g y hy gL x₀ φ src hsrc hφ hconv hx₀ hγc hγd one_pos] with k hk
  obtain ⟨hpos, hσ, hratio, -⟩ := hk
  intro W hW
  have hC2 : 0 < C2 := lt_of_lt_of_le one_pos W.one_le_comparison_constant
  have hp := (abs_lt.mp (hratio t ⟨ht, htt'⟩)).2
  have hq := (abs_lt.mp (hratio t' ⟨ht.trans htt', le_rfl⟩)).1
  have hp' : metricScalarAt (g k) (φ k (γ t)) <
      (metricScalarAt gL (γ t) + 1) * metricScalarAt (g k) (y k) :=
    (div_lt_iff₀ hpos).mp (by linarith)
  have hq' : (metricScalarAt gL (γ t) + 1) * C2 * metricScalarAt (g k) (y k) <
      metricScalarAt (g k) (φ k (γ t')) := by
    have h1 : C2 * (metricScalarAt gL (γ t) + 1) < metricScalarAt (g k) (φ k (γ t')) /
        metricScalarAt (g k) (y k) := by linarith
    have h2 := (lt_div_iff₀ hpos).mp h1
    linarith
  have hmem : φ k (γ t') ∈ connectedComponent (φ k (γ t)) :=
    (isPreconnected_Icc.image _ (hσ.mono (Icc_subset_Icc ht le_rfl))).subset_connectedComponent
      ⟨t, ⟨le_rfl, htt'⟩, rfl⟩ ⟨t', ⟨htt', le_rfl⟩, rfl⟩
  have hD := W.alternative.eq_connectedComponent_of_isWholeComponent hW
  have hle := (W.scalar_bounds _ (hD ▸ hmem)).2
  nlinarith [mul_lt_mul_of_pos_left hp' hC2]

end DifferentialGeometry.RicciFlow.LongTime

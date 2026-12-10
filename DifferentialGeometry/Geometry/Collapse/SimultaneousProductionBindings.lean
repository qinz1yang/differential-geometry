module

public import DifferentialGeometry.Geometry.Comparison.AnnularDirections
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RankOneAdaptedCoordinates
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.ModifiedScaleSmooth
public import DifferentialGeometry.Geometry.Collapse.SimultaneousProductionApplications

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Real Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

section Annular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

end Annular

section Sequence

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]

theorem eventually_simultaneous_analytic_data (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
      CurvatureRadius.curvatureRadius (g i) p) (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v)
    (hder : ∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
        curvatureDerivativeNorm (g i) k y ≤
          A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    let v := w / (2 * (1 + 2 * Λ⁻¹) ^ 3)
    ∀ᶠ i in atTop, 4 < α i ∧ (α i)⁻¹ ≤ v ∧
      (∃ ρ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
        LipschitzWith (Real.toNNReal Λ) ρ ∧ ∀ p, 0 < ρ p ∧
          Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * Volume.firstVolumeScale (g i) p v) ∧
      ∀ (p : X i) (r : ℝ) (hr : 0 < r), r ≤ 2 * Volume.firstVolumeScale (g i) p v →
        0 < v / (24 * ∫ t in (0 : ℝ)..1, sinh t ^ 2) ∧
        v / (24 * ∫ t in (0 : ℝ)..1, sinh t ^ 2) ≤
          (DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric (g i) r hr) p 1).toReal ∧
        (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) r hr) p (α i / 4),
          SectionalBoundedBelowAt (normalizedCenterMetric (g i) r hr) y
            (-((α i / 4) ^ 2)⁻¹)) ∧
        ∀ R, 0 < R → 2 * R + 2 < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) r hr) p R,
            curvatureDerivativeNorm (normalizedCenterMetric (g i) r hr) k y ≤
              (2 : ℝ) ^ (K + 2) * A (2 * R + 2) v := by
  let v := w / (2 * (1 + 2 * Λ⁻¹) ^ 3)
  have hden : 1 < 2 * (1 + 2 * Λ⁻¹) ^ 3 := by
    have h := one_le_pow₀ (show 1 ≤ 1 + 2 * Λ⁻¹ by linarith [inv_pos.mpr hΛ])
      (n := 3)
    linarith
  have hv : 0 < v := div_pos hw (by linarith)
  have hvc : v < 4 * Real.pi / 3 := (div_lt_self hw hden).trans hwc
  filter_upwards [Volume.eventually_exists_smooth_modifiedScale hdim g hmetric hα hstand hΛ hw hwc,
    hα.eventually (eventually_gt_atTop 4),
    hα.eventually (eventually_ge_atTop v⁻¹)] with i hscale hi4 hiv
  have hαpos : 0 < α i := by linarith
  have hinv : (α i)⁻¹ ≤ v := by
    rw [inv_le_comm₀ hαpos hv]
    exact hiv
  refine ⟨hi4, hinv, hscale, ?_⟩
  intro p r hr hup
  have hu := (Volume.firstVolumeScale_spec (g i) hdim p hv hvc).1
  have hanti := Volume.firstVolumeScale_strictAntiOn (g i) hdim p
  have hule : Volume.firstVolumeScale (g i) p v ≤ Volume.firstVolumeScale (g i) p (α i)⁻¹ :=
    hanti.antitoneOn ⟨inv_pos.mpr hαpos, hinv.trans_lt hvc⟩ ⟨hv, hvc⟩ hinv
  have hscale' : ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p v) ≤
      CurvatureRadius.curvatureRadius (g i) p :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hule hαpos.le)).trans (hstand i p)
  have hvol := Volume.ballVolume_firstVolumeScale (g i) hdim p hv hvc
  have : ConnectedSpace (X i) := connectedSpace_of_aligned_metric (g i) (hmetric i) p
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let : MetricSpace (X i) := inducedMetricSpace (g i)
  let : RiemannianBundle (fun x : X i => TangentSpace I x) := ⟨(g i).toRiemannianMetric⟩
  have : IsRiemannianManifold I (X i) := inducedMetricSpace_isRiemannianManifold (g i)
  have : IsContinuousRiemannianBundle E (fun x : X i => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle ((g i).toContinuousRiemannianMetric)
  have : CompleteSpace (X i) := by let := inducedMetricSpace (g i); exact complete_of_compact
  exact normalizedCenterMetric_joint_data (g i) (isMetricNorm_of_smoothRiemannianMetric (g i))
    hdim K (fun C => A C v) p hi4 hv hu hr hup hscale' hvol
    (fun C hC => (hA C v hC hv hvc).le)
    (fun C hC hCα k hk y hy => hder i p v hv hvc hinv C hC hCα k hk y hy)

theorem eventually_exists_simultaneous_analytic_scale (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
      CurvatureRadius.curvatureRadius (g i) p) (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v)
    (hder : ∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
        curvatureDerivativeNorm (g i) k y ≤
          A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    let v := w / (2 * (1 + 2 * Λ⁻¹) ^ 3)
    ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρ : ∀ p, 0 < ρ p,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
      ∀ p : X i, Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
        ρ p < 2 * Volume.firstVolumeScale (g i) p v ∧
        0 < v / (24 * ∫ t in (0 : ℝ)..1, sinh t ^ 2) ∧
        v / (24 * ∫ t in (0 : ℝ)..1, sinh t ^ 2) ≤
          (DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric (g i) (ρ p) (hρ p)) p 1).toReal ∧
        (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρ p)) p (α i / 4),
          SectionalBoundedBelowAt (normalizedCenterMetric (g i) (ρ p) (hρ p)) y
            (-((α i / 4) ^ 2)⁻¹)) ∧
        ∀ R, 0 < R → 2 * R + 2 < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρ p)) p R,
            curvatureDerivativeNorm (normalizedCenterMetric (g i) (ρ p) (hρ p)) k y ≤
              (2 : ℝ) ^ (K + 2) * A (2 * R + 2) v := by
  filter_upwards [eventually_simultaneous_analytic_data hdim g hmetric hα hstand K A hA hder
    hΛ hw hwc] with i hi
  have hdata := hi.2.2.2
  obtain ⟨ρ, hsm, hlip, hb⟩ := hi.2.2.1
  refine ⟨ρ, (fun p => (hb p).1), hsm, hlip, fun p => ?_⟩
  exact ⟨(hb p).2.1, (hb p).2.2, hdata p (ρ p) (hb p).1 (hb p).2.2.le⟩

theorem eventually_simultaneous_common_test_range (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
      CurvatureRadius.curvatureRadius (g i) p) (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v)
    (hder : ∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
        curvatureDerivativeNorm (g i) k y ≤
          A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    let v := w / (2 * (1 + 2 * Λ⁻¹) ^ 3)
    ∀ B : ℝ, ∀ᶠ i in atTop, 2 * B + 2 < α i ∧
      ∀ (p : X i) (r : ℝ) (hr : 0 < r), r ≤ 2 * Volume.firstVolumeScale (g i) p v →
        ∀ R, 0 < R → R < B → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) r hr) p R,
            curvatureDerivativeNorm (normalizedCenterMetric (g i) r hr) k y ≤
              (2 : ℝ) ^ (K + 2) * A (2 * R + 2) v := by
  dsimp only
  intro B
  filter_upwards [eventually_simultaneous_analytic_data hdim g hmetric hα hstand K A hA hder
    hΛ hw hwc, hα.eventually (eventually_gt_atTop (2 * B + 2))] with i hi hB
  refine ⟨hB, ?_⟩
  intro p r hr hup R hR hRB k hk y hy
  exact (hi.2.2.2 p r hr hup).2.2.2 R hR (by linarith) k hk y hy

end Sequence

end DifferentialGeometry.Geometry.Collapse

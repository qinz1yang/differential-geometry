module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume.Model

namespace DifferentialGeometry.Geometry.Metric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [SigmaCompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_ballVolume_gt_cube_of_isometricOn
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (hg : DifferentialGeometry.RiemannianMetricComplete (I := J) g)
    (Φ : PartialDiffeomorph I J N M ∞)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      h.inner x v w = g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (p : N) {r0 : ℝ} (hR : 0 < r0) (hball : riemannianBallOf h p r0 ⊆ Φ.source)
    {w : ℝ} (hw : 0 < w) (hwc : w < euclideanUnitBallVolume (Module.finrank ℝ F)) :
    ∃ a > 0, ∀ r, 0 < r → r ≤ a → w * r ^ (Module.finrank ℝ F) <
      ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I N h) (riemannianBallOf h p r)).toReal := by
  let : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace J M
  let : RiemannianBundle (fun x : M => TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (fun x : M => TangentSpace J x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric J M
  have : CompleteSpace M := hg.complete
  have : IsRiemannianManifold J M := ⟨fun _ _ => rfl⟩
  have : T2Space (TangentBundle J M) := inferInstance
  have hEnorm : IsMetricNorm (I := J) g := isMetricNorm_of_riemannianBundle (I := J) g
  let c := euclideanUnitBallVolume (Module.finrank ℝ F)
  have hc : 0 < c := euclideanUnitBallVolume_pos (Module.finrank ℝ F)
  have hwc' : w < c := hwc
  let b := (c + w) / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hwb : w < b := by dsimp only [b]; linarith
  have hbc : b < c := by dsimp only [b]; linarith
  let ε := 1 - b / c
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hc).mpr hbc)
  have hε1 : ε < 1 := by dsimp only [ε]; linarith [div_pos hb hc]
  obtain ⟨ρ, hρ, hsmall⟩ := Comparison.Volume.exists_ballVolume_euclidean_ratio (I := J) g hEnorm (Φ p) ε hε hε1
  refine ⟨min (ρ / 2) r0, lt_min (half_pos hρ) hR, ?_⟩
  intro r hr hra
  have hrρ : r < ρ := (hra.trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  have hrR : r ≤ r0 := hra.trans (min_le_right _ _)
  have hballr : riemannianBallOf h p r ⊆ Φ.source :=
    (riemannianBallOf_mono h p hrR).trans hball
  have hvol : (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure J M g) (riemannianBallOf g (Φ p) r) =
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I N h) (riemannianBallOf h p r) :=
    DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer.ballVolume_eq_of_isometricOn h g Φ hmetric hballr
  have hlow := (hsmall hr hrρ).1
  have hfin : (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I N h) (riemannianBallOf h p r) ≠ ⊤ :=
    (DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer.ballVolume_lt_top_of_compactSpace h p r).ne
  change _ ≤ (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure J M g) (riemannianBallOf g (Φ p) r) at hlow
  rw [hvol] at hlow
  have hreal := ENNReal.toReal_mono hfin hlow
  rw [Comparison.Volume.volume_unitBall_eq_ofReal_euclideanUnitBallVolume (E := F)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le),
    ENNReal.toReal_ofReal (pow_nonneg hr.le (Module.finrank ℝ F)),
    ENNReal.toReal_ofReal (euclideanUnitBallVolume_pos (Module.finrank ℝ F)).le] at hreal
  have hcoeff : (1 - ε) * c = b := by
    dsimp only [ε]
    rw [sub_sub_cancel, div_mul_cancel₀ b hc.ne']
  have hlower : b * r ^ (Module.finrank ℝ F) ≤
      ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I N h) (riemannianBallOf h p r)).toReal := by
    calc
      b * r ^ (Module.finrank ℝ F) = (1 - ε) * (r ^ (Module.finrank ℝ F) * c) := by
        rw [← hcoeff]; ring
      _ ≤ ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I N h) (riemannianBallOf h p r)).toReal :=
        hreal
  exact (mul_lt_mul_of_pos_right hwb (pow_pos hr (Module.finrank ℝ F))).trans_le hlower

end Transfer

theorem scaled_volume_factor {c : ℝ} (hc : 0 < c) (a b : ℝ) (hb : 0 < b) :
    a / (c⁻¹ * b * Real.sqrt (c⁻¹ * b)) = Real.sqrt c ^ 3 * (a / (b * Real.sqrt b)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = c :=
    ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, Real.sq_sqrt hc.le⟩
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_sq hs.le, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg s)), Real.sqrt_inv,
    Real.sqrt_sq hs.le]
  field_simp

end DifferentialGeometry.Geometry.Metric

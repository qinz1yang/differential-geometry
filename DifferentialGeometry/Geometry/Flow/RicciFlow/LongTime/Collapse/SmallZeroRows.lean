import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.UniformZeroWitnesses
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypes
import DifferentialGeometry.Geometry.Collapse.SmallGeometry
import DifferentialGeometry.Geometry.Collapse.SmallRadial
import DifferentialGeometry.Geometry.Collapse.SmallZeroRows
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteZeroCore.SublevelTypes

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Manifold
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.MetricSmoothing DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.MetricGeometry Set Filter Bundle
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal Topology
universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓡 3
namespace DifferentialGeometry.Geometry.Collapse
theorem lpa05_selected_sublevel_types_withCarrier_smallSources
    {β : ℕ → ℝ} (hβ : 0 < β 1) (hβone : β 1 < 1) {ζ : ℝ} (hβζ : β 1 < ζ) (hζone : ζ < 1) :
    ∃ ε δ' Λ' : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ' ∧ 0 < Λ' ∧
    ∀ T : ℝ, 0 < T → 20 * Λ' ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 →
    ∀ (X : ℕ → Type u) [_mX : ∀ i, MetricSpace (X i)] [_cX : ∀ i, ChartedSpace E3 (X i)]
      [_sX : ∀ i, IsManifold I3 ∞ (X i)] [_cptX : ∀ i, CompactSpace (X i)]
      (g : ∀ i, SmoothRiemannianMetric I3 (X i))
      (_hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
      (α : ℕ → ℝ), Tendsto α atTop atTop →
      (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
        curvatureRadius (g i) p) →
    ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ → ℝ),
      (∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) →
      (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
        ∀ C, 0 < C → C < α i → ∀ k ≤ K,
        ∀ y ∈ riemannianBallOf (g i) p (C * firstVolumeScale (g i) p v),
          curvatureDerivativeNorm (g i) k y ≤
            A C v * (firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
    ∀ oX : ∀ i, ManifoldOrientation (𝓡 3) (X i) 3,
    ∀ (Λ w : ℝ), 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
    ∃ S : ∀ i, SmallManifoldModel (I := I3) (X i),
    let Y := fun i => (S i).Carrier
    let mY := fun i => (S i).metricSpace
    letI _smallMetrics := mY
    letI _smallCharts := fun i => (S i).charts
    letI _smallSmooth := fun i => (S i).smooth
    ∃ oY : ∀ i, ManifoldOrientation I3 (Y i) 3,
      (∀ i, (S i).diffeo.symm.preservesOrientation (oX i) (oY i)) ∧
    let gY := fun i => (S i).metric (g i)
    ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ i in atTop,
      ∀ (ρ : X i → ℝ) (hρ : ∀ p, 0 < ρ p), Continuous ρ →
        (∀ p, ρ p ≤ 2 * firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
      let ρY := ρ ∘ (S i).diffeo
      let hρY := fun p => hρ ((S i).diffeo p)
      ∃ (N C : Y i → Type) (_modelMetrics : ∀ b, MetricSpace (N b))
        (_modelCharts : ∀ b, ChartedSpace E3 (N b))
        (_modelSmooth : ∀ b, IsManifold I3 ∞ (N b))
        (_coneMetrics : ∀ b, MetricSpace (C b)) (o : ∀ b, C b),
        ∃ Z : ZeroModelFamily I3 (Y i) (gY i) ρY hρY β N C o δ ε e T V,
          (∀ c (hc : c ∈ Z.centres), ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
            CompactModelSublevel (oY i) (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            PointSoulCoreSublevel (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            CircleSoulCoreSublevel (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            ProjectiveSoulCoreSublevel (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            KleinSoulCoreSublevel (N (Z.zero c hc).model)
              {x | (Z.zero c hc).radial x ≤ ρ'}) ∧
          ∀ c (hc : c ∈ Z.centres) level,
            Nonempty ({x : Y i // (Z.zero c hc).radial x ≤ level} ≃ₜ
              {x : X i // smallModel_backFunction (mM := _mX i) (S i)
                (Z.zero c hc).radial x ≤ level}) := by
  classical
  obtain ⟨ε, δ', Λ', hε, hε1, hδ', hΛ', hrow⟩ :=
    selected_sublevel_types_withCarrier hβ hβone hβζ hζone
  refine ⟨ε, δ', Λ', hε, hε1, hδ', hΛ', ?_⟩
  intro T hT hTΛ e he he1 X mX cX sX cptX g hmetric α hα hstand K hK A hA hder
    oX Λ w hΛ hw hwc
  let S := fun i => smallCompactThreeModel (X i)
  let Y := fun i => (S i).Carrier
  let mY := fun i => (S i).metricSpace
  let smallMetrics := mY
  let smallCharts := fun i => (S i).charts
  let smallSmooth := fun i => (S i).smooth
  let smallCompact : ∀ i, CompactSpace (Y i) :=
    fun i => (S i).diffeo.toHomeomorph.symm.compactSpace
  let oY := fun i => Classical.choose ((S i).exists_orientation (oX i))
  have hO : ∀ i, (S i).diffeo.symm.preservesOrientation (oX i) (oY i) :=
    fun i => Classical.choose_spec ((S i).exists_orientation (oX i))
  refine ⟨S, oY, hO, ?_⟩
  let gY := fun i => (S i).metric (g i)
  have hm : ∀ i a b, riemannianEDistOf (gY i) a b = ENNReal.ofReal (dist a b) :=
    fun i => (S i).metric_aligned (g i) (hmetric i)
  have hs : ∀ i (p : Y i),
      ENNReal.ofReal (α i * firstVolumeScale (gY i) p (α i)⁻¹) ≤
        curvatureRadius (gY i) p := by
    intro i p
    rw [smallModel_firstVolumeScale, smallModel_curvatureRadius]
    exact hstand i ((S i).diffeo p)
  have hd : ∀ i (p : Y i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (gY i) p (C * firstVolumeScale (gY i) p v),
        curvatureDerivativeNorm (gY i) k y ≤
          A C v * (firstVolumeScale (gY i) p v ^ (k + 2))⁻¹ := by
    intro i p v hv hvc hav C hC hCa k hk y hy
    rw [smallModel_curvatureDerivativeNorm, smallModel_firstVolumeScale]
    apply hder i ((S i).diffeo p) v hv hvc hav C hC hCa k hk ((S i).diffeo y)
    rw [smallModel_ball_preimage, smallModel_firstVolumeScale] at hy
    exact hy
  obtain ⟨V, hTV, δ, hδ, hδδ', hmodels⟩ :=
    hrow T hT hTΛ e he he1 Y gY hm α hα hs K hK A hA hd oY Λ w hΛ hw hwc
  refine ⟨V, hTV, δ, hδ, hδδ', ?_⟩
  filter_upwards [hmodels] with i hi
  intro ρ hρ hcont hbound
  have hboundY : ∀ p, (ρ ∘ (S i).diffeo) p ≤
      2 * firstVolumeScale (gY i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := by
    intro p
    rw [smallModel_firstVolumeScale]
    exact hbound ((S i).diffeo p)
  obtain ⟨N, C, mN, cN, sN, mC, o, Z, htypes⟩ :=
    hi (ρ ∘ (S i).diffeo) (fun p => hρ ((S i).diffeo p))
      (hcont.comp (S i).diffeo.continuous) hboundY
  let modelMetrics := mN
  let modelCharts := cN
  let modelSmooth := sN
  let coneMetrics := mC
  refine ⟨N, C, mN, cN, sN, mC, o, Z, htypes, ?_⟩
  intro c hc level
  exact ⟨smallModel_sublevel_homeomorph (mM := mX i) (S i)
    (Z.zero c hc).radial level⟩
end DifferentialGeometry.Geometry.Collapse

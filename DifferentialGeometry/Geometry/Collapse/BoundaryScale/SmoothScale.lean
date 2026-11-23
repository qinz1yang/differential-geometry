module

public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Metric.BallVolumeTransfer
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.AnalyticData
public import DifferentialGeometry.Topology.MetricSpace.LipschitzEnvelope
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.BoundaryCompactSmoothing

@[expose] public section

set_option autoImplicit false

noncomputable section

section FirstScaleInterior

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal NNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Collapse
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Carrier

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem distanceToBoundary_pos_of_mem_interior {p : W.Carrier}
    (hp : p ∈ W.model.interior W.Carrier) : 0 < distanceToBoundary W g p := by
  have : TopologicalSpace.MetrizableSpace W.Carrier := Manifold.metrizableSpace W.model W.Carrier
  have hzero : riemannianClosedBallOf g p 0 ⊆ W.model.interior W.Carrier := by
    intro x hx
    change riemannianEDistOf g p x ≤ ENNReal.ofReal 0 at hx
    rw [ENNReal.ofReal_zero] at hx
    let em : EMetricSpace W.Carrier := inducedEMetricSpace g
    have hd : edist p x = 0 := le_zero_iff.mp hx
    rwa [← eq_of_edist_eq_zero hd]
  simpa only [ENNReal.ofReal_zero] using
    (ofReal_lt_distanceToBoundary_iff (W := W) (g := g) (r := 0)).mpr hzero

theorem exists_ballVolume_gt_cube_of_distanceToBoundary_pos (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∃ a > 0, ∀ r, 0 < r → r ≤ a → w * r ^ 3 < (ballVolume g p r).toReal := by
  have hd' : ENNReal.ofReal 0 < distanceToBoundary W g p := by simpa using hd
  obtain ⟨ρ, -, hρ0', hρd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd'
  have hρ : 0 < ρ := (ENNReal.ofReal_lt_ofReal_iff'.mp hρ0').1
  let R : ℝ := ρ / 2
  have hR : 0 < R := half_pos hρ
  have hRρ : R < ρ := half_lt_self hρ
  have hRρ' : ENNReal.ofReal R < ENNReal.ofReal ρ :=
    (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hRρ
  let U : TopologicalSpace.Opens W.Carrier :=
    ⟨riemannianBallOf g p ρ, isOpen_lt (continuous_riemannianEDist g p) continuous_const⟩
  have hUint : (U : Set W.Carrier) ⊆ W.model.interior W.Carrier :=
    riemannianBallOf_subset_interior W g hρd.le
  have hpU : p ∈ U := by
    change riemannianEDistOf g p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcloU : riemannianClosedBallOf g p R ⊆ U := fun x hx =>
    lt_of_le_of_lt (show riemannianEDistOf g p x ≤ ENNReal.ofReal R from hx) hRρ'
  have : BoundarylessManifold W.model U :=
    ⟨fun x => W.model.isInteriorPoint_iff_isInteriorPoint_val.mpr (hUint x.property)⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) U := Manifold.interiorChartedSpace W.model ∞
  have : IsManifold (𝓡 3) ∞ U := Manifold.interiorIsManifold W.model ∞
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen W.model U.isOpen)
  have : ConnectedSpace U :=
    isConnected_iff_connectedSpace.mp (isPathConnected_riemannianBallOf g p hρ).isConnected
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  have hι : IsLocalDiffeomorph (𝓡 3) W.model ∞ (Subtype.val : U → W.Carrier) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I := W.model) U)
      (Manifold.interiorAtlasDiffeomorph W.model ∞ (M := U)).symm.isLocalDiffeomorph
  let gU : SmoothRiemannianMetric (𝓡 3) U := localPullMetric g Subtype.val hι
  let K : Set U := Subtype.val ⁻¹' riemannianClosedBallOf g p R
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' riemannianClosedBallOf g p R))
    rw [Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hcloU hx⟩, rfl⟩)]
    exact (Geometry.Metric.isClosed_riemannianClosedBallOf g p R).isCompact
  obtain ⟨g', O, hg', hO, hKO, hg'O, -⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I := 𝓡 3) gU hK
  let O' : TopologicalSpace.Opens U := ⟨O, hO⟩
  have hF : IsLocalDiffeomorph (𝓡 3) W.model ∞ (fun x : O' => (x : U).val) :=
    isLocalDiffeomorph_comp hι (isLocalDiffeomorph_subtype_val (I := 𝓡 3) O')
  let Ψ : PartialDiffeomorph (𝓡 3) W.model U W.Carrier ∞ :=
    partialDiffeomorphOfInjOn Subtype.val O' hι.contMDiff.contMDiffOn hF
      Subtype.val_injective.injOn
  have hmetric := isometricOn_symm g g' Ψ (fun z hz a b => by
    rw [hg'O z hz]
    exact localPullMetric_inner g Subtype.val hι z a b)
  have hball : riemannianBallOf g p R ⊆ Ψ.symm.source := by
    intro y hy
    have hyc : y ∈ riemannianClosedBallOf g p R :=
      show riemannianEDistOf g p y ≤ ENNReal.ofReal R from le_of_lt hy
    exact ⟨⟨y, hcloU hyc⟩, hKO hyc, rfl⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  have hwc' : w < euclideanUnitBallVolume
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [finrank_euclideanSpace_fin, euclideanUnitBallVolume_three_eq]
    exact hwc
  have h := DifferentialGeometry.Geometry.Metric.exists_ballVolume_gt_cube_of_isometricOn
    g g' hg' Ψ.symm hmetric p hR hball hw hwc'
  simpa only [finrank_euclideanSpace_fin, DifferentialGeometry.Geometry.Collapse.ballVolume]
    using h

theorem firstVolumeScale_spec_of_distanceToBoundary_pos (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    0 < firstVolumeScale g p w ∧
      (ballVolume g p (firstVolumeScale g p w)).toReal = w * firstVolumeScale g p w ^ 3 ∧
      ∀ r, 0 < r → r < firstVolumeScale g p w → w * r ^ 3 < (ballVolume g p r).toReal :=
  Real.firstPositiveCrossing_cube_spec_of_bounded
    ((ballVolume_toReal_monotone g p).monotoneOn (Ioi 0))
    (fun r _ => ballVolume_toReal_continuousWithinAt_left g p r) hw
    (exists_ballVolume_gt_cube_of_distanceToBoundary_pos W g p hd hw hwc)
    ⟨(Integral.Measure.riemannianVolumeMeasure (I := W.model) (M := W.Carrier) g univ).toReal,
      fun r _ => ballVolume_toReal_le_total g p r⟩

theorem firstVolumeScale_pos_of_distanceToBoundary_pos (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w)
    (hwc : w < euclideanThreeUnitBallVolume) : 0 < firstVolumeScale g p w :=
  (firstVolumeScale_spec_of_distanceToBoundary_pos W g p hd hw hwc).1

end Carrier

end DifferentialGeometry.Geometry.Collapse

end FirstScaleInterior

section ScalarSmoothing

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem CompactCarrier.exists_smooth_scalar_approx (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {f : W.Carrier → ℝ} {L₀ : ℝ}
    (hf : ∀ x y, ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal L₀ * riemannianEDistOf g x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧ (∀ x, |F x - f x| < ε) ∧
      ∃ L < L₀ + ε, ∀ x y,
        ENNReal.ofReal |F x - F y| ≤ ENNReal.ofReal L * riemannianEDistOf g x y := by
  rcases lt_or_ge L₀ 0 with hL | hL
  · have hconst : ∀ x y, f x = f y := by
      intro x y
      have h := hf x y
      rw [ENNReal.ofReal_of_nonpos hL.le, zero_mul, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    refine ⟨f, ?_, fun x => by simpa using hε, L₀ + ε / 2, by linarith, fun x y => ?_⟩
    · rcases isEmpty_or_nonempty W.Carrier with hM | ⟨⟨x₀⟩⟩
      · exact fun x => (IsEmpty.false x).elim
      · have hfx : f = fun _ => f x₀ := funext fun x => hconst x x₀
        rw [hfx]
        exact contMDiff_const
    · rw [hconst x y, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  · obtain ⟨F, hF, hclose, hlip⟩ :=
      exists_contMDiff_edist_lipschitz_approx g (K := Real.toNNReal L₀) hf (half_pos hε)
    refine ⟨F, hF, fun x => (hclose x).trans (by linarith), L₀ + ε / 2, by linarith,
      fun x y => ?_⟩
    have h := hlip x y
    rwa [Real.coe_toNNReal _ hL] at h

theorem exists_smooth_scale_of_envelope (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {l u : W.Carrier → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hl : ∀ p, 0 < l p)
    (henv : ∀ p q, l p - Λ / 2 * (riemannianEDistOf g p q).toReal ≤ u q) :
    ∃ ρ : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ p, 0 < ρ p) ∧
      (∀ p, l p / 2 ≤ ρ p ∧ ρ p ≤ 2 * u p) ∧
      ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y := by
  obtain ⟨f, hfc, hf, hlf⟩ : ∃ f : W.Carrier → ℝ, Continuous f ∧
      (∀ x y, ENNReal.ofReal |f x - f y| ≤
        ENNReal.ofReal (Λ / 2) * riemannianEDistOf g x y) ∧
      ∀ p, l p ≤ f p ∧ f p ≤ u p := by
    let := inducedMetricSpace g
    obtain ⟨f, hflip, hlf, huf⟩ :=
      (Metric.exists_lipschitzWith_between_iff (Real.toNNReal (Λ / 2)) l u).mpr (by
        intro p q
        simpa only [Real.coe_toNNReal (Λ / 2) (by positivity : (0 : ℝ) ≤ Λ / 2),
          inducedMetricSpace_dist g] using henv p q)
    refine ⟨f, hflip.continuous, fun x y => ?_, fun p => ⟨hlf p, huf p⟩⟩
    have h := hflip.edist_le_mul x y
    rw [edist_dist, Real.dist_eq] at h
    exact h
  rcases isEmpty_or_nonempty W.Carrier with hM | hM
  · exact ⟨fun _ => 0, fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim⟩
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hfc.continuousOn
  have hm : 0 < f x₀ := (hl x₀).trans_le (hlf x₀).1
  have hmf : ∀ p, f x₀ ≤ f p := fun p => hmin (mem_univ p)
  set ε : ℝ := min (f x₀ / 2) (Λ / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨ρ, hρ, hclose, L, hL, hlip⟩ :=
    CompactCarrier.exists_smooth_scalar_approx W g hf hε0
  have hεm : ε ≤ f x₀ / 2 := min_le_left _ _
  have hεΛ : ε ≤ Λ / 2 := min_le_right _ _
  have hlow : ∀ p, l p / 2 ≤ ρ p := by
    intro p
    have h1 := (abs_lt.mp (hclose p)).1
    have h2 := hmf p
    have h3 := (hlf p).1
    linarith
  refine ⟨ρ, hρ, fun p => (half_pos (hl p)).trans_le (hlow p), fun p => ⟨hlow p, ?_⟩,
    fun x y => (hlip x y).trans ?_⟩
  · have h1 := (abs_lt.mp (hclose p)).2
    have h2 := hmf p
    have h3 := (hlf p).2
    linarith
  · gcongr
    linarith

end DifferentialGeometry.Geometry.Collapse

end ScalarSmoothing

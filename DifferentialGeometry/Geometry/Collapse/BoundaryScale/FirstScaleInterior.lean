module

public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Metric.BallVolumeTransfer

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal NNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Collapse
universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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
    (Comparison.Volume.BishopGromovBoundaryBuffer.ofReal_lt_distanceToBoundary_iff (W := W) (g := g) (r := 0)).mpr hzero

theorem exists_ballVolume_gt_cube_of_distanceToBoundary_pos (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∃ a > 0, ∀ r, 0 < r → r ≤ a → w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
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
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen W.model U.isOpen)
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
  have hmetric := Comparison.Volume.BishopGromovBoundaryBuffer.isometricOn_symm g g' Ψ (fun z hz a b => by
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
    rw [finrank_euclideanSpace_fin, Comparison.Volume.euclideanUnitBallVolume_three_eq]
    exact hwc
  have h := DifferentialGeometry.Geometry.Metric.exists_ballVolume_gt_cube_of_isometricOn
    g g' hg' Ψ.symm hmetric p hR hball hw hwc'
  simpa only [finrank_euclideanSpace_fin, DifferentialGeometry.Geometry.Measure.ballVolume]
    using h

theorem firstVolumeScale_spec_of_distanceToBoundary_pos (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    0 < Comparison.Volume.firstVolumeScale g p w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g p (Comparison.Volume.firstVolumeScale g p w)).toReal = w * Comparison.Volume.firstVolumeScale g p w ^ 3 ∧
      ∀ r, 0 < r → r < Comparison.Volume.firstVolumeScale g p w → w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal :=
  Real.firstPositiveCrossing_cube_spec_of_bounded
    ((Comparison.Volume.ballVolume_toReal_monotone g p).monotoneOn (Ioi 0))
    (fun r _ => Comparison.Volume.ballVolume_toReal_continuousWithinAt_left g p r) hw
    (exists_ballVolume_gt_cube_of_distanceToBoundary_pos W g p hd hw hwc)
    ⟨(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := W.model) (M := W.Carrier) g univ).toReal,
      fun r _ => Comparison.Volume.ballVolume_toReal_le_total g p r⟩

theorem firstVolumeScale_pos_of_distanceToBoundary_pos (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w)
    (hwc : w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume) : 0 < Comparison.Volume.firstVolumeScale g p w :=
  (firstVolumeScale_spec_of_distanceToBoundary_pos W g p hd hw hwc).1

end Carrier

end DifferentialGeometry.Geometry.Collapse

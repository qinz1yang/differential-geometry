module

public import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopGeom
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleFibredSurface
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Geometry.Neck.CompactClassification
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

abbrev LoopLen := {ℓ : ℝ // 0 < ℓ}

instance : ConnectedSpace SphereLoop := inferInstance

def loopLabel (ℓ : LoopLen) : SphereLoop ≃ₜ SphereLoop :=
  Homeomorph.prodCongr (Homeomorph.refl _)
    (Homeomorph.addRight (((ℓ.1 : ℝ) : AddCircle (1 : ℝ))))

abbrev LoopC (ℓ : LoopLen) :=
  CarrierRechart (loopLabel ℓ) (DifferentialGeometry.Topology.productModelEquiv 2)

def loopDiffeo (ℓ : LoopLen) :
    SphereLoop ≃ₘ⟮IC, 𝓡 3⟯ LoopC ℓ :=
  CarrierRechart.diffeomorph (loopLabel ℓ) (DifferentialGeometry.Topology.productModelEquiv 2)

instance (ℓ : LoopLen) : CompactSpace (LoopC ℓ) :=
  (CarrierRechart.toSource (loopLabel ℓ)
    (DifferentialGeometry.Topology.productModelEquiv 2)).symm.compactSpace

def loopMetric3 (ℓ : LoopLen) : SmoothRiemannianMetric (𝓡 3) (LoopC ℓ) :=
  Diffeomorph.pullbackMetricCross (loopMetric ℓ.1 ℓ.2) (loopDiffeo ℓ).symm

@[reducible] def loop (ℓ : LoopLen) : MetricSpace (LoopC ℓ) :=
  inducedMetricSpace (loopMetric3 ℓ)

theorem loopMetric3_riemannianEDist_eq_dist (ℓ : LoopLen) :
    letI := loop ℓ
    ∀ a b : LoopC ℓ,
      riemannianEDistOf (loopMetric3 ℓ) a b = ENNReal.ofReal (dist a b) :=
  inducedMetricSpace_hmetric (loopMetric3 ℓ)

theorem loopMetric3_edist (ℓ : LoopLen) (a b : LoopC ℓ) :
    riemannianEDistOf (loopMetric3 ℓ) a b =
      riemannianEDistOf (loopMetric ℓ.1 ℓ.2) ((loopDiffeo ℓ).symm a)
        ((loopDiffeo ℓ).symm b) :=
  riemannianEDistOf_pullbackMetricCross (loopMetric ℓ.1 ℓ.2) (loopDiffeo ℓ).symm a b

theorem loopMetric3_sectional (ℓ : LoopLen) (x : LoopC ℓ) :
    SectionalBoundedBelowAt (loopMetric3 ℓ) x 0 := by
  intro v w
  rw [zero_mul]
  rw [loopMetric3, Curvature.metricRm04Standard_pullbackCross]
  simpa only [zero_mul] using loopMetric_sectional ℓ.1 ℓ.2 ((loopDiffeo ℓ).symm x)
    (mfderiv (𝓡 3) IC (loopDiffeo ℓ).symm x v) (mfderiv (𝓡 3) IC (loopDiffeo ℓ).symm x w)

theorem exists_loopMetric3_curvature_bounds (K : ℕ) :
    ∃ A : ℝ, ∀ (ℓ : LoopLen), ∀ k ≤ K, ∀ x : LoopC ℓ,
      curvDerivNorm k (loopMetric3 ℓ) x ≤ A := by
  obtain ⟨A, hA⟩ := exists_loop_curvature_bounds K
  refine ⟨A, fun ℓ k hk x => ?_⟩
  exact (DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.curvDerivNorm_pullbackMetricCross
    (loopMetric ℓ.1 ℓ.2) (loopDiffeo ℓ).symm k x).trans_le
      (hA ℓ.1 ℓ.2 k hk ((loopDiffeo ℓ).symm x))

theorem loopOrientation (ℓ : LoopLen) :
    Nonempty (ManifoldOrientation (𝓡 3) (LoopC ℓ) 3) := by
  let product := productOrientation (𝓡 2) 𝓘(ℝ, ℝ) (by decide) (by decide)
    (sphereOrientation 2 (by decide)) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.addCircleOrientation
  let sourceSmooth := Topology.Manifold.smoothOrientationOfManifoldOrientation IC
    (by simpa using product)
  let targetSmooth := Topology.Manifold.pullbackSmoothOrientation (𝓡 3) IC
    (loopDiffeo ℓ).symm (loopDiffeo ℓ).symm.contMDiff
    (fun x => ((loopDiffeo ℓ).symm.mfderivToContinuousLinearEquiv
      (by simp) x).bijective) sourceSmooth
  obtain ⟨O, hO⟩ :=
    Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 3) targetSmooth
  exact ⟨by simpa using O⟩

theorem loopMetric3_preimage_ball (ℓ : LoopLen) (p : SphereLoop) (ε : ℝ) :
    (loopDiffeo ℓ) ⁻¹' riemannianBallOf (loopMetric3 ℓ) (loopDiffeo ℓ p) ε =
      riemannianBallOf (loopMetric ℓ.1 ℓ.2) p ε := by
  ext y
  change riemannianEDistOf (loopMetric3 ℓ) (loopDiffeo ℓ p) (loopDiffeo ℓ y) <
    ENNReal.ofReal ε ↔ riemannianEDistOf (loopMetric ℓ.1 ℓ.2) p y < ENNReal.ofReal ε
  rw [loopMetric3_edist, Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]

theorem loopMetric3_volume_ge (ℓ : LoopLen) (p : SphereLoop) (ε : ℝ) :
    Integral.Measure.riemannianVolumeMeasure IC SphereLoop (loopMetric ℓ.1 ℓ.2)
        (riemannianBallOf (loopMetric ℓ.1 ℓ.2) p ε) ≤
      Integral.Measure.riemannianVolumeMeasure (𝓡 3) (LoopC ℓ) (loopMetric3 ℓ)
        (riemannianBallOf (loopMetric3 ℓ) (loopDiffeo ℓ p) ε) := by
  let _ : MeasurableSpace SphereLoop := borel _
  have _ : BorelSpace SphereLoop := ⟨rfl⟩
  let _ : MeasurableSpace (LoopC ℓ) := borel _
  have _ : BorelSpace (LoopC ℓ) := ⟨rfl⟩
  have h :
      Integral.Measure.riemannianVolumeMeasure (𝓡 3) (LoopC ℓ) (loopMetric3 ℓ) =
        MeasureTheory.Measure.map (loopDiffeo ℓ)
          (Integral.Measure.riemannianVolumeMeasure IC SphereLoop
            (loopMetric ℓ.1 ℓ.2)) :=
    Integral.Measure.riemannianVolumeMeasure_pullback_cross
      (loopMetric ℓ.1 ℓ.2) (loopDiffeo ℓ).symm
  have hm : AEMeasurable (loopDiffeo ℓ : SphereLoop → LoopC ℓ)
      (Integral.Measure.riemannianVolumeMeasure IC SphereLoop
        (loopMetric ℓ.1 ℓ.2)) :=
    (loopDiffeo ℓ).continuous.aemeasurable
  rw [h, ← loopMetric3_preimage_ball ℓ p ε]
  exact MeasureTheory.Measure.le_map_apply hm _

theorem exists_loopMetric3_volume {ε : ℝ} (hε : 0 < ε) (z : S2) :
    ∃ w : ℝ, 0 < w ∧ ∀ (ℓ : LoopLen) (a : ℝ), 2 * ε ≤ ℓ.1 →
      ENNReal.ofReal w ≤
        Integral.Measure.riemannianVolumeMeasure (𝓡 3) (LoopC ℓ) (loopMetric3 ℓ)
          (riemannianBallOf (loopMetric3 ℓ)
            (loopDiffeo ℓ (loopCoverS ℓ.1 a (z, 0))) ε) := by
  obtain ⟨w, hw, h⟩ := exists_loop_volume hε z
  refine ⟨w, hw, fun ℓ a h2 => (h ℓ.1 a ℓ.2 h2).trans ?_⟩
  exact loopMetric3_volume_ge ℓ _ ε

end DifferentialGeometry.Geometry.Collapse

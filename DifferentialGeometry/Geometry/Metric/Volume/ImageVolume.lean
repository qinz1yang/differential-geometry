module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance instMeasurableSpaceImageVolume : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : Opens M) : MeasurableSpace U := borel U
private local instance (U : Opens M) : BorelSpace U := ⟨rfl⟩

theorem volume_image_lower_of_metric_lower (gM : SmoothRiemannianMetric I M)
    (gN : SmoothRiemannianMetric J N) (U : Opens M) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ (fun x : U => f x))
    (hinj : Set.InjOn f U) (hE : Module.finrank ℝ E = 3)
    {S : Set M} (hS : IsOpen S) (hSU : S ⊆ U) (hSmeas : MeasurableSet S)
    (hcomp : ∀ x ∈ S, ∀ v : TangentSpace I x,
      gM.inner x v v ≤ (8 / 7) * gN.inner (f x) (mfderiv I J f x v)
        (mfderiv I J f x v)) :
    ENNReal.ofReal (2 / 3) * riemannianVolumeMeasure I M gM S ≤
      riemannianVolumeMeasure J N gN (f '' S) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  have hinjU : Injective (fun x : U => f x) := by
    intro x y hxy
    exact Subtype.ext (hinj x.2 y.2 hxy)
  have hSopen : IsOpen ((Subtype.val : U → M) ⁻¹' S) := hS.preimage continuous_subtype_val
  have hS'meas : MeasurableSet ((Subtype.val : U → M) ⁻¹' S) :=
    hSopen.measurableSet
  let gU := gM.restrictOpen U
  let gp := pullbackMetricOfInjectiveLocalDiffeomorph gN (fun x : U => f x) hf hinjU
  have hmetric : ∀ (x : U) (v w : TangentSpace I x),
      gp.inner x v w = gN.inner (f x) (mfderiv I J (fun x : U => f x) x v)
        (mfderiv I J (fun x : U => f x) x w) :=
    pullbackMetricOfInjectiveLocalDiffeomorph_inner gN (fun x : U => f x) hf hinjU
  have h1 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    gp gN (fun x : U => f x) hf hinjU hmetric hS'meas
  have himg : (fun x : U => f x) '' ((Subtype.val : U → M) ⁻¹' S) = f '' S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  rw [← himg, ← h1]
  have hS2 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    gM U hSmeas hSU
  have hcomp' : ∀ x ∈ ((Subtype.val : U → M) ⁻¹' S : Set U), ∀ v : TangentSpace I x,
      gU.inner x v v ≤ (8 / 7) * gp.inner x v v := by
    intro x hx v
    rw [show gU.inner x v v = gM.inner x.val v v from
      SmoothRiemannianMetric.restrictOpen_inner gM U x v v]
    rw [hmetric x v v]
    have hmd : MDifferentiableAt I J f x.val :=
      (contMDiffAt_subtype_iff.mp (hf.contMDiff.contMDiffAt (x := x))).mdifferentiableAt
        (by simp)
    have hcomp_mf : mfderiv I J (fun x : U => f x) x =
        (mfderiv I J f x.val).comp (mfderiv I I (Subtype.val : U → M) x) :=
      mfderiv_comp x hmd (hasMFDerivAt_subtype_val (I := I) U x).mdifferentiableAt
    rw [hcomp_mf]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
    exact hcomp x.val hx v
  have hle := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_le_on
    gp gU hS'meas (by norm_num : (0 : ℝ) < 8 / 7) hcomp'
  rw [hS2] at hle
  have hc : ENNReal.ofReal (2 / 3) *
      ENNReal.ofReal (Real.sqrt ((8 / 7 : ℝ) ^ Module.finrank ℝ E)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← _root_.ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hE]
    have hs : Real.sqrt ((8 / 7 : ℝ) ^ 3) ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      norm_num
    nlinarith [Real.sqrt_nonneg ((8 / 7 : ℝ) ^ 3)]
  calc
    ENNReal.ofReal (2 / 3) * _ ≤ ENNReal.ofReal (2 / 3) *
        (ENNReal.ofReal (Real.sqrt ((8 / 7 : ℝ) ^ Module.finrank ℝ E)) * _) :=
      mul_le_mul' le_rfl hle
    _ = (ENNReal.ofReal (2 / 3) *
          ENNReal.ofReal (Real.sqrt ((8 / 7 : ℝ) ^ Module.finrank ℝ E))) * _ := by
      rw [mul_assoc]
    _ ≤ 1 * _ := mul_le_mul' hc le_rfl
    _ = _ := one_mul _

end DifferentialGeometry.Geometry.Metric

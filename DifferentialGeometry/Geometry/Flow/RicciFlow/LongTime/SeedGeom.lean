module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoverCkErr
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Measure.VolumeComparison
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
  DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem seed_geom (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T3Space N] [SigmaCompactSpace N] (gb : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N)
    (U : TopologicalSpace.Opens H.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (U : Set H.Carrier))
    (hinj : Set.InjOn f (U : Set H.Carrier))
    (hlow : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 / 4 : ℝ) * H.metric.inner p w w ≤
        gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w))
    (hup : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) ≤
        3 * H.metric.inner p w w)
    {R a : ℝ} (ha : 0 < a) (haR : a ≤ R / 8)
    (hRU : riemannianBallOf H.metric H.basepoint (2 * R) ⊆ (U : Set H.Carrier)) :
    riemannianBallOf gb (f H.basepoint) a ⊆ f '' riemannianBallOf H.metric H.basepoint (2 * R) ∧
      ENNReal.ofReal (1 / 8) * ballVolume H.metric H.basepoint (a / 2) ≤
        ballVolume gb (f H.basepoint) a ∧
      ∀ y ∈ riemannianBallOf H.metric H.basepoint (2 * R),
        f y ∈ riemannianBallOf gb (f H.basepoint) (4 * R) := by
  have hR : 0 < R := by linarith
  have hR2 : (0 : ℝ) < 2 * R := by linarith
  have : T2Space H.Carrier := inferInstance
  have : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  have : RegularSpace H.Carrier := inferInstance
  have hclo : riemannianClosedBallOf H.metric H.basepoint R ⊆ riemannianBallOf H.metric H.basepoint (2 * R) :=
    fun z hz => lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hR2).mpr (by linarith))
  have hlow' : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 - 3 / 4 : ℝ) * H.metric.inner p w w ≤
        gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) := by
    intro p hp w
    have := hlow p hp w
    norm_num
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hq : H.basepoint ∈ riemannianBallOf H.metric H.basepoint (R / 2) := by
      change riemannianEDistOf H.metric H.basepoint H.basepoint < _
      rw [riemannianEDistOf_self]
      exact (ENNReal.ofReal_pos.mpr (by linarith))
    have hsq : Real.sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcpt : IsCompact (riemannianClosedBallOf H.metric H.basepoint R) :=
      H.complete.closedEBall_isCompact _ _
    have hcov := Geometry.Metric.ball_subset_image_of_metric_lower
      (h := H.metric) (g := gb) (basepoint := H.basepoint) (f := f) U hf hinj
      (δ := 3 / 4) (by norm_num) hlow' hcpt (hclo.trans hRU)
      (q := H.basepoint) (r := R / 2) (A := a) hq (by rw [hsq]; linarith)
    exact hcov.trans (Set.image_mono hclo)
  · have ha2 : riemannianBallOf H.metric H.basepoint (a / 2) ⊆ riemannianBallOf H.metric H.basepoint (2 * R) :=
      riemannianBallOf_mono _ _ (by linarith)
    have hv := volume_lower H gb f U hf hinj hlow (Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (a / 2))
      (ha2.trans hRU)
    refine hv.trans (MeasureTheory.measure_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    have hd := edist_le_two H gb f U hf hinj hlow hup (ha2.trans hRU) hy
    change riemannianEDistOf gb (f H.basepoint) (f y) < ENNReal.ofReal a
    refine lt_of_le_of_lt hd ?_
    have hy' : riemannianEDistOf H.metric H.basepoint y < ENNReal.ofReal (a / 2) := hy
    calc ENNReal.ofReal 2 * riemannianEDistOf H.metric H.basepoint y
        < ENNReal.ofReal 2 * ENNReal.ofReal (a / 2) :=
          (ENNReal.mul_lt_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mpr hy'
      _ = ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  · intro y hy
    have hd := edist_le_two H gb f U hf hinj hlow hup hRU hy
    change riemannianEDistOf gb (f H.basepoint) (f y) < ENNReal.ofReal (4 * R)
    refine lt_of_le_of_lt hd ?_
    have hy' : riemannianEDistOf H.metric H.basepoint y < ENNReal.ofReal (2 * R) := hy
    calc ENNReal.ofReal 2 * riemannianEDistOf H.metric H.basepoint y
        < ENNReal.ofReal 2 * ENNReal.ofReal (2 * R) :=
          (ENNReal.mul_lt_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mpr hy'
      _ = ENNReal.ofReal (4 * R) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring

end DifferentialGeometry.RicciFlow.LongTime

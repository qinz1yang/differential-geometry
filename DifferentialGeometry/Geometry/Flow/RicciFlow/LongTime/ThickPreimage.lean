module

public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalSplitting
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Hyperbolic.OuterThinStatic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedGeom

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Set Manifold TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem window_of_ckErr0 (H H' : FiniteVolumeHyperbolicModel.{u}) (f : H.Carrier → H'.Carrier)
    (p : H.Carrier) (h0 : Geometry.Hyperbolic.ckErr H H'.metric 1 f 0 p < 1 / 8) (w : TangentSpace (𝓡 3) p) :
    (1 / 4 : ℝ) * H.metric.inner p w w ≤
        H'.metric.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) ∧
      H'.metric.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) ≤
        3 * H.metric.inner p w w := by
  have hlo := pullback_inner_ge_of_ckErr H H'.metric 1 f p h0 w
  have hhi := pullback_inner_le_of_ckErr H H'.metric 1 f p h0 w
  have hnn := metric_inner_self_nonneg H.metric p w
  constructor <;> nlinarith

theorem basepoint_preimage (H H' : FiniteVolumeHyperbolicModel.{u})
    (Tr' : HyperbolicTruncation H') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ) (U : Opens H.Carrier) (f : H.Carrier → H'.Carrier),
      16 * (D + 1) ≤ R →
      riemannianBallOf H.metric H.basepoint R ⊆ U →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
      (∀ p ∈ riemannianBallOf H.metric H.basepoint R, Geometry.Hyperbolic.ckErr H H'.metric 1 f 0 p < 1 / 8) →
      ∃ p₀ ∈ riemannianBallOf H.metric H.basepoint (16 * (D + 1)), f p₀ = H'.basepoint := by
  classical
  set V₀ := DifferentialGeometry.Geometry.Measure.ballVolume H.metric H.basepoint (1 / 2) with hV₀
  have : (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric).IsOpenPosMeasure :=
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure H.metric
  have hV₀pos : 0 < V₀ := (Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (1 / 2)).measure_pos _
    ⟨H.basepoint, by
      change riemannianEDistOf H.metric H.basepoint H.basepoint < ENNReal.ofReal (1 / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by norm_num)⟩
  have hV₀top : V₀ ≠ ⊤ :=
    ne_top_of_le_ne_top H.finite_volume.ne (MeasureTheory.measure_mono (subset_univ _))
  have hV₀r : 0 < V₀.toReal := ENNReal.toReal_pos hV₀pos.ne' hV₀top
  set w : ℝ := min 1 ((1 / 8) * V₀.toReal) with hw
  have hw0 : 0 < w := lt_min one_pos (by positivity)
  have hw1 : w ≤ 1 := min_le_left _ _
  obtain ⟨C₀, C₁, hC₀, hC₁, hlog⟩ := log_bound_gen Tr' H'.basepoint (ρ := 1) one_pos
  have hlogw : 0 ≤ Real.log (1 / w) := Real.log_nonneg (by rw [le_div_iff₀ hw0]; linarith)
  refine ⟨C₀ + C₁ * Real.log (1 / w), by positivity, ?_⟩
  intro R U f hR hRU hf hemb hck
  set D := C₀ + C₁ * Real.log (1 / w) with hD
  have hD0 : 0 ≤ D := by positivity
  let U₀ : Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint R, Geometry.Metric.isOpen_riemannianBallOf _ _ _⟩
  have hf₀ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (U₀ : Set H.Carrier) := hf.mono hRU
  have hinj : InjOn f (U₀ : Set H.Carrier) := fun x hx y hy hxy =>
    congrArg Subtype.val (hemb.isEmbedding.injective (a₁ := ⟨x, hRU hx⟩) (a₂ := ⟨y, hRU hy⟩) hxy)
  have hlow : ∀ p ∈ (U₀ : Set H.Carrier), ∀ v : TangentSpace (𝓡 3) p,
      (1 / 4 : ℝ) * H.metric.inner p v v ≤
        H'.metric.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p v) (mfderiv (𝓡 3) (𝓡 3) f p v) :=
    fun p hp v => (window_of_ckErr0 H H' f p (hck p hp) v).1
  have hup : ∀ p ∈ (U₀ : Set H.Carrier), ∀ v : TangentSpace (𝓡 3) p,
      H'.metric.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p v) (mfderiv (𝓡 3) (𝓡 3) f p v) ≤
        3 * H.metric.inner p v v :=
    fun p hp v => (window_of_ckErr0 H H' f p (hck p hp) v).2
  have : LocallyCompactSpace H'.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H'.Carrier
  have : T3Space H'.Carrier := inferInstance
  obtain ⟨-, hvol, -⟩ := seed_geom H H'.metric f U₀ hf₀ hinj hlow hup (R := 8) (a := 1)
    one_pos (by norm_num) (riemannianBallOf_mono _ _ (by linarith))
  have hthick : ENNReal.ofReal w ≤ DifferentialGeometry.Geometry.Measure.ballVolume H'.metric (f H.basepoint) 1 := by
    refine le_trans ?_ hvol
    calc ENNReal.ofReal w ≤ ENNReal.ofReal ((1 / 8) * V₀.toReal) :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (1 / 8) * V₀ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hV₀top]
  have hd := hlog w hw0 hw1 (f H.basepoint) hthick
  obtain ⟨hcov, -, -⟩ := seed_geom H H'.metric f U₀ hf₀ hinj hlow hup (R := 8 * (D + 1))
    (a := D + 1) (by linarith) (by linarith) (riemannianBallOf_mono _ _ (by linarith))
  have hmem : H'.basepoint ∈ riemannianBallOf H'.metric (f H.basepoint) (D + 1) := by
    change riemannianEDistOf H'.metric (f H.basepoint) H'.basepoint < ENNReal.ofReal (D + 1)
    rw [riemannianEDistOf_comm]
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨p₀, hp₀, hfp₀⟩ := hcov hmem
  refine ⟨p₀, ?_, hfp₀⟩
  rwa [show 16 * (D + 1) = 2 * (8 * (D + 1)) by ring]

end DifferentialGeometry.RicciFlow.LongTime

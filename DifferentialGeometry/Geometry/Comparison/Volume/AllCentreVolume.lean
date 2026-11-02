import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci
import DifferentialGeometry.Geometry.Comparison.Volume.Model
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Connected

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompleteSpace M]

theorem all_centre_volume_lower_of_seed
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {K r₀ w R a : ℝ}
    (hK : K ≤ 0) (hr₀ : 0 < r₀) (hw : 0 < w) (hR : r₀ ≤ R)
    (ha : 0 < a) (haR : a ≤ R)
    (hseed : ENNReal.ofReal (w * r₀ ^ Module.finrank ℝ E) ≤ ballVolume g p r₀)
    (hRic : ∀ y ∈ riemannianBallOf g p (3 * R), ∀ v : TangentSpace I y,
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) * g.inner y v v) ≤
        ricciTensor g y v v) :
    ∀ x ∈ riemannianClosedBallOf g p R,
      ENNReal.ofReal (w * r₀ ^ Module.finrank ℝ E *
          modelVolume K (Module.finrank ℝ E) a /
          modelVolume K (Module.finrank ℝ E) (2 * R)) ≤
        ballVolume g x a := by
  intro x hx
  let n : ℕ := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hRpos : 0 < R := hr₀.trans_le hR
  have h2R : 0 < 2 * R := by linarith
  have hseed_subset :
      {y : M | riemannianEDist I p y < ENNReal.ofReal r₀} ⊆
        {y : M | riemannianEDist I x y < ENNReal.ofReal (2 * R)} := by
    intro y hy
    have hy' : riemannianEDistOf g p y < ENNReal.ofReal r₀ := by
      simpa only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist g hEnorm] using hy
    have hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal R := by
      rw [riemannianEDistOf_comm g x p]
      exact hx
    have hxy : riemannianEDistOf g x y < ENNReal.ofReal (2 * R) := by
      calc
        riemannianEDistOf g x y ≤ riemannianEDistOf g x p + riemannianEDistOf g p y :=
          riemannianEDistOf_triangle g x p y
        _ < ENNReal.ofReal R + ENNReal.ofReal r₀ :=
          ENNReal.add_lt_add_of_le_of_lt
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxp) hxp hy'
        _ = ENNReal.ofReal (R + r₀) := (ENNReal.ofReal_add hRpos.le hr₀.le).symm
        _ ≤ ENNReal.ofReal (2 * R) := ENNReal.ofReal_le_ofReal (by linarith)
    simpa only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist g hEnorm] using hxy
  have hric_subset :
      {y : M | riemannianEDist I x y < ENNReal.ofReal (2 * R)} ⊆
        riemannianBallOf g p (3 * R) := by
    intro y hy
    have hy' : riemannianEDistOf g x y < ENNReal.ofReal (2 * R) := by
      simpa only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist g hEnorm] using hy
    have hxp : riemannianEDistOf g p x ≤ ENNReal.ofReal R := hx
    have hpy : riemannianEDistOf g p y < ENNReal.ofReal (3 * R) := by
      calc
        riemannianEDistOf g p y ≤ riemannianEDistOf g p x + riemannianEDistOf g x y :=
          riemannianEDistOf_triangle g p x y
        _ < ENNReal.ofReal R + ENNReal.ofReal (2 * R) :=
          ENNReal.add_lt_add_of_le_of_lt
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxp) hxp hy'
        _ = ENNReal.ofReal (R + 2 * R) := (ENNReal.ofReal_add hRpos.le (by linarith)).symm
        _ = ENNReal.ofReal (3 * R) := by ring_nf
    exact hpy
  have hRicx : ricciBoundedBelowOn g
      {y : M | riemannianEDist I x y < ENNReal.ofReal (2 * R)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) := by
    intro y hy v
    exact hRic y (hric_subset hy) v
  have hcross := localBishopGromov_cross (I := I) g hEnorm x K
    ⟨ENNReal.ofReal (2 * R), ENNReal.ofReal_pos.mpr h2R⟩ hRicx ha
    (R := 2 * R) (by linarith) (by
      rw [bishopGromovRadius_of_nonpos hK])
  have hseed_le : ENNReal.ofReal (w * r₀ ^ n) ≤ ballVolume g x (2 * R) :=
    hseed.trans (measure_mono hseed_subset)
  have hV2 : 0 < modelVolume K n (2 * R) :=
    modelVolume_pos hn h2R ⟨h2R.le, fun hKpos => (not_lt_of_ge hK hKpos).elim⟩
  have hVa : 0 < modelVolume K n a :=
    modelVolume_pos hn ha ⟨ha.le, fun hKpos => (not_lt_of_ge hK hKpos).elim⟩
  have hstep : ENNReal.ofReal (w * r₀ ^ n) * ENNReal.ofReal (modelVolume K n a) ≤
      ENNReal.ofReal (modelVolume K n (2 * R)) * ballVolume g x a := by
    calc
      ENNReal.ofReal (w * r₀ ^ n) * ENNReal.ofReal (modelVolume K n a) ≤
          ballVolume g x (2 * R) * ENNReal.ofReal (modelVolume K n a) := by gcongr
      _ ≤ ENNReal.ofReal (modelVolume K n (2 * R)) * ballVolume g x a := hcross
  have hkey : ENNReal.ofReal ((w * r₀ ^ n) * modelVolume K n a) ≤
      ENNReal.ofReal (modelVolume K n (2 * R)) * ballVolume g x a := by
    calc
      ENNReal.ofReal ((w * r₀ ^ n) * modelVolume K n a) =
          ENNReal.ofReal (w * r₀ ^ n) * ENNReal.ofReal (modelVolume K n a) :=
        ENNReal.ofReal_mul (p := w * r₀ ^ n) (q := modelVolume K n a)
          (mul_nonneg hw.le (pow_nonneg hr₀.le _))
      _ ≤ ENNReal.ofReal (modelVolume K n (2 * R)) * ballVolume g x a := hstep
  have hdiv : ENNReal.ofReal ((w * r₀ ^ n) * modelVolume K n a) /
      ENNReal.ofReal (modelVolume K n (2 * R)) ≤ ballVolume g x a :=
    (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hV2).ne' ENNReal.ofReal_ne_top).mpr
      (by simpa only [mul_comm] using hkey)
  calc
    ENNReal.ofReal (w * r₀ ^ n * modelVolume K n a /
        modelVolume K n (2 * R)) =
        ENNReal.ofReal ((w * r₀ ^ n) * modelVolume K n a) /
          ENNReal.ofReal (modelVolume K n (2 * R)) :=
      ENNReal.ofReal_div_of_pos hV2
    _ ≤ ballVolume g x a := hdiv

end Connected

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

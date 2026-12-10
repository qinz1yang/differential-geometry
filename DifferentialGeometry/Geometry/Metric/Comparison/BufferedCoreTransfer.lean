module

public import DifferentialGeometry.Analysis.InnerProductSpace.BilinearConormalStability
public import DifferentialGeometry.Geometry.Metric.Comparison.BufferedEmbedding
public import DifferentialGeometry.Geometry.Metric.Comparison.BufferedOutwardGradient

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T3Space N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [CompleteSpace M] [T3Space N] in
omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem edist_eq_riemannianEDistOf' (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (x y : M) :
    edist x y = riemannianEDistOf g x y := by
  rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, IsRiemannianManifold.out (I := I)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [CompleteSpace M] in
omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem transverse_core_enclosure (gN : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (j : PartialDiffeomorph I I N M ∞) (n : N) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1 / 10) (hcpt : IsCompact (riemannianClosedBallOf gN n 10))
    (hsrc : riemannianClosedBallOf gN n 10 ⊆ j.source)
    (hlower : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      (1 - lam) ^ 2 * gN.inner z v v ≤
        g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v))
    (hupper : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v) ≤
        (1 + lam) ^ 2 * gN.inner z v v)
    {η : M → ℝ} {e : ℝ} (he : e < 1 / 40) (hclose : ∀ x, |η x - dist (j n) x| < e)
    {DN : Set N} (hDNc : IsClosed DN)
    (hin : riemannianClosedBallOf gN n (1 / 2) ⊆ interior DN)
    (hout : DN ⊆ riemannianBallOf gN n 2) :
    {x | η x ≤ 1 / 8} ⊆ interior ((j : N → M) '' DN) ∧
      (j : N → M) '' DN ⊆ {x | η x < 3} ∧
      ∀ x ∈ frontier DN, 9 / 20 < dist (j n) (j x) ∧ dist (j n) (j x) < 11 / 5 := by
  have hm : 0 < 1 - lam := by linarith
  have hball2 : riemannianBallOf gN n 2 ⊆ riemannianBallOf gN n 10 := riemannianBallOf_mono gN n
    (by norm_num)
  have hd : ∀ x, riemannianEDistOf gN n x < ENNReal.ofReal 10 →
      ENNReal.ofReal (1 - lam) * riemannianEDistOf gN n x ≤ ENNReal.ofReal (dist (j n) (j x)) ∧
      ENNReal.ofReal (dist (j n) (j x)) ≤ ENNReal.ofReal (1 + lam) * riemannianEDistOf gN n x := by
    intro x hx
    rw [← edist_dist, edist_eq_riemannianEDistOf' g hEnorm]
    exact ⟨le_riemannianEDistOf_map_of_buffered gN g j n (by linarith) hcpt hsrc hlower hx,
      riemannianEDistOf_map_le_of_buffered gN g j n (by norm_num) hlam0 hsrc hupper hx⟩
  have hfin : ∀ x, riemannianEDistOf gN n x < ENNReal.ofReal 10 →
      riemannianEDistOf gN n x ≠ ⊤ := fun x hx => ne_top_of_lt hx
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have hq' : dist (j n) q < 3 / 20 := by
      have := abs_lt.mp (hclose q)
      change η q ≤ 1 / 8 at hq
      linarith [this.1]
    have hcov := riemannianBallOf_subset_image_ball_of_buffered gN g j n (by linarith) hcpt hsrc
      hlower
    have hqball : q ∈ riemannianBallOf g (j n) ((1 - lam) * 10) := by
      change riemannianEDistOf g (j n) q < ENNReal.ofReal ((1 - lam) * 10)
      rw [← edist_eq_riemannianEDistOf' g hEnorm, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by linarith)
    obtain ⟨x, hx, rfl⟩ := hcov hqball
    have hlow := (hd x hx).1
    have hxhalf : x ∈ riemannianClosedBallOf gN n (1 / 2) := by
      change riemannianEDistOf gN n x ≤ ENNReal.ofReal (1 / 2)
      have hx' := hfin x hx
      rw [← ENNReal.ofReal_toReal hx'] at hlow ⊢
      rw [← ENNReal.ofReal_mul hm.le] at hlow
      have h1 := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hlow
      apply ENNReal.ofReal_le_ofReal
      have h2 : (1 - lam) * (riemannianEDistOf gN n x).toReal < 3 / 20 := lt_of_le_of_lt h1 hq'
      by_contra hc
      push Not at hc
      nlinarith
    have hopen : IsOpen ((j : N → M) '' interior DN) :=
      j.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
        (fun y hy => hsrc ((riemannianClosedBallOf_mono gN n (by norm_num : (2 : ℝ) ≤ 10))
          (by
            have h := hout (interior_subset hy)
            change riemannianEDistOf gN n y < _ at h
            change riemannianEDistOf gN n y ≤ _
            exact h.le)))
    exact interior_maximal (image_mono interior_subset) hopen ⟨x, hin hxhalf, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx2 := hout hx
    have hx10 := hball2 hx2
    have hup := (hd x hx10).2
    have hx' := hfin x hx10
    rw [← ENNReal.ofReal_toReal hx', ← ENNReal.ofReal_mul (by linarith)] at hup
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by
      have := ENNReal.toReal_nonneg (a := riemannianEDistOf gN n x); nlinarith)).mp hup
    have h2 : (riemannianEDistOf gN n x).toReal < 2 := by
      have := (ENNReal.toReal_lt_toReal hx' ENNReal.ofReal_ne_top).mpr hx2
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    have h3 := abs_lt.mp (hclose (j x))
    change η (j x) < 3
    have h0 := ENNReal.toReal_nonneg (a := riemannianEDistOf gN n x)
    nlinarith
  · intro x hx
    have hxD : x ∈ DN := hDNc.frontier_subset hx
    have hx2 := hout hxD
    have hx10 := hball2 hx2
    have hx' := hfin x hx10
    have hgt : 1 / 2 < (riemannianEDistOf gN n x).toReal := by
      by_contra hc
      push Not at hc
      have hxin : x ∈ riemannianClosedBallOf gN n (1 / 2) := by
        change riemannianEDistOf gN n x ≤ ENNReal.ofReal (1 / 2)
        rw [← ENNReal.ofReal_toReal hx']
        exact ENNReal.ofReal_le_ofReal hc
      exact hx.2 (hin hxin)
    have hlt : (riemannianEDistOf gN n x).toReal < 2 := by
      have := (ENNReal.toReal_lt_toReal hx' ENNReal.ofReal_ne_top).mpr hx2
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    obtain ⟨hlow, hup⟩ := hd x hx10
    rw [← ENNReal.ofReal_toReal hx', ← ENNReal.ofReal_mul hm.le] at hlow
    rw [← ENNReal.ofReal_toReal hx', ← ENNReal.ofReal_mul (by linarith)] at hup
    have h1 := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hlow
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by nlinarith)).mp hup
    constructor <;> nlinarith


end DifferentialGeometry.Geometry.Metric.Comparison

namespace DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator

theorem eventual_transfer_constants {G Hq m : ℝ} (hG : 0 ≤ G) (hm : 0 < m)
    (hlow : (1 - 1 / 10) * G ≤ Hq) (hup : Hq ≤ (1 + 1 / 10) * G) :
    (1 - 1 / 16) ^ 2 * G ≤ Hq ∧ Hq ≤ (1 + 1 / 16) ^ 2 * G ∧
      m / 4 < (1 - 1 / 10) / (1 + 1 / 10) * m := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T3Space N]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [∀ i, IsRiemannianManifold I (M i)]
  [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

omit [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)] in
theorem eventually_transverse_core (gN : SmoothRiemannianMetric I N)
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hEnorm : ∀ i, IsMetricNorm (I := I) (g i))
    (j : ∀ i, PartialDiffeomorph I I N (M i) ∞) (n : N)
    (hcpt : IsCompact (riemannianClosedBallOf gN n 10))
    (hsrc : ∀ i, riemannianClosedBallOf gN n 10 ⊆ (j i).source)
    {εs : ℕ → ℝ} (hεs : Tendsto εs atTop (𝓝 0))
    (hconv : ∀ i, ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      |(g i).inner (j i z) (mfderiv I I (j i : N → M i) z v) (mfderiv I I (j i : N → M i) z v) -
        gN.inner z v v| ≤ εs i * gN.inner z v v)
    {η : ∀ i, M i → ℝ} {e : ℝ} (he : e < 1 / 40)
    (hclose : ∀ i x, |η i x - dist (j i n) x| < e)
    {DN : Set N} (hDNc : IsClosed DN)
    (hηd : ∀ i, ∀ x ∈ frontier DN, MDifferentiableAt I 𝓘(ℝ, ℝ) (η i) (j i x))
    (hin : riemannianClosedBallOf gN n (1 / 2) ⊆ interior DN)
    (hout : DN ⊆ riemannianBallOf gN n 2)
    {U : Set N} (hU : IsOpen U) (hfrU : frontier DN ⊆ U) {v : N → ℝ}
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v U) (hdef : DN ∩ U = {z | v z ≤ 0} ∩ U) {m : ℝ}
    (hm : 0 < m)
    (hmv : ∀ x ∈ frontier DN,
      m ≤ √(gN.inner x (gradientFun (I := I) gN v x) (gradientFun (I := I) gN v x)))
    (hdiff : ∀ᶠ i in atTop, ∀ x ∈ frontier DN, ∀ w : TangentSpace I x,
      |mvfderiv (I := I) (fun z => η i (j i z)) x w - mvfderiv (I := I) v x w| ≤
        m / 4 * √(gN.inner x w w)) :
    ∀ᶠ i in atTop,
      ({x | η i x ≤ 1 / 8} ⊆ interior ((j i : N → M i) '' DN) ∧
        (j i : N → M i) '' DN ⊆ {x | η i x < 3} ∧
        ∀ x ∈ frontier DN, 9 / 20 < dist (j i n) (j i x) ∧ dist (j i n) (j i x) < 11 / 5) ∧
      ∀ x ∈ frontier DN, ∃ U' : Set (M i), IsOpen U' ∧ j i x ∈ U' ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => v ((j i).symm y)) U' ∧
        ((j i : N → M i) '' DN) ∩ U' = {y | v ((j i).symm y) ≤ 0} ∩ U' ∧
        0 < mvfderiv (I := I) (fun y => v ((j i).symm y)) (j i x)
          (gradientFun (I := I) (g i) (η i) (j i x)) := by
  have hDN10 : DN ⊆ riemannianClosedBallOf gN n 10 := fun z hz => by
    have h := hout hz
    change riemannianEDistOf gN n z < _ at h
    change riemannianEDistOf gN n z ≤ _
    exact h.le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hfr10 : ∀ x ∈ frontier DN, x ∈ riemannianClosedBallOf gN n 10 := fun x hx =>
    hDN10 (hDNc.frontier_subset hx)
  filter_upwards [hεs.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)), hdiff]
    with i hi hdi
  have hb : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ w : TangentSpace I z,
      (1 - 1 / 10) * gN.inner z w w ≤
        (g i).inner (j i z) (mfderiv I I (j i : N → M i) z w) (mfderiv I I (j i : N → M i) z w) ∧
      (g i).inner (j i z) (mfderiv I I (j i : N → M i) z w) (mfderiv I I (j i : N → M i) z w) ≤
        (1 + 1 / 10) * gN.inner z w w := by
    intro z hz w
    have h := abs_le.mp (hconv i z hz w)
    have hG := metric_inner_self_nonneg gN z w
    have : εs i * gN.inner z w w ≤ 1 / 10 * gN.inner z w w := mul_le_mul_of_nonneg_right hi hG
    constructor <;> linarith [h.1, h.2]
  have hconst : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ w : TangentSpace I z,
      (1 - 1 / 16) ^ 2 * gN.inner z w w ≤
        (g i).inner (j i z) (mfderiv I I (j i : N → M i) z w) (mfderiv I I (j i : N → M i) z w) ∧
      (g i).inner (j i z) (mfderiv I I (j i : N → M i) z w) (mfderiv I I (j i : N → M i) z w) ≤
        (1 + 1 / 16) ^ 2 * gN.inner z w w := fun z hz w =>
    let h := eventual_transfer_constants (metric_inner_self_nonneg gN z w) hm (hb z hz w).1
      (hb z hz w).2
    ⟨h.1, h.2.1⟩
  refine ⟨transverse_core_enclosure gN (g i) (hEnorm i) (j i) n (by norm_num) (by norm_num) hcpt
    (hsrc i) (fun z hz w => (hconst z hz w).1) (fun z hz w => (hconst z hz w).2) he
    (hclose i) hDNc hin hout, fun x hx => ?_⟩
  exact DifferentialGeometry.Geometry.Metric.Comparison.transverse_core_outward gN (g i) (j i) (hDN10.trans (hsrc i)) (hsrc i (hfr10 x hx)) hU
    (hfrU hx) hv hdef (hηd i x hx) (by norm_num) (by norm_num)
    (fun w => (hb x (hfr10 x hx) w).1) (fun w => (hb x (hfr10 x hx) w).2) hm (hmv x hx)
    (hdi x hx) (by norm_num; linarith)

end DifferentialGeometry.Geometry.Metric.Comparison

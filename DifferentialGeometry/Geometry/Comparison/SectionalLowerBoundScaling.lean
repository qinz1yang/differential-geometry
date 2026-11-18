module

public import DifferentialGeometry.Analysis.Asymptotics.CurvatureScale
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem SectionalBoundedBelowAt.scaleMetric
    {g : SmoothRiemannianMetric I M} {Ksec : ℝ} {x : M}
    (hsec : SectionalBoundedBelowAt g x Ksec) (c : ℝ) (hc : 0 < c) :
    SectionalBoundedBelowAt (DifferentialGeometry.scaleMetric c hc g) x (Ksec / c) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  intro v w
  have h := hsec v w
  simp only [scaleMetric_inner, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale (I := I) c hc g x v w w v]
  have hLHS :
      Ksec / c * (c * g.inner x v v * (c * g.inner x w w) - (c * g.inner x v w) ^ 2) =
        c * (Ksec * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) := by
    field_simp [hc.ne']
  rw [hLHS]
  exact mul_le_mul_of_nonneg_left h hc.le

theorem exists_curvature_scale_along_of_eventual {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace E3 (X i)] [∀ i, IsManifold I3 ∞ (X i)]
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧ ∀ k, ∀ y ∈ Metric.ball (p (φ k)) (Hb k),
      SectionalBoundedBelowAt (g (φ k)) y (-((Hb k)⁻¹ ^ 2)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsec
  set L' : ℕ → ℝ := fun i => if N₀ ≤ i then L i else 0 with hL'def
  have hL' : Tendsto L' atTop atTop :=
    hL.congr' (eventually_atTop.mpr ⟨N₀, fun i hi => by simp [hL'def, hi]⟩)
  have hsec' : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L' i),
      SectionalBoundedBelowAt (g i) y (-η i) := by
    intro i y hy
    by_cases hi : N₀ ≤ i
    · have hy' : y ∈ riemannianBallOf (g i) (p i) (L i) := by
        have h : L' i = L i := by simp [hL'def, hi]
        rw [← h]
        exact hy
      exact hN₀ i hi y hy'
    · exfalso
      have h : L' i = 0 := by simp [hL'def, hi]
      have hy' : riemannianEDistOf (g i) (p i) y < ENNReal.ofReal (L' i) := hy
      rw [h, ENNReal.ofReal_zero] at hy'
      exact ENNReal.not_lt_zero hy'
  have hηmax : Tendsto (fun i => max (η i) 0) atTop (𝓝 0) := by
    simpa only [max_self] using hη.max (tendsto_const_nhds (x := (0 : ℝ)))
  obtain ⟨Hs, hHs, hHL, hHε⟩ :=
    DifferentialGeometry.Analysis.exists_tendsto_atTop_le_and_inv_sq_le
      (l := atTop) hL' (fun i => le_max_right (η i) 0) hηmax
  refine ⟨fun k => Hs (φ k), hHs.comp hφ.tendsto_atTop, fun k y hy => ?_⟩
  have hy' : y ∈ riemannianBallOf (g (φ k)) (p (φ k)) (Hs (φ k)) := by
    change riemannianEDistOf (g (φ k)) (p (φ k)) y < ENNReal.ofReal (Hs (φ k))
    rw [hmetric]
    have hd : dist (p (φ k)) y < Hs (φ k) := by rw [dist_comm]; exact mem_ball.mp hy
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hd)).mpr hd
  have hyL : y ∈ riemannianBallOf (g (φ k)) (p (φ k)) (L' (φ k)) :=
    riemannianBallOf_mono (g (φ k)) (p (φ k)) (hHL (φ k)) hy'
  by_cases hpos : 0 < Hs (φ k)
  · have hKle : -((Hs (φ k))⁻¹ ^ 2) ≤ -η (φ k) := by
      rw [inv_pow]
      have h1 : max (η (φ k)) 0 ≤ (Hs (φ k) ^ 2)⁻¹ := hHε (φ k) hpos
      exact (neg_le_neg h1).trans (neg_le_neg (le_max_left _ _))
    exact (hsec' (φ k) y hyL).mono hKle
  · exfalso
    have hlt : riemannianEDistOf (g (φ k)) (p (φ k)) y < ENNReal.ofReal (Hs (φ k)) := hy'
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hpos)] at hlt
    exact ENNReal.not_lt_zero hlt

end DifferentialGeometry.Geometry.Riemannian

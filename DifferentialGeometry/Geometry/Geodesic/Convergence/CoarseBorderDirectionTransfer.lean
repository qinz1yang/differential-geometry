module

public import DifferentialGeometry.Geometry.Metric.InnerProductPositivity
public import DifferentialGeometry.Geometry.Metric.Approximation.CoarseBorderNearestDirections
public import DifferentialGeometry.Geometry.Metric.L2ProductVerticalSegment
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.RiemannianHinge
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothDirections
public import DifferentialGeometry.Geometry.Geodesic.Convergence.FiniteBundleReadings
public import DifferentialGeometry.Geometry.Geodesic.Convergence.FiniteMinimizingLimit
public import DifferentialGeometry.Geometry.Metric.Approximation.HeightConvergence
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Geodesic.Convergence

open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Metric.Approximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section Metric

variable {W : Type*} [MetricSpace W]

theorem dist_snd_le_of_withLp (f g : WithLp 2 (ℝ × W)) : dist f.snd g.snd ≤ dist f g := by
  rw [dist_withLp_two_prod]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist f.fst g.fst)])

theorem dist_fst_le_of_withLp (f g : WithLp 2 (ℝ × W)) : dist f.fst g.fst ≤ dist f g := by
  rw [dist_withLp_two_prod]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist f.snd g.snd)])

variable {N : Type*} [MetricSpace N]

theorem infDist_axis_eq (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (z₀ : W) (x : N) :
    infDist x (Φ ⁻¹' {z | z.snd = z₀}) = dist (Φ x).snd z₀ := by
  set o : N := Φ.symm (WithLp.toLp 2 ((Φ x).fst, z₀)) with ho
  have hoS : o ∈ Φ ⁻¹' {z | z.snd = z₀} := by
    simp only [mem_preimage, mem_ofPred_eq, ho, Φ.apply_symm_apply, WithLp.toLp_snd]
  have hxo : dist x o = dist (Φ x).snd z₀ := by
    have hΦx : Φ x = WithLp.toLp 2 ((Φ x).fst, (Φ x).snd) := rfl
    rw [ho, ← Φ.dist_eq, Φ.apply_symm_apply, hΦx, dist_withLp_two_prod]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact Real.sqrt_sq dist_nonneg
  refine le_antisymm (hxo ▸ infDist_le_dist_of_mem hoS) ?_
  refine (le_infDist ⟨o, hoS⟩).mpr fun P hP => ?_
  have h := dist_snd_le_of_withLp (Φ x) (Φ P)
  rw [Φ.dist_eq] at h
  have hP' : (Φ P).snd = z₀ := hP
  rwa [hP'] at h

theorem lipschitzWith_axisDist (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (z₀ : W) :
    LipschitzWith 1 (fun x : N => dist (Φ x).snd z₀) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h := dist_snd_le_of_withLp (Φ x) (Φ y)
  rw [Φ.dist_eq] at h
  exact (abs_dist_sub_le _ _ _).trans h

theorem lipschitzWith_heightCoord (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) :
    LipschitzWith 1 (fun x : N => (Φ x).fst) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  have h := dist_fst_le_of_withLp (Φ x) (Φ y)
  rwa [Φ.dist_eq] at h

theorem dist_le_abs_fst_add_axisDist (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {q : N} {z₀ : W}
    (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀)) (x : N) :
    dist x q ≤ |(Φ x).fst| + dist (Φ x).snd z₀ := by
  rw [← Φ.dist_eq, hΦq, dist_withLp_two_prod]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sub_zero]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs (Φ x).fst, mul_nonneg (abs_nonneg (Φ x).fst) (dist_nonneg (x := (Φ x).snd) (y := z₀))]

theorem isClosed_axis (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (z₀ : W) :
    IsClosed (Φ ⁻¹' {z | z.snd = z₀}) := by
  have hS' : Φ ⁻¹' {z | z.snd = z₀} = {x : N | dist (Φ x).snd z₀ = 0} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, dist_eq_zero]
  rw [hS']
  exact isClosed_eq (lipschitzWith_axisDist Φ z₀).continuous continuous_const

end Metric

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

theorem inner_add_self_eq_finite {n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _)) (x : N)
    (a b : TangentSpace I x) :
    G.inner x (a + b) (a + b) = G.inner x a a + 2 * G.inner x a b + G.inner x b b := by
  simp only [map_add, add_apply]
  rw [G.symm x b a]
  ring

theorem inner_sub_self_eq_finite {n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _)) (x : N)
    (a b : TangentSpace I x) :
    G.inner x (a - b) (a - b) = G.inner x a a - 2 * G.inner x a b + G.inner x b b := by
  simp only [map_sub, sub_apply]
  rw [G.symm x b a]
  ring

theorem abs_inner_le_one_of_unit_finite {n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _)) (x : N)
    {a b : TangentSpace I x} (ha : G.inner x a a = 1) (hb : G.inner x b b = 1) :
    |G.inner x a b| ≤ 1 := by
  have h1 := DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg G x (a + b)
  have h2 := DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg G x (a - b)
  rw [inner_add_self_eq_finite] at h1
  rw [inner_sub_self_eq_finite] at h2
  rw [abs_le]
  constructor <;> linarith

end Algebra

section Source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M' : Type*} [MetricSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] [CompleteSpace M']

section Bundle

variable [RiemannianBundle (fun z : M' => TangentSpace I z)] [IsRiemannianManifold I M']
  [IsContinuousRiemannianBundle E (fun z : M' => TangentSpace I z)]

private theorem one_add_inner_le_of_finite_nearest_direction_aux (g : SmoothRiemannianMetric I M')
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    {p x y : M'} {A : Set M'} {k R : ℝ} (hk : 0 < k)
    (hsec : ∀ z ∈ ball p R, Comparison.SectionalBoundedBelowAt g z (-k ^ 2))
    (ha : 0 < infDist x A) (hℓ : 0 < dist x y)
    (hR : dist x p + 2 * infDist x A + dist x y < R)
    {v w : TangentSpace I x}
    (hv : v ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g A x)
    (hw : w ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g {y} x) :
    1 + g.inner x v w ≤ Real.cosh (k * (infDist x A + dist x y)) *
      (infDist x A + dist x y - infDist y A) * (infDist x A + dist x y) /
        (infDist x A * dist x y) := by
  have : ProperSpace M' := Manifold.properSpace_of_isRiemannianManifold I
  have hv' : v ∈ DifferentialGeometry.Geometry.Comparison.Soul.minimizingDirectionsTo g hEnorm A x := by
    rw [ContMDiffRiemannianMetric.minimizingDirectionsTo_eq_setOf_expMap g hEnorm A x]
    exact hv
  have hw' : w ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm y x := by
    refine (ContMDiffRiemannianMetric.mem_inwardMinimizingDirections_iff_expMap hEnorm).mpr
      ⟨hw.1, ?_⟩
    have h := hw.2
    rwa [infDist_singleton, mem_singleton_iff, dist_comm] at h
  exact Comparison.Hinge.one_add_inner_le_of_nearest_direction g hEnorm hk hsec ha hℓ hR hv'.1 hv'.2 hw'.1
    (by rw [dist_comm]; exact hw'.2)

end Bundle

theorem exists_mem_finiteMinimizingDirectionsTo_singleton_of_riemannianEDistOf
    (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b : M', riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (x y : M') :
    ∃ w : TangentSpace I x, w ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g {y} x := by
  let hRB : RiemannianBundle (fun z : M' => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have hRM : IsRiemannianManifold I M' := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  exact (@ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo_nonempty_isCompact _ _ _ _ _ _ _ _
    _ _ _ _ _ hRB hRM ⊤ _ g le_top (TensorInner.Tangent.isMetricNorm_of_riemannianBundle g) _ isClosed_singleton
    (singleton_nonempty y) x).1

theorem one_add_inner_le_of_finite_nearest_direction (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b : M', riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {p x y : M'} {A : Set M'} {k R : ℝ} (hk : 0 < k)
    (hsec : ∀ z ∈ ball p R, Comparison.SectionalBoundedBelowAt g z (-k ^ 2))
    (ha : 0 < infDist x A) (hℓ : 0 < dist x y)
    (hR : dist x p + 2 * infDist x A + dist x y < R)
    {v w : TangentSpace I x}
    (hv : v ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g A x)
    (hw : w ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g {y} x) :
    1 + g.inner x v w ≤ Real.cosh (k * (infDist x A + dist x y)) *
      (infDist x A + dist x y - infDist y A) * (infDist x A + dist x y) /
        (infDist x A * dist x y) := by
  let hRB : RiemannianBundle (fun z : M' => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have hRM : IsRiemannianManifold I M' := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have hcont : IsContinuousRiemannianBundle E (fun z : M' => TangentSpace I z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact @one_add_inner_le_of_finite_nearest_direction_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRB hRM hcont
    g (TensorInner.Tangent.isMetricNorm_of_riemannianBundle g) _ _ _ _ _ _ hk hsec ha hℓ hR _ _ hv hw

theorem inner_add_le_of_coarseBorder_outward (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b : M', riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {p x y : M'} {A : Set M'} {Δ τ k : ℝ} (hΔ : 0 < Δ) (hτ : 0 ≤ τ) (hτs : τ < 1 / 400)
    (hk : 0 < k) (hkΔ : k * Δ ≤ 1 / 100)
    (hsec : ∀ z ∈ ball p (1000 * Δ), Comparison.SectionalBoundedBelowAt g z (-k ^ 2))
    (hxp : dist x p < 18 * Δ) (halo : 62 / 25 * Δ ≤ infDist x A) (haup : infDist x A ≤ 7 * Δ)
    (hy1 : |dist x y - infDist x A| ≤ 4 * (τ * Δ))
    (hy2 : |infDist y A - 2 * infDist x A| ≤ 7 * (τ * Δ))
    {v w : TangentSpace I x}
    (hv : v ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g A x)
    (hw : w ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g {y} x) :
    g.inner x (v + w) (v + w) ≤ 49 * τ := by
  set a := infDist x A with ha_def
  set ℓ := dist x y with hℓ_def
  have h1 := abs_le.mp hy1
  have h5 := abs_le.mp hy2
  have hτΔ0 : 0 ≤ τ * Δ := by positivity
  have hτΔs : τ * Δ ≤ Δ / 400 := by nlinarith
  have ha24 : 12 / 5 * Δ ≤ a := by linarith
  have hℓ24 : 12 / 5 * Δ ≤ ℓ := by linarith
  have hℓup : ℓ ≤ 8 * Δ := by linarith
  have ha0 : 0 < a := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hexc : a + ℓ - infDist y A ≤ 11 * (τ * Δ) := by linarith
  have hexc0 : 0 ≤ a + ℓ - infDist y A := by
    have h6 := infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
    rw [dist_comm] at h6
    linarith
  have hR : dist x p + 2 * a + ℓ < 1000 * Δ := by linarith
  have hhinge := one_add_inner_le_of_finite_nearest_direction g hmetric hk hsec ha0 hℓ0 hR hv hw
  have hkt0 : 0 ≤ k * (a + ℓ) := by positivity
  have hkt : k * (a + ℓ) ≤ 1 := by
    have : k * (a + ℓ) ≤ k * (15 * Δ) := mul_le_mul_of_nonneg_left (by linarith) hk.le
    linarith
  have hcosh : Real.cosh (k * (a + ℓ)) ≤ 2 := by
    have h7 := Real.cosh_sub_one_le_sq hkt0 hkt
    nlinarith
  have hcosh0 : 0 ≤ Real.cosh (k * (a + ℓ)) := (Real.cosh_pos _).le
  have hQ : (a + ℓ) / (a * ℓ) ≤ 5 / (6 * Δ) := by
    rw [div_le_div_iff₀ (mul_pos ha0 hℓ0) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha24) (sub_nonneg.mpr hℓ24)]
  have hQ0 : 0 ≤ (a + ℓ) / (a * ℓ) := by positivity
  have hprod : Real.cosh (k * (a + ℓ)) * (a + ℓ - infDist y A) * (a + ℓ) / (a * ℓ) ≤
      2 * (11 * (τ * Δ)) * (5 / (6 * Δ)) := by
    rw [mul_div_assoc]
    exact mul_le_mul (mul_le_mul hcosh hexc hexc0 (by norm_num)) hQ hQ0 (by positivity)
  have hval : 2 * (11 * (τ * Δ)) * (5 / (6 * Δ)) = 55 / 3 * τ := by
    field_simp
    ring
  rw [inner_add_self_eq_finite g x v w, hv.1, hw.1]
  linarith

end Source

section Row

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]
  [ProperSpace N] [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]

theorem inner_add_le_of_axis_hinge [CompleteSpace N] {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hGsec : ∀ (y : N) (w₁ w₂ : TangentSpace I y), 0 ≤ G.sectionalCurvature y w₁ w₂)
    {W : Type*} [MetricSpace W] (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (z₀ : W) {x y : N}
    {v w : TangentSpace I x}
    (hv : v ∈ G.finiteMinimizingDirectionsTo (Φ ⁻¹' {z | z.snd = z₀}) x)
    (hw : w ∈ G.finiteMinimizingDirectionsTo {y} x) {Δ s : ℝ} (hΔ : 0 < Δ) (hs : 0 ≤ s)
    (hrx : 12 / 5 * Δ ≤ dist (Φ x).snd z₀) (hℓ : 12 / 5 * Δ ≤ dist x y)
    (hδ : dist (Φ x).snd z₀ + dist x y - dist (Φ y).snd z₀ ≤ 23 * s * Δ) :
    G.inner x (v + w) (v + w) ≤ 49 * s := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  set r0 := dist (Φ x).snd z₀ with hr0def
  set ℓ0 := dist x y with hℓ0def
  have hinf : infDist x (Φ ⁻¹' {z | z.snd = z₀}) = r0 := infDist_axis_eq Φ z₀ x
  have hP := hv.2
  rw [hinf] at hP
  set P := G.expMap (⟨x, r0 • v⟩ : TangentBundle I N) with hPdef
  have hr0p : 0 < r0 := by linarith
  have hℓ0p : 0 < ℓ0 := by linarith
  have hxP : dist x P = r0 := by
    refine le_antisymm ?_ (hinf ▸ infDist_le_dist_of_mem hP)
    have h := G.dist_expMap_smul_le_of_completeSpace hr1 hGnorm v 0 r0
    rw [zero_smul, G.expMap_zero hr1 x, hv.1, Real.sqrt_one, one_mul, sub_zero,
      abs_of_pos hr0p] at h
    exact h
  have hend : G.expMap (⟨x, ℓ0 • w⟩ : TangentBundle I N) = y := by
    have h := hw.2
    rwa [infDist_singleton, mem_singleton_iff] at h
  have hminB : dist x (G.expMap (⟨x, ℓ0 • w⟩ : TangentBundle I N)) = ℓ0 := by rw [hend]
  have hhinge : comparisonAngle r0 ℓ0 (dist P y) ≤ Real.arccos (G.inner x v w) := by
    have h := DifferentialGeometry.Geometry.Comparison.FiniteMetric.comparisonAngle_le_arccos_inner_finite
      G hr1 hGnorm x v w hr0p hℓ0p hv.1 hw.1 hxP hminB hGsec
    convert h using 3
    · rfl
    · exact hend.symm
  set D := dist P y with hD
  have hD1 : D ≤ r0 + ℓ0 := by
    have := dist_triangle P x y
    rw [dist_comm P x] at this
    linarith
  have hD2 : |r0 - ℓ0| ≤ D := by
    rw [abs_le]
    constructor
    · have := dist_triangle x P y
      linarith
    · have := dist_triangle x y P
      rw [dist_comm y P] at this
      linarith
  have hDr : dist (Φ y).snd z₀ ≤ D := by
    have h := dist_snd_le_of_withLp (Φ P) (Φ y)
    rw [Φ.dist_eq] at h
    have hPz : (Φ P).snd = z₀ := hP
    rw [hPz, dist_comm] at h
    exact h
  have hcc := comparison_cosine_mem_Icc hr0p hℓ0p hD2 hD1
  have hGvw := abs_le.mp (abs_inner_le_one_of_unit_finite G x hv.1 hw.1)
  have hcos : G.inner x v w ≤ (r0 ^ 2 + ℓ0 ^ 2 - D ^ 2) / (2 * r0 * ℓ0) := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (comparisonAngle_mem_Icc _ _ _).1
      (Real.arccos_le_pi _) hhinge
    rw [Real.cos_arccos hGvw.1 hGvw.2, comparisonAngle, Real.cos_arccos hcc.1 hcc.2] at h1
    exact h1
  rw [le_div_iff₀ (by positivity)] at hcos
  have hδ' : r0 + ℓ0 - D ≤ 23 * s * Δ := by linarith
  have hD0 : 0 ≤ D := dist_nonneg
  have hprod : (r0 + ℓ0 - D) * (r0 + ℓ0 + D) ≤ (23 * s * Δ) * (2 * (r0 + ℓ0)) :=
    mul_le_mul hδ' (by linarith) (by linarith) (by positivity)
  have h1 : r0 * ℓ0 * (1 + G.inner x v w) ≤ 23 * s * Δ * (r0 + ℓ0) := by nlinarith
  have h2 : 6 * Δ * (r0 + ℓ0) ≤ 5 * (r0 * ℓ0) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrx) (sub_nonneg.mpr hℓ)]
  have h3 : (r0 * ℓ0) * (6 * (1 + G.inner x v w)) ≤ (r0 * ℓ0) * (115 * s) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 23 * s)]
  have h4 : 6 * (1 + G.inner x v w) ≤ 115 * s := le_of_mul_le_mul_left h3 (by positivity)
  rw [inner_add_self_eq_finite G x v w, hv.1, hw.1]
  linarith

theorem eventually_inverse_nearest_directions_close_radial [∀ i, CompleteSpace (M i)]
    [CompleteSpace N] {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hGsec : ∀ (y : N) (w₁ w₂ : TangentSpace I y), 0 ≤ G.sectionalCurvature y w₁ w₂)
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {K : ℕ} (hK : 2 ≤ K) (q : N) (j : ∀ i, PartialDiffeomorph I I N (M i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M i) '' ball q b)
    {W : Type*} [MetricSpace W] (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {z₀ : W}
    (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀))
    {Δ τ k h : ℝ} (hΔ : 0 < Δ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hk : 0 < k) (hkΔ : k * Δ ≤ 1 / 100)
    (hh : 0 < h) (hh1 : h < 1 / 100)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (A : ∀ i, Set (M i))
    (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hQcover : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball (j i q) (200 * Δ), dist (Q i x) z ≤ τ * Δ)
    (hpA : ∀ i, j i q ∈ A i)
    (hborder : ∀ i, ∀ a ∈ A i ∩ ball (j i q) (190 * Δ), (Q i a).snd ≤ τ * Δ)
    (hbordercover : ∀ i, ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A i ∩ ball (j i q) (190 * Δ), dist (Q i a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hsec : ∀ i, letI : RiemannianBundle (fun x : M i => TangentSpace I x) :=
        ⟨(g i).toRiemannianMetric⟩
      ∀ z ∈ ball (j i q) (1000 * Δ), DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelowAt
        (g i) z (-k ^ 2))
    (hhgt : ∀ h' : ℝ, h < h' → ∀ᶠ i in atTop, ∀ x ∈ ball q (100 * Δ),
      |(Q i (j i x)).snd - dist (Φ x).snd z₀| ≤ h' * Δ) :
    ∀ c : ℝ, 40 * Real.sqrt (h + τ) < c → ∀ᶠ i in atTop, ∀ x : N,
      |(Φ x).fst| ≤ 10 * Δ → 5 / 2 * Δ ≤ dist (Φ x).snd z₀ → dist (Φ x).snd z₀ ≤ 13 / 2 * Δ →
      ∀ vi ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g i) (A i) (j i x),
      ∀ v ∈ G.finiteMinimizingDirectionsTo (Φ ⁻¹' {z | z.snd = z₀}) x,
        let u : TangentSpace I x := mfderiv I I ((j i).symm : M i → N) (j i x) vi
        G.inner x (u - v) (u - v) ≤ c ^ 2 := by
  intro c hc
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hK1 : 1 ≤ K := one_le_two.trans hK
  have hhτ : 0 < h + τ := add_pos_of_pos_of_nonneg hh hτ
  set S : Set N := Φ ⁻¹' {z | z.snd = z₀} with hSdef
  have hrrc : Continuous (fun x : N => dist (Φ x).snd z₀) := (lipschitzWith_axisDist Φ z₀).continuous
  have hSc : IsClosed S := isClosed_axis Φ z₀
  set h' : ℝ := 2 * h + τ with hh'
  have hhh' : h < h' := by rw [hh']; linarith only [hh, hτ]
  have hF : ∀ᶠ i in atTop, closedBall q (17 * Δ) ⊆ (j i).source ∧
      (∀ x ∈ ball q (18 * Δ), ∀ y ∈ ball q (18 * Δ), |dist (j i x) (j i y) - dist x y| < Δ) ∧
      (∀ x ∈ ball q (100 * Δ), |(Q i (j i x)).snd - dist (Φ x).snd z₀| ≤ h' * Δ) ∧
      ball (j i q) (70 * Δ) ⊆ (j i : N → M i) '' ball q (71 * Δ) :=
    (hexh _ (isCompact_closedBall q _)).and ((hdist (18 * Δ) Δ hΔ).and ((hhgt h' hhh').and
      (hcover (70 * Δ) (71 * Δ) (mul_pos (by norm_num) hΔ)
        (mul_lt_mul_of_pos_right (by norm_num) hΔ))))
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨ψ, hψ, hψbad⟩ := Filter.extraction_of_frequently_atTop (hbad.and_eventually hF)
  have hψt := hψ.tendsto_atTop
  choose hneg hfact using hψbad
  simp only [not_forall, not_le, exists_prop] at hneg
  choose x hxt hxr1 hxr2 vi hvi v hv hbadk using hneg
  have hq18 : q ∈ ball q (18 * Δ) := mem_ball_self (mul_pos (by norm_num) hΔ)
  have hxq : ∀ k, x k ∈ closedBall q (17 * Δ) := fun k => by
    rw [mem_closedBall]
    have := dist_le_abs_fst_add_axisDist Φ hΦq (x k)
    linarith only [this, hxt k, hxr2 k, hΔ]
  have hx18 : ∀ k, x k ∈ ball q (18 * Δ) := fun k =>
    mem_ball.mpr ((mem_closedBall.mp (hxq k)).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) hΔ))
  have hx100 : ∀ k, x k ∈ ball q (100 * Δ) := fun k =>
    _root_.Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) hΔ.le) (hx18 k)
  have hxsrc : ∀ k, x k ∈ (j (ψ k)).source := fun k => (hfact k).1 (hxq k)
  have hjx : ∀ k, dist (j (ψ k) (x k)) (j (ψ k) q) < 18 * Δ := fun k => by
    have h1 := (abs_lt.mp ((hfact k).2.1 (x k) (hx18 k) q hq18)).2
    have h2 := hxq k
    rw [mem_closedBall] at h2
    linarith only [h1, h2]
  have hjx70 : ∀ k, j (ψ k) (x k) ∈ ball (j (ψ k) q) (70 * Δ) := fun k =>
    mem_ball.mpr ((hjx k).trans (mul_lt_mul_of_pos_right (by norm_num) hΔ))
  have hjx30 : ∀ k, j (ψ k) (x k) ∈ ball (j (ψ k) q) (30 * Δ) := fun k =>
    mem_ball.mpr ((hjx k).trans (mul_lt_mul_of_pos_right (by norm_num) hΔ))
  have hb : ∀ k, |(Q (ψ k) (j (ψ k) (x k))).snd - dist (Φ (x k)).snd z₀| ≤ h' * Δ :=
    fun k => (hfact k).2.2.1 (x k) (hx100 k)
  have ha : ∀ k, |infDist (j (ψ k) (x k)) (A (ψ k)) - (Q (ψ k) (j (ψ k) (x k))).snd| ≤
      2 * (τ * Δ) := fun k =>
    coarseBorder_abs_infDist_sub_height_le hΔ hτ1 (hQp _) (hQdist _) (hheight _) (hpA _)
      (hborder _) (hbordercover _) (hjx70 k)
  have hτΔ : τ * Δ ≤ Δ :=
    (mul_le_mul_of_nonneg_right hτ1 hΔ.le).trans_eq (one_mul Δ)
  have hA12 : ∀ k, infDist (j (ψ k) (x k)) (A (ψ k)) ≤ 12 * Δ := fun k => by
    have h1 := (abs_le.mp (ha k)).2
    have h2 := (abs_le.mp (hb k)).2
    have h3 := hxr2 k
    have h4 : h' * Δ ≤ 3 * Δ := by
      apply mul_le_mul_of_nonneg_right _ hΔ.le
      rw [hh']
      linarith only [hh1, hτ1]
    linarith only [h1, h2, h3, h4, hτΔ, hΔ]
  have hout : ∀ k, ∃ y ∈ ball (j (ψ k) q) (70 * Δ),
      |dist (j (ψ k) (x k)) y - infDist (j (ψ k) (x k)) (A (ψ k))| ≤ 4 * (τ * Δ) ∧
      |infDist y (A (ψ k)) - 2 * infDist (j (ψ k) (x k)) (A (ψ k))| ≤ 7 * (τ * Δ) := fun k =>
    exists_coarseBorder_outward_point hΔ hτ1 (hQp _) (hQdist _) (hheight _) (hQcover _) (hpA _)
      (hborder _) (hbordercover _) (hjx30 k) (hA12 k)
  choose y hyb hy1 hy2 using hout
  have hlift : ∀ k, ∃ yt ∈ ball q (71 * Δ), j (ψ k) yt = y k := fun k => (hfact k).2.2.2 (hyb k)
  choose yt hyt hjyt using hlift
  have harm : ∀ k, ∃ w : TangentSpace I (j (ψ k) (x k)),
      w ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g (ψ k)) {j (ψ k) (yt k)}
        (j (ψ k) (x k)) := fun k =>
    exists_mem_finiteMinimizingDirectionsTo_singleton_of_riemannianEDistOf (g (ψ k)) (hmetric _) _ _
  choose w hw using harm
  have hbY : ∀ k, |(Q (ψ k) (y k)).snd - dist (Φ (yt k)).snd z₀| ≤ h' * Δ := fun k => by
    have h1 := (hfact k).2.2.1 (yt k)
      (_root_.Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) hΔ.le) (hyt k))
    rwa [hjyt k] at h1
  have haY : ∀ k, |infDist (y k) (A (ψ k)) - (Q (ψ k) (y k)).snd| ≤ 2 * (τ * Δ) := fun k =>
    coarseBorder_abs_infDist_sub_height_le hΔ hτ1 (hQp _) (hQdist _) (hheight _) (hpA _)
      (hborder _) (hbordercover _) (hyb k)
  have hP1 : ∀ k, dist (j (ψ k) (x k)) (y k) ≤ dist (Φ (x k)).snd z₀ + (h' + 6 * τ) * Δ ∧
      dist (Φ (x k)).snd z₀ - (h' + 6 * τ) * Δ ≤ dist (j (ψ k) (x k)) (y k) := fun k => by
    have h1 := abs_le.mp (hy1 k)
    have h2 := abs_le.mp (ha k)
    have h3 := abs_le.mp (hb k)
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hP2 : ∀ k, 2 * dist (Φ (x k)).snd z₀ - (3 * h' + 13 * τ) * Δ ≤ dist (Φ (yt k)).snd z₀ :=
    fun k => by
    have h1 := abs_le.mp (hy2 k)
    have h2 := abs_le.mp (ha k)
    have h3 := abs_le.mp (hb k)
    have h4 := abs_le.mp (hbY k)
    have h5 := abs_le.mp (haY k)
    linarith only [h1.1, h2.1, h3.1, h4.2, h5.2]
  have hC17 : IsCompact (closedBall q (17 * Δ)) := isCompact_closedBall q _
  obtain ⟨U, -, hUunit, φ₁, hφ₁, hU⟩ := exists_subseq_tendsto_inverse_unit_finite
    (M := fun k => M (ψ k)) hr1 G (fun k => g (ψ k)) hK1 (fun k => j (ψ k))
    (fun C hC => hψt.eventually (hexh C hC)) (fun z L hL hLt => (hconv z L hL hLt).comp_subseq hψ)
    hC17 x hxq vi (fun k => (hvi k).1)
  obtain ⟨xI, uI⟩ := U
  have hx₁ : Tendsto (fun k => x (φ₁ k)) atTop (𝓝 xI) :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp hU
  obtain ⟨vI, φ₂, hφ₂, hV⟩ := exists_subseq_tendsto_tangentBundle_of_inner_le hr1 G hx₁
    (fun k => v (φ₁ k)) (B := 1) (fun k => (hv _).1.le)
  have hψ₂ : StrictMono (fun k => ψ (φ₁ (φ₂ k))) := hψ.comp (hφ₁.comp hφ₂)
  obtain ⟨yI, -, vw, -, hvwdir, -, φ₃, hφ₃, hyconv, hW⟩ :=
    exists_subseq_minimizing_direction_limit_finite_of_isCompact
      (M := fun k => M (ψ (φ₁ (φ₂ k)))) hr1 G hGnorm (fun k => g (ψ (φ₁ (φ₂ k))))
      (fun k => hmetric _) hK q (fun k => j (ψ (φ₁ (φ₂ k))))
      (fun C hC => hψ₂.tendsto_atTop.eventually (hexh C hC))
      (fun z L hL hLt => (hconv z L hL hLt).comp_subseq hψ₂)
      (fun R ε hε => hψ₂.tendsto_atTop.eventually (hdist R ε hε))
      (fun a b ha hab => hψ₂.tendsto_atTop.eventually (hcover a b ha hab))
      hC17 (fun k => x (φ₁ (φ₂ k))) (fun k => hxq _) (isCompact_closedBall q (71 * Δ))
      (fun k => yt (φ₁ (φ₂ k))) (fun k => ball_subset_closedBall (hyt _))
      (fun k => w (φ₁ (φ₂ k))) (fun k => hw _)
  obtain ⟨xw, wI⟩ := vw
  let ι : ℕ → ℕ := fun k => φ₁ (φ₂ (φ₃ k))
  have hι : ι = fun k => φ₁ (φ₂ (φ₃ k)) := rfl
  have hι' : StrictMono ι := hφ₁.comp (hφ₂.comp hφ₃)
  have hψι : StrictMono (fun k => ψ (ι k)) := hψ.comp hι'
  have hxι : Tendsto (fun k => x (ι k)) atTop (𝓝 xI) := hx₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hxw : xw = xI := by
    have h1 := ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp hW
    exact tendsto_nhds_unique h1 hxι
  subst hxw
  have hUι : Tendsto (fun k => (⟨x (ι k), mfderiv I I ((j (ψ (ι k))).symm : M (ψ (ι k)) → N)
      (j (ψ (ι k)) (x (ι k))) (vi (ι k))⟩ : TangentBundle I N)) atTop (𝓝 ⟨xw, uI⟩) :=
    hU.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hVι : Tendsto (fun k => (⟨x (ι k), v (ι k)⟩ : TangentBundle I N)) atTop (𝓝 ⟨xw, vI⟩) :=
    hV.comp hφ₃.tendsto_atTop
  have hWι : Tendsto (fun k => (⟨x (ι k), mfderiv I I ((j (ψ (ι k))).symm : M (ψ (ι k)) → N)
      (j (ψ (ι k)) (x (ι k))) (w (ι k))⟩ : TangentBundle I N)) atTop (𝓝 ⟨xw, wI⟩) := hW
  have hyι : Tendsto (fun k => yt (ι k)) atTop (𝓝 yI) := hyconv
  have hrxlim : Tendsto (fun k => dist (Φ (x (ι k))).snd z₀) atTop (𝓝 (dist (Φ xw).snd z₀)) :=
    (hrrc.tendsto _).comp hxι
  have hrylim : Tendsto (fun k => dist (Φ (yt (ι k))).snd z₀) atTop (𝓝 (dist (Φ yI).snd z₀)) :=
    (hrrc.tendsto _).comp hyι
  have hdxy : Tendsto (fun k => dist (x (ι k)) (yt (ι k))) atTop (𝓝 (dist xw yI)) :=
    hxι.dist hyι
  have hdiff : Tendsto (fun k => dist (j (ψ (ι k)) (x (ι k))) (y (ι k)) -
      dist (x (ι k)) (yt (ι k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hψι.tendsto_atTop.eventually (hdist (72 * Δ) ε hε))
    refine ⟨k₁, fun k hk => ?_⟩
    have hxk : x (ι k) ∈ ball q (72 * Δ) :=
      _root_.Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) hΔ.le) (hx18 (ι k))
    have hyk : yt (ι k) ∈ ball q (72 * Δ) :=
      _root_.Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) hΔ.le) (hyt (ι k))
    have h1 := hk₁ k hk (x (ι k)) hxk (yt (ι k)) hyk
    rw [hjyt] at h1
    rwa [Real.dist_eq, sub_zero]
  have hℓlim : Tendsto (fun k => dist (j (ψ (ι k)) (x (ι k))) (y (ι k))) atTop
      (𝓝 (dist xw yI)) := by
    have h := hdiff.add hdxy
    rw [zero_add] at h
    exact h.congr fun k => sub_add_cancel _ _
  have hℓup : dist xw yI ≤ dist (Φ xw).snd z₀ + (h' + 6 * τ) * Δ :=
    le_of_tendsto_of_tendsto' hℓlim (hrxlim.add_const _) fun k => (hP1 (ι k)).1
  have hℓlo : dist (Φ xw).snd z₀ - (h' + 6 * τ) * Δ ≤ dist xw yI :=
    le_of_tendsto_of_tendsto' (hrxlim.sub_const _) hℓlim fun k => (hP1 (ι k)).2
  have hrylo : 2 * dist (Φ xw).snd z₀ - (3 * h' + 13 * τ) * Δ ≤ dist (Φ yI).snd z₀ :=
    le_of_tendsto_of_tendsto' ((hrxlim.const_mul 2).sub_const _) hrylim fun k => hP2 (ι k)
  have hrx1 : 5 / 2 * Δ ≤ dist (Φ xw).snd z₀ := ge_of_tendsto' hrxlim fun k => hxr1 (ι k)
  have hrx2 : dist (Φ xw).snd z₀ ≤ 13 / 2 * Δ := le_of_tendsto' hrxlim fun k => hxr2 (ι k)
  have hsubι := tendsto_tangentBundle_sub hUι hVι
  have hGbad := tendsto_inner_of_tendsto_tangentBundle hr1 G hsubι hsubι
  have hge : c ^ 2 ≤ G.inner xw (uI - vI) (uI - vI) :=
    ge_of_tendsto' hGbad fun k => (hbadk (ι k)).le
  have hnorm : ∀ a : TangentSpace I xw, ‖a‖ = Real.sqrt (G.inner xw a a) := fun a => by
    have h1 := hGnorm xw a
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (Real.sqrt_nonneg _)).mp h1
  have hc0 : 0 < c :=
    lt_of_le_of_lt (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hc
  have hvS : vI ∈ G.finiteMinimizingDirectionsTo S xw :=
    ContMDiffRiemannianMetric.mem_finiteMinimizingDirectionsTo_of_tendsto G hr hGnorm hSc
      (p := fun k => (⟨x (ι k), v (ι k)⟩ : TangentBundle I N)) (fun k => hv (ι k)) hVι
  have huunit : G.inner xw uI uI = 1 := hUunit
  have hlt : ‖uI - vI‖ < c := by
    have hvunit : G.inner xw vI vI = 1 := hvS.1
    by_cases hbig : 1 / 400 ≤ h + τ
    · have h20 : 1 / 20 ≤ Real.sqrt (h + τ) := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hbig])
      have hu1 : ‖uI‖ = 1 := by rw [hnorm, huunit, Real.sqrt_one]
      have hv1 : ‖vI‖ = 1 := by rw [hnorm, hvunit, Real.sqrt_one]
      calc ‖uI - vI‖ ≤ ‖uI‖ + ‖vI‖ := norm_sub_le _ _
        _ = 2 := by rw [hu1, hv1]; norm_num
        _ < c := by linarith only [hc, h20]
    have hbig' : h + τ < 1 / 400 := lt_of_not_ge hbig
    have hτs : τ < 1 / 400 := by linarith only [hbig', hh]
    have hτΔs : τ * Δ ≤ Δ / 400 := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_right hτs.le hΔ.le
    have hhΔs : h * Δ ≤ Δ / 400 := by
      have hhsmall : h ≤ 1 / 400 := (le_add_of_nonneg_right hτ).trans hbig'.le
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_right hhsmall hΔ.le
    have hh'Δ : h' * Δ = 2 * (h * Δ) + τ * Δ := by rw [hh']; ring
    have hτΔ0 : 0 ≤ τ * Δ := mul_nonneg hτ hΔ.le
    have hhΔ0 : 0 ≤ h * Δ := mul_nonneg hh.le hΔ.le
    have hsrck : ∀ k, (g (ψ k)).inner (j (ψ k) (x k)) (vi k + w k) (vi k + w k) ≤ 49 * τ :=
      fun k => by
      have h2 := abs_le.mp (ha k)
      have h3 := abs_le.mp (hb k)
      have hwk : w k ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g (ψ k)) {y k}
          (j (ψ k) (x k)) := by
        rw [← hjyt k]
        exact hw k
      exact inner_add_le_of_coarseBorder_outward (g (ψ k)) (hmetric _) hΔ hτ hτs hk hkΔ (hsec _)
        (hjx k) (by linarith only [h2.1, h3.1, hxr1 k, hh'Δ, hτΔs, hhΔs, hΔ])
        (by linarith only [h2.2, h3.2, hxr2 k, hh'Δ, hτΔs, hhΔs, hΔ]) (hy1 k) (hy2 k) (hvi k) hwk
    have hsrc : G.inner xw (uI + wI) (uI + wI) ≤ 49 * τ := by
      have hadd := tendsto_tangentBundle_add hUι hWι
      have hT3 := tendsto_pullback_inner_of_tendsto hr1 G g hK1 j hexh hconv
        hψι.tendsto_atTop hadd hadd
      refine le_of_tendsto' hT3 fun k => ?_
      have hdj : mfderiv I I (j (ψ (ι k)) : N → M (ψ (ι k))) (x (ι k))
          (mfderiv I I ((j (ψ (ι k))).symm : M (ψ (ι k)) → N) (j (ψ (ι k)) (x (ι k)))
            (vi (ι k)) +
            mfderiv I I ((j (ψ (ι k))).symm : M (ψ (ι k)) → N) (j (ψ (ι k)) (x (ι k)))
              (w (ι k))) = vi (ι k) + w (ι k) := by
        refine (map_add (mfderiv I I (j (ψ (ι k)) : N → M (ψ (ι k))) (x (ι k))) _ _).trans ?_
        rw [mfderiv_apply_mfderiv_symm_of_mem_source hK1 (j (ψ (ι k))) (hxsrc (ι k)),
          mfderiv_apply_mfderiv_symm_of_mem_source hK1 (j (ψ (ι k))) (hxsrc (ι k))]
      convert hsrck (ι k) using 3 <;> exact hdj
    have hmod : G.inner xw (vI + wI) (vI + wI) ≤ 49 * (h + τ) := by
      have e1 : (h' + 6 * τ) * Δ = 2 * (h * Δ) + 7 * (τ * Δ) := by rw [hh']; ring
      have e2 : (3 * h' + 13 * τ) * Δ = 6 * (h * Δ) + 16 * (τ * Δ) := by rw [hh']; ring
      have e3 : 23 * (h + τ) * Δ = 23 * (h * Δ) + 23 * (τ * Δ) := by ring
      exact inner_add_le_of_axis_hinge hr G hGnorm hGsec Φ z₀ hvS hvwdir hΔ hhτ.le
        (by linarith only [hrx1, hΔ])
        (by linarith only [hℓlo, hrx1, e1, hhΔs, hτΔs, hΔ])
        (by linarith only [hℓup, hrylo, e1, e2, e3, hhΔ0])
    have hsq7 : Real.sqrt 49 = 7 := by norm_num
    have hτh : Real.sqrt τ ≤ Real.sqrt (h + τ) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left hh.le)
    have hpos : 0 < Real.sqrt (h + τ) := Real.sqrt_pos.mpr hhτ
    calc ‖uI - vI‖ = ‖(uI + wI) - (vI + wI)‖ :=
          congrArg norm (add_sub_add_right_eq_sub uI vI wI).symm
      _ ≤ ‖uI + wI‖ + ‖vI + wI‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (49 * τ) + Real.sqrt (49 * (h + τ)) := by
          rw [hnorm, hnorm]
          exact add_le_add (Real.sqrt_le_sqrt hsrc) (Real.sqrt_le_sqrt hmod)
      _ ≤ 7 * Real.sqrt (h + τ) + 7 * Real.sqrt (h + τ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), hsq7]
          linarith only [hτh]
      _ < c := by linarith only [hc, hpos]
  have hlt2 : G.inner xw (uI - vI) (uI - vI) < c ^ 2 := by
    have h1 := hnorm (uI - vI)
    have h2 : G.inner xw (uI - vI) (uI - vI) = ‖uI - vI‖ ^ 2 := by
      rw [h1, Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg G xw _)]
    rw [h2]
    exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  exact (not_le_of_gt hlt2) hge

private theorem pairwise_inner_le_of_norm_bounds {V : Type*} [NormedAddCommGroup V]
    (B : V → V → ℝ) (hnorm : ∀ a : V, ‖a‖ = Real.sqrt (B a a))
    (hnonneg : ∀ a : V, 0 ≤ B a a) {u u' v : V} {c : ℝ} (hc0 : 0 ≤ c)
    (h1 : B (u - v) (u - v) ≤ c ^ 2) (h2 : B (u' - v) (u' - v) ≤ c ^ 2) :
    B (u - u') (u - u') ≤ (2 * c) ^ 2 := by
  have hb1 : ‖u - v‖ ≤ c := by
    rw [hnorm]
    exact Real.sqrt_le_iff.mpr ⟨hc0, h1⟩
  have hb2 : ‖u' - v‖ ≤ c := by
    rw [hnorm]
    exact Real.sqrt_le_iff.mpr ⟨hc0, h2⟩
  have htri : ‖u - u'‖ ≤ 2 * c := by
    calc ‖u - u'‖ = ‖(u - v) - (u' - v)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖u - v‖ + ‖u' - v‖ := norm_sub_le _ _
      _ ≤ c + c := add_le_add hb1 hb2
      _ = 2 * c := (two_mul c).symm
  rw [hnorm] at htri
  calc B (u - u') (u - u') = Real.sqrt (B (u - u') (u - u')) ^ 2 :=
        (Real.sq_sqrt (hnonneg (u - u'))).symm
    _ ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2

theorem eventually_inverse_nearest_directions_pairwise_close [∀ i, CompleteSpace (M i)]
    [CompleteSpace N] {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hGsec : ∀ (y : N) (w₁ w₂ : TangentSpace I y), 0 ≤ G.sectionalCurvature y w₁ w₂)
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {K : ℕ} (hK : 2 ≤ K) (q : N) (j : ∀ i, PartialDiffeomorph I I N (M i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M i) '' ball q b)
    {W : Type*} [MetricSpace W] (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {z₀ : W}
    (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀))
    {Δ τ k h : ℝ} (hΔ : 0 < Δ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hk : 0 < k) (hkΔ : k * Δ ≤ 1 / 100)
    (hh : 0 < h) (hh1 : h < 1 / 100)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (A : ∀ i, Set (M i))
    (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hQcover : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball (j i q) (200 * Δ), dist (Q i x) z ≤ τ * Δ)
    (hpA : ∀ i, j i q ∈ A i)
    (hborder : ∀ i, ∀ a ∈ A i ∩ ball (j i q) (190 * Δ), (Q i a).snd ≤ τ * Δ)
    (hbordercover : ∀ i, ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A i ∩ ball (j i q) (190 * Δ), dist (Q i a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hsec : ∀ i, letI : RiemannianBundle (fun x : M i => TangentSpace I x) :=
        ⟨(g i).toRiemannianMetric⟩
      ∀ z ∈ ball (j i q) (1000 * Δ), DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelowAt
        (g i) z (-k ^ 2))
    (hhgt : ∀ h' : ℝ, h < h' → ∀ᶠ i in atTop, ∀ x ∈ ball q (100 * Δ),
      |(Q i (j i x)).snd - dist (Φ x).snd z₀| ≤ h' * Δ) :
    ∀ c : ℝ, 40 * Real.sqrt (h + τ) < c → ∀ᶠ i in atTop, ∀ x : N,
      |(Φ x).fst| ≤ 10 * Δ → 5 / 2 * Δ ≤ dist (Φ x).snd z₀ → dist (Φ x).snd z₀ ≤ 13 / 2 * Δ →
      ∀ vi ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g i) (A i) (j i x),
      ∀ vi' ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g i) (A i) (j i x),
        let u : TangentSpace I x := mfderiv I I ((j i).symm : M i → N) (j i x) vi
        let u' : TangentSpace I x := mfderiv I I ((j i).symm : M i → N) (j i x) vi'
        G.inner x (u - u') (u - u') ≤ (2 * c) ^ 2 := by
  intro c hc
  filter_upwards [eventually_inverse_nearest_directions_close_radial hr G hGnorm hGsec g hmetric hK q
    j hexh hconv hdist hcover Φ hΦq hΔ hτ hτ1 hk hkΔ hh hh1 Q A hQp hQdist hheight hQcover hpA
    hborder hbordercover hsec hhgt c hc] with i hi
  intro x ht hr1 hr2 vi hvi vi' hvi'
  have hSne : (Φ ⁻¹' {z | z.snd = z₀}).Nonempty := ⟨q, by
    simp only [mem_preimage, mem_ofPred_eq, hΦq, WithLp.toLp_snd]⟩
  obtain ⟨v, hv⟩ := (ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo_nonempty_isCompact G hr
    hGnorm (isClosed_axis Φ z₀) hSne x).1
  intro u u'
  have h1 : G.inner x (u - v) (u - v) ≤ c ^ 2 := hi x ht hr1 hr2 vi hvi v hv
  have h2 : G.inner x (u' - v) (u' - v) ≤ c ^ 2 := hi x ht hr1 hr2 vi' hvi' v hv
  have hnorm : ∀ a : TangentSpace I x, ‖a‖ = Real.sqrt (G.inner x a a) := fun a => by
    have h := hGnorm x a
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (Real.sqrt_nonneg _)).mp h
  have hc0 : 0 ≤ c := le_trans (by positivity) hc.le
  exact pairwise_inner_le_of_norm_bounds (fun a b => G.inner x a b) hnorm
    (fun a => DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg G x a) hc0 h1 h2

theorem eventually_inverse_nearest_directions_close_radial_of_coarseBorder_height [∀ i, CompleteSpace (M i)]
    [CompleteSpace N] {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hGsec : ∀ (y : N) (w₁ w₂ : TangentSpace I y), 0 ≤ G.sectionalCurvature y w₁ w₂)
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {K : ℕ} (hK : 2 ≤ K) (q : N) (j : ∀ i, PartialDiffeomorph I I N (M i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M i) '' ball q b)
    {W : Type*} [MetricSpace W] (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {z₀ : W}
    (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀))
    {Δ τ k : ℝ} (hΔ : 0 < Δ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hk : 0 < k) (hkΔ : k * Δ ≤ 1 / 100)
    (hτ0 : 0 < τ) (hτs : 20 * Real.sqrt τ < 1 / 100)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (A : ∀ i, Set (M i))
    (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hQcover : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball (j i q) (200 * Δ), dist (Q i x) z ≤ τ * Δ)
    (hpA : ∀ i, j i q ∈ A i)
    (hborder : ∀ i, ∀ a ∈ A i ∩ ball (j i q) (190 * Δ), (Q i a).snd ≤ τ * Δ)
    (hbordercover : ∀ i, ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A i ∩ ball (j i q) (190 * Δ), dist (Q i a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hsec : ∀ i, letI : RiemannianBundle (fun x : M i => TangentSpace I x) :=
        ⟨(g i).toRiemannianMetric⟩
      ∀ z ∈ ball (j i q) (1000 * Δ), DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelowAt
        (g i) z (-k ^ 2))
    (hcoord : TendstoUniformlyOn (fun i x => (Q i (j i x)).fst) (fun x => (Φ x).fst) atTop
      (closedBall q (100 * Δ))) :
    ∀ c : ℝ, 40 * Real.sqrt (20 * Real.sqrt τ + τ) < c → ∀ᶠ i in atTop, ∀ x : N,
      |(Φ x).fst| ≤ 10 * Δ → 5 / 2 * Δ ≤ dist (Φ x).snd z₀ → dist (Φ x).snd z₀ ≤ 13 / 2 * Δ →
      ∀ vi ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g i) (A i) (j i x),
      ∀ v ∈ G.finiteMinimizingDirectionsTo (Φ ⁻¹' {z | z.snd = z₀}) x,
        let u : TangentSpace I x := mfderiv I I ((j i).symm : M i → N) (j i x) vi
        G.inner x (u - v) (u - v) ≤ c ^ 2 := by
  exact eventually_inverse_nearest_directions_close_radial hr G hGnorm hGsec g hmetric hK q j hexh
    hconv hdist hcover Φ hΦq hΔ hτ hτ1 hk hkΔ (show 0 < 20 * Real.sqrt τ by positivity) hτs Q A hQp
    hQdist hheight hQcover hpA hborder hbordercover hsec
    (eventually_abs_height_sub_axisDist_le (fun i => (j i : N → M i)) q hdist Φ hΦq hΔ hτ hτ1 Q hQp
      hQdist hheight hcoord)

end Row

end DifferentialGeometry.Geometry.Geodesic.Convergence

import Mathlib.Analysis.SpecialFunctions.Sqrt
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Basic
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Exponential.RadialGeodesic
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Metric.Lipschitz
import DifferentialGeometry.Geometry.Metric.LipschitzDerivative

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped ENNReal Manifold NNReal Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem grad_norm_le_lip_ne
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {x : M}
    (hu : ∀ y z, edist (u y) (u z) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g y z)
    (hux : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) :
    Real.sqrt (g.inner x (gradFun (I := I) g u x)
      (gradFun (I := I) g u x)) ≤ (L : ℝ) := by
  classical
  let : T2Space (TangentBundle I M) := inferInstance
  have h := abs_mfderiv_le_of_lipschitz_riemannianEDist (I := I) (M := M) (g := g)
    (u := u) (L := (L : ℝ)) (by positivity)
    (by
      intro y z
      simpa only [edist_dist, Real.dist_eq, ENNReal.ofReal_coe_nnreal] using hu y z)
    hux (gradFun (I := I) g u x)
  have hinner : mvfderiv I u x (gradFun (I := I) g u x) =
      g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x) := by
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv, ← inner_gradFun]
    rfl
  rw [hinner] at h
  have hnn : 0 ≤ g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x) :=
    metric_inner_self_nonneg g x _
  rw [abs_of_nonneg hnn] at h
  have hs : Real.sqrt (g.inner x (gradFun (I := I) g u x)
      (gradFun (I := I) g u x)) ^ 2 =
      g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x) :=
    Real.sq_sqrt hnn
  nlinarith [Real.sqrt_nonneg (g.inner x (gradFun (I := I) g u x)
      (gradFun (I := I) g u x)), NNReal.coe_nonneg L, h]

theorem grad_norm_le_lip_all
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {x : M}
    (hu : ∀ y z, edist (u y) (u z) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g y z) :
    Real.sqrt (g.inner x (gradFun (I := I) g u x)
      (gradFun (I := I) g u x)) ≤ (L : ℝ) := by
  by_cases hux : MDifferentiableAt I 𝓘(ℝ, ℝ) u x
  · exact grad_norm_le_lip_ne (I := I) g hu hux
  · have hmf : mfderiv I 𝓘(ℝ, ℝ) u x = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hux
    have hgrad : gradFun (I := I) g u x = (0 : TangentSpace I x) :=
      gradFun_eq_zero_of_mfderiv_eq_zero (I := I) g u hmf
    rw [hgrad]
    simpa only [map_zero, Real.sqrt_zero] using NNReal.coe_nonneg L

theorem grad_norm_sq_le_of_sqrt_lipschitz
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {K : ℝ≥0}
    (hu : ∀ y, 0 ≤ u y)
    (hLip : ∀ y z, edist (Real.sqrt (u y)) (Real.sqrt (u z)) ≤
      (K : ℝ≥0∞) * riemannianEDistOf g y z) (x : M) :
    g.inner x (gradFun g u x) (gradFun g u x) ≤ 4 * (K : ℝ) ^ 2 * u x := by
  by_cases hd : MDifferentiableAt I 𝓘(ℝ, ℝ) u x
  · by_cases hz : u x = 0
    · have hm : IsLocalMin u x := Eventually.of_forall fun y => by rw [hz]; exact hu y
      have hg : gradFun g u x = 0 := gradientFun_eq_zero_of_isLocalMin g hm hd
      simp only [hg, map_zero, hz, mul_zero, le_refl]
    · have hs : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.sqrt (u y)) x :=
        (Real.hasDerivAt_sqrt hz).differentiableAt.mdifferentiableAt.comp x hd
      have heq : (fun y => Real.sqrt (u y) ^ 2) = u := funext fun y => Real.sq_sqrt (hu y)
      have hgrad : gradFun g u x = (2 * Real.sqrt (u x)) • gradFun g (fun y => Real.sqrt (u y)) x := by
        have h := gradientFun_pow g 1 hs
        norm_num only [Nat.reduceAdd, Nat.cast_ofNat, pow_one] at h
        rw [heq] at h
        exact h
      have hn := grad_norm_le_lip_all g hLip (x := x)
      have hnonneg : 0 ≤ g.inner x (gradFun g (fun y => Real.sqrt (u y)) x)
          (gradFun g (fun y => Real.sqrt (u y)) x) := DifferentialGeometry.metric_inner_self_nonneg g x _
      have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) K.coe_nonneg).mpr hn
      rw [Real.sq_sqrt hnonneg] at hsq
      rw [hgrad]
      simp only [map_smul, smul_apply, smul_eq_mul]
      calc
        _ = (4 * Real.sqrt (u x) ^ 2) *
            g.inner x (gradFun g (fun y => Real.sqrt (u y)) x)
              (gradFun g (fun y => Real.sqrt (u y)) x) := by ring
        _ ≤ (4 * Real.sqrt (u x) ^ 2) * (K : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by rw [Real.sq_sqrt (hu x)]; ring
  · rw [gradFun_eq_zero_of_mfderiv_eq_zero g u (mfderiv_zero_of_not_mdifferentiableAt hd)]
    simp only [map_zero]
    exact mul_nonneg (by positivity) (hu x)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem lip_of_grad_norm_le_ne
    [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g)
    {u : M → ℝ} {L : ℝ≥0}
    (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ)
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hgrad : ∀ x : M,
      Real.sqrt (g.inner x (gradFun (I := I) g u x)
        (gradFun (I := I) g u x)) ≤ (L : ℝ)) :
    ∀ x y : M, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y := by
  exact lipschitzWith_of_norm_grad_le (I := I) g hg hu hgrad

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lip_of_grad_norm_le
    [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g)
    {u : M → ℝ} {L : ℝ≥0}
    (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ)
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hgrad : ∀ x : M,
      Real.sqrt (g.inner x (gradFun (I := I) g u x)
        (gradFun (I := I) g u x)) ≤ (L : ℝ)) :
    ∀ x y : M, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y := by
  exact lipschitzWith_of_norm_grad_le (I := I) g hg hu hgrad

open scoped ContDiff in
theorem exists_lipschitz_constant_of_smooth_compact_support
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ x y, edist (f x) (f y) ≤ C * riemannianEDistOf g x y := by
  have hN : Continuous (fun x => Real.sqrt (normGradSqFun g f x)) :=
    Real.continuous_sqrt.comp (normGradSqFun_continuous g hf)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hN.continuousOn
  refine ⟨⟨max B 0, le_max_right B 0⟩, lip_of_grad_norm_le g hg hf ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact ((le_abs_self _).trans (hB x hx)).trans (le_max_left B 0)
  · have hz : gradFun g f x = 0 := by
      by_contra hn
      exact hx (support_gradFun_subset g f hn)
    simp only [hz, map_zero, Real.sqrt_zero]
    exact le_max_right B 0

theorem _root_.DifferentialGeometry.Geometry.Operator.norm_grad_eq_one_of_lipschitz_with_one_of_directional_derivative
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {b : M → ℝ} {x : M}
    (hb : MDifferentiableAt I 𝓘(ℝ, ℝ) b x)
    (hlip : ∀ y z, edist (b y) (b z) ≤ riemannianEDistOf g y z)
    {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hdu : mfderiv I 𝓘(ℝ, ℝ) b x u = -1) :
    g.inner x (gradFun (I := I) g b x) (gradFun (I := I) g b x) = 1 := by
  classical
  let v : TangentSpace I x := gradFun (I := I) g b x
  have hupper : Real.sqrt (g.inner x v v) ≤ 1 := by
    have h := grad_norm_le_lip_ne (I := I) g (u := b) (L := 1) ?_ hb
    · simpa only [NNReal.coe_one] using h
    · intro y z
      simpa only [ENNReal.coe_one, one_mul] using hlip y z
  have hpair : g.inner x v u = -1 := by
    rw [show v = gradFun (I := I) g b x from rfl, inner_gradFun, hdu]
    rfl
  have hcs : |g.inner x v u| ≤
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x u u) :=
    abs_inner_le_sqrt_mul_sqrt (I := I) g x v u
  have hlower : 1 ≤ Real.sqrt (g.inner x v v) := by
    rw [hpair, hu, Real.sqrt_one, mul_one, abs_neg, abs_one] at hcs
    exact hcs
  have hsqrt : Real.sqrt (g.inner x v v) = 1 := le_antisymm hupper hlower
  have hnonneg : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  change g.inner x v v = 1
  rw [← Real.sq_sqrt hnonneg, hsqrt, one_pow]

end Riemannian
end Geometry
end DifferentialGeometry

end

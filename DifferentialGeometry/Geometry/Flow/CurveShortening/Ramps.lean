module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Topology.LoopSpace.Loops
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

section RampSupport
namespace ProductCurve

def ricciTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (lambda x t : ℝ) : ℝ :=
  G.ricciAt t (c.projection.lift x t)
    (vec2 (c.unitTangent G.metric lambda x t).1 (c.unitTangent G.metric lambda x t).1)

def initialMinAngle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda a : ℝ) : ℝ :=
  sInf ((fun x => c.angle g lambda x a) '' Icc (0 : ℝ) 1)

def initialMaxCurvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda a : ℝ) : ℝ :=
  sSup ((fun x => c.curvature g lambda x a) '' Icc (0 : ℝ) 1)

def curvatureEnvelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c₀ : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda B₀ C a b t : ℝ) : ℝ :=
  Real.exp ((C + B₀) * (t - a)) *
    ((c₀.initialMaxCurvature g lambda a + 1) / c₀.initialMinAngle g lambda a +
      C * (t - a) / (c₀.initialMinAngle g lambda a * Real.exp (-B₀ * (b - a))))

end ProductCurve

namespace ProductCurve

private theorem inner_X_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ) :
    c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) =
      (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
          (c.projection.X (I := I) x t) +
        lambda ^ 2 * (deriv (fun z => c.y z t) x) ^ 2 := by
  rw [inner]
  simp only [X]
  ring

private theorem inner_X_self_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ) :
    0 ≤ c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) := by
  rw [inner_X_self]
  have h1 : 0 ≤ (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
      (c.projection.X (I := I) x t) := by
    rcases eq_or_ne (c.projection.X (I := I) x t) 0 with h | h
    · simp only [h, map_zero]; rfl
    · exact ((g t).pos (c.projection.lift x t) _ h).le
  nlinarith [sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]

private theorem angle_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ) :
    c.angle g lambda x t = lambda * (c.speed g lambda x t)⁻¹ * deriv (fun z => c.y z t) x := by
  rw [angle, inner, unitTangent, verticalUnit]
  simp only [X, Prod.smul_fst, Prod.smul_snd, map_zero, smul_eq_mul]
  rcases eq_or_ne lambda 0 with h | h
  · rw [h]; simp
  · field_simp
    ring

end ProductCurve

private theorem slice_slice_contDiffOn {M : Type*}
    (c : ProductCurve M) {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun z : ℝ => c.y z t) univ := by
  have hz : ContDiffOn ℝ ∞ (fun z : ℝ => (z, t)) univ := by fun_prop
  have h := hc.comp hz (fun z _ => ⟨mem_univ z, ht⟩)
  simpa [Function.comp_def] using h

private theorem ramp_angle_mul_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (x t : ℝ) :
    c.angle g lambda x t * c.speed g lambda x t = lambda * deriv (fun z => c.y z t) x := by
  rcases eq_or_ne (c.speed g lambda x t) 0 with h0 | h0
  · have h1 : c.speed g lambda x t ^ 2 =
        c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) :=
      Real.sq_sqrt (ProductCurve.inner_X_self_nonneg c g lambda x t)
    have h2 := ProductCurve.inner_X_self c g lambda x t
    rw [h0] at h1
    rw [← h1] at h2
    have hsum : (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
        (c.projection.X (I := I) x t) + lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2 = 0 := by
      simpa using h2.symm
    have hmul : lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2 = 0 := by
      nlinarith [DifferentialGeometry.metric_inner_self_nonneg (g t) (c.projection.lift x t)
        (c.projection.X (I := I) x t), sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]
    have hsq : (deriv (fun z => c.y z t) x) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h (pow_ne_zero 2 (ne_of_gt hlambda))
      · exact h
    have hdy : deriv (fun z => c.y z t) x = 0 := sq_eq_zero_iff.mp hsq
    have hang : c.angle g lambda x t = 0 := by
      rw [ProductCurve.angle_eq c g lambda x t, h0, hdy]
      simp
    rw [hang, h0, hdy]
    ring
  · rw [ProductCurve.angle_eq c g lambda x t]
    field_simp

theorem productCurve_integral_angle_of_smoothOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ} (hsmooth : c.SmoothOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) :
    c.integral g lambda (c.angle g lambda) t = c.degree * lambda := by
  have hslice := slice_slice_contDiffOn c ht hsmooth.2
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (fun z : ℝ => c.y z t) x := fun x =>
    (hslice.differentiableOn (by norm_num)).differentiableAt Filter.univ_mem
  have hderiv : ∀ x : ℝ, HasDerivAt (fun z : ℝ => c.y z t)
      (deriv (fun z : ℝ => c.y z t) x) x := fun x => (hdiff x).hasDerivAt
  have hcont : Continuous (deriv (fun z : ℝ => c.y z t)) :=
    (contDiffOn_univ.mp hslice).continuous_deriv (by norm_num)
  have hint : IntervalIntegrable (deriv (fun z : ℝ => c.y z t)) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  calc c.integral g lambda (c.angle g lambda) t
      = ∫ x in (0 : ℝ)..1, lambda * deriv (fun z => c.y z t) x := by
        rw [ProductCurve.integral]
        exact intervalIntegral.integral_congr
          (fun x _ => ramp_angle_mul_speed c g lambda hlambda x t)
    _ = lambda * ∫ x in (0 : ℝ)..1, deriv (fun z => c.y z t) x :=
        intervalIntegral.integral_const_mul lambda _
    _ = lambda * (c.y 1 t - c.y 0 t) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
    _ = c.degree * lambda := by
        have hincr : c.y 1 t = c.y 0 t + (c.degree : ℝ) := by simpa using c.increment 0 t
        rw [hincr]
        ring

theorem productCurve_integral_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    {t : ℝ} (ht : t ∈ J) :
    c.integral g lambda (c.angle g lambda) t = c.degree * lambda :=
  productCurve_integral_angle_of_smoothOn c g lambda hlambda hc.smooth ht

def productEmbeddedCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (c : ProductCurve M) (x t : ℝ) : EuclideanSpace ℝ (Fin N) × ℂ :=
  (e.map (c.projection.lift x t),
    ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0))
      (c.map (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) t).2 : ℂ))

@[instance_reducible]
def smoothProductInitialTopology {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) (a : ℝ) :
    TopologicalSpace (ProductCurve M) :=
  TopologicalSpace.generateFrom {U | ∃ c : ProductCurve M, ∃ m : ℕ, ∃ ε : ℝ,
    0 < ε ∧ U = {d | ∃ ρ : ℝ, ρ < ε ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv m (fun y => productEmbeddedCoordinates e d y a) x -
        iteratedDeriv m (fun y => productEmbeddedCoordinates e c y a) x‖ ≤ ρ}}

@[instance_reducible]
def smoothProductCylinderTopology {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) (J : Set ℝ) :
    TopologicalSpace (ProductCurve M) :=
  TopologicalSpace.generateFrom {U | ∃ c : ProductCurve M, ∃ m : ℕ, ∃ ε : ℝ,
    0 < ε ∧ U = {d | ∃ ρ : ℝ, ρ < ε ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J,
      ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => productEmbeddedCoordinates e d q.1 q.2)
          (univ ×ˢ J) p -
        iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => productEmbeddedCoordinates e c q.1 q.2)
          (univ ×ˢ J) p‖ ≤ ρ}}

end RampSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [hBoundary : I.Boundaryless]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b s v : ℝ}

theorem ramp_initialMinAngle_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda a : ℝ)
    (hcont : Continuous fun x : ℝ => c.angle g lambda x a)
    (hramp : c.IsRampOn g lambda {a}) :
    0 < c.initialMinAngle g lambda a := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨(0 : ℝ), by norm_num⟩ : (Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  have hle : c.angle g lambda x₀ a ≤
      sInf ((fun x => c.angle g lambda x a) '' Icc (0 : ℝ) 1) :=
    le_csInf ⟨_, x₀, hx₀, rfl⟩ (by rintro y ⟨x, hx, rfl⟩; exact hmin hx)
  exact lt_of_lt_of_le (hramp.2 x₀ a (mem_singleton a)) hle

include hT2 hCompact hNonempty hBoundary

end DifferentialGeometry.Geometry.Flow.CurveShortening

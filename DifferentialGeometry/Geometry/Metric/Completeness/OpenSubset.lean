module

public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.CurveSpeed
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

noncomputable section
open DifferentialGeometry Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem exp_ray_edist_le
    (g : SmoothRiemannianMetric I M) (c : ℝ → M) (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c)
    (hspeed : ∀ t, g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) I c t 1)
      (mfderiv 𝓘(ℝ, ℝ) I c t 1) ≤ Real.exp t ^ 2) (n : ℕ) :
    riemannianEDistOf g (c (-((n : ℝ) + 1))) (c (-(n : ℝ))) ≤
      ENNReal.ofReal (Real.exp (-1)) ^ n := by
  have hexp : ENNReal.ofReal (Real.exp (-(n : ℝ))) =
      ENNReal.ofReal (Real.exp (-1)) ^ n := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hab : -((n : ℝ) + 1) ≤ -(n : ℝ) := by linarith
  have hbound := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound
    g (C := Real.exp (-(n : ℝ))) hab hc.contMDiffOn (by
      intro t ht
      calc Real.sqrt _ ≤ Real.sqrt (Real.exp t ^ 2) := Real.sqrt_le_sqrt (hspeed t)
        _ = Real.exp t := Real.sqrt_sq (Real.exp_pos t).le
        _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr ht.2.le)
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) *
        ENNReal.ofReal (-(n : ℝ) - -((n : ℝ) + 1)) := hbound
    _ = ENNReal.ofReal (Real.exp (-1)) ^ n := by
      rw [show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring, ENNReal.ofReal_one, mul_one, hexp]

private theorem ray_limit_mem_of_complete {X Y : Type*} [EMetricSpace X]
    [CompleteSpace X] [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (c : ℝ → X) {p : Y}
    (hlim : Filter.Tendsto (fun t => f (c t)) Filter.atBot (𝓝 p))
    (hdist : ∀ n : ℕ, edist (c (-((n : ℝ) + 1))) (c (-(n : ℝ))) ≤
      ENNReal.ofReal (Real.exp (-1)) ^ n) : ∃ q, f q = p := by
  let s : ℕ → X := fun n => c (-(n : ℝ))
  have hstep (n : ℕ) : edist (s n) (s (n + 1)) ≤ 1 * ENNReal.ofReal (Real.exp (-1)) ^ n := by
    rw [one_mul, edist_comm]
    simpa only [s, Nat.cast_add, Nat.cast_one] using hdist n
  have hcauchy : CauchySeq s :=
    cauchySeq_of_edist_le_geometric _ 1 (by
      rw [ENNReal.ofReal_lt_one]
      exact Real.exp_lt_one_iff.mpr (by norm_num)) ENNReal.one_ne_top hstep
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hval : Filter.Tendsto (fun n : ℕ => f (s n)) Filter.atTop (𝓝 (f q)) :=
    (hf.tendsto q).comp hq
  have hlimit : Filter.Tendsto (fun n : ℕ => f (s n)) Filter.atTop (𝓝 p) :=
    hlim.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact ⟨q, tendsto_nhds_unique hval hlimit⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem not_riemannianMetricComplete_restrictOpen_of_escaping_ray (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (c : ℝ → U)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) {p : M} (hp : p ∉ U)
    (hlim : Filter.Tendsto (fun t => (c t : M)) Filter.atBot (𝓝 p))
    (hspeed : ∀ t, (g.restrictOpen U).inner (c t) (mfderiv 𝓘(ℝ, ℝ) I c t 1)
      (mfderiv 𝓘(ℝ, ℝ) I c t 1) ≤ Real.exp t ^ 2) :
    ¬ RiemannianMetricComplete (g.restrictOpen U) := by
  intro hcomp
  let : IsManifold I 1 U := IsManifold.of_le (I := I) (M := U) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace U := Manifold.metrizableSpace I U
  let : T3Space U := inferInstance
  have hdist (n : ℕ) :
      riemannianEDistOf (g.restrictOpen U) (c (-((n : ℝ) + 1))) (c (-(n : ℝ))) ≤
        ENNReal.ofReal (Real.exp (-1)) ^ n :=
    exp_ray_edist_le (g.restrictOpen U) c hc hspeed n
  let : RiemannianBundle (fun x : U => TangentSpace I x) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x) :=
    ⟨⟨(g.restrictOpen U).inner, (g.restrictOpen U).contMDiff.continuous,
      by intro x v w; rfl⟩⟩
  let : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
  let : CompleteSpace U := hcomp.complete
  obtain ⟨q, hq⟩ := ray_limit_mem_of_complete (Subtype.val : U → M)
    continuous_subtype_val c hlim hdist
  exact hp (hq ▸ q.2)

end DifferentialGeometry.Geometry

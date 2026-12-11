module

public import Mathlib.Topology.Order.MonotoneConvergence
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Geodesic.Minimizing.Ray
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.Busemann
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Geodesic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ENNReal Manifold

namespace DifferentialGeometry
namespace Geometry.Comparison.Busemann


open DifferentialGeometry.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]

section BusemannMetricCore

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
def busemannApprox (γ : Real → M) (n : ℕ) (x : M) : Real :=
  (riemannianEDist I (γ (n : Real)) x).toReal - (n : Real)
def busemann (γ : Real → M) (x : M) : Real :=
  sInf (Set.range (fun n : ℕ => busemannApprox (I := I) γ n x))

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] in
private theorem edist_real_triangle (x y z : M) :
    (riemannianEDist I x z).toReal ≤
      (riemannianEDist I x y).toReal +
        (riemannianEDist I y z).toReal := by
  have hxy : riemannianEDist I x y ≠ ⊤ :=
    riemannianEDist_ne_top (I := I) x y
  have hyz : riemannianEDist I y z ≠ ⊤ :=
    riemannianEDist_ne_top (I := I) y z
  have htri : riemannianEDist I x z ≤
      riemannianEDist I x y + riemannianEDist I y z :=
    Manifold.riemannianEDist_triangle
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) htri
  rwa [ENNReal.toReal_add hxy hyz] at hreal

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] in
private theorem edist_real_comm (x y : M) :
    (riemannianEDist I x y).toReal =
      (riemannianEDist I y x).toReal := by
  exact congrArg ENNReal.toReal
    (Manifold.riemannianEDist_comm (I := I) (x := x) (y := y))

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem ray_dist_real
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ)
    {s t : Real} (hs : 0 ≤ s) (hst : s ≤ t) :
    (riemannianEDist I (γ s) (γ t)).toReal = t - s := by
  calc
    (riemannianEDist I (γ s) (γ t)).toReal =
        (ENNReal.ofReal (t - s)).toReal :=
      congrArg ENNReal.toReal (hray.edist_eq hs hst)
    _ = t - s := ENNReal.toReal_ofReal (sub_nonneg.mpr hst)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem busemannApprox_antitone
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x : M) :
    Antitone (fun n : ℕ => busemannApprox (I := I) γ n x) := by
  intro n m hnm
  have hnm_real : (n : Real) ≤ (m : Real) := by exact_mod_cast hnm
  have htri := edist_real_triangle (I := I) (γ (m : Real)) (γ (n : Real)) x
  have hdist :
      (riemannianEDist I (γ (m : Real)) (γ (n : Real))).toReal =
        (m : Real) - (n : Real) := by
    rw [edist_real_comm (I := I) (γ (m : Real)) (γ (n : Real))]
    exact ray_dist_real (I := I) hray (Nat.cast_nonneg n) hnm_real
  unfold busemannApprox
  rw [hdist] at htri
  linarith

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem busemannApprox_lower_bound
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x : M) (n : ℕ) :
    -(riemannianEDist I (γ 0) x).toReal ≤
      busemannApprox (I := I) γ n x := by
  have hdist :
      (riemannianEDist I (γ 0) (γ (n : Real))).toReal = (n : Real) := by
    simpa only [sub_zero] using
      ray_dist_real (I := I) hray (le_refl 0) (Nat.cast_nonneg n)
  have htri : (n : Real) ≤
      (riemannianEDist I (γ 0) x).toReal +
        (riemannianEDist I (γ (n : Real)) x).toReal := by
    calc
      (n : Real) =
          (riemannianEDist I (γ 0) (γ (n : Real))).toReal := hdist.symm
      _ ≤ (riemannianEDist I (γ 0) x).toReal +
          (riemannianEDist I x (γ (n : Real))).toReal :=
        edist_real_triangle (I := I) (γ 0) x (γ (n : Real))
      _ = (riemannianEDist I (γ 0) x).toReal +
          (riemannianEDist I (γ (n : Real)) x).toReal := by
        rw [edist_real_comm (I := I) x (γ (n : Real))]
  change -(riemannianEDist I (γ 0) x).toReal ≤
    (riemannianEDist I (γ (n : Real)) x).toReal - (n : Real)
  linarith

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem busemannApprox_bddBelow
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x : M) :
    BddBelow (Set.range (fun n : ℕ => busemannApprox (I := I) γ n x)) := by
  refine ⟨-(riemannianEDist I (γ 0) x).toReal, ?_⟩
  rintro y ⟨n, rfl⟩
  exact busemannApprox_lower_bound (I := I) hray x n

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem busemann_le_approx
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x : M) (n : ℕ) :
    busemann (I := I) γ x ≤ busemannApprox (I := I) γ n x := by
  unfold busemann
  exact csInf_le (busemannApprox_bddBelow (I := I) hray x) ⟨n, rfl⟩

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem tendsto_busemannApprox
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x : M) :
    Tendsto (fun n : ℕ => busemannApprox (I := I) γ n x) atTop
      (nhds (busemann (I := I) γ x)) := by
  unfold busemann
  rw [sInf_range]
  exact tendsto_atTop_ciInf
    (busemannApprox_antitone (I := I) hray x) (busemannApprox_bddBelow (I := I) hray x)

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] in
theorem busemannApprox_dist_le (γ : Real → M) (n : ℕ) (x y : M) :
    |busemannApprox (I := I) γ n x - busemannApprox (I := I) γ n y| ≤
      (riemannianEDist I x y).toReal := by
  have hxy := edist_real_triangle (I := I) (γ (n : Real)) y x
  have hyx := edist_real_triangle (I := I) (γ (n : Real)) x y
  have hcomm := edist_real_comm (I := I) y x
  unfold busemannApprox
  rw [hcomm] at hxy
  rw [abs_le]
  constructor <;> linarith

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem busemann_sub_le
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x y : M) :
    busemann (I := I) γ x - busemann (I := I) γ y ≤
      (riemannianEDist I x y).toReal := by
  have hlim :
      Tendsto
        (fun n : ℕ => busemannApprox (I := I) γ n x -
          busemannApprox (I := I) γ n y) atTop
        (nhds (busemann (I := I) γ x - busemann (I := I) γ y)) :=
    (tendsto_busemannApprox (I := I) hray x).sub
      (tendsto_busemannApprox (I := I) hray y)
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    (abs_le.mp (busemannApprox_dist_le (I := I) γ n x y)).2

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem busemann_dist_le
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x y : M) :
    |busemann (I := I) γ x - busemann (I := I) γ y| ≤
      (riemannianEDist I x y).toReal := by
  rw [abs_le]
  constructor
  · have h := busemann_sub_le (I := I) hray y x
    rw [edist_real_comm (I := I) y x] at h
    linarith
  · exact busemann_sub_le (I := I) hray x y

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem edist_busemann_le_riemannianEDist
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) (x y : M) :
    edist (busemann (I := I) γ x) (busemann (I := I) γ y) ≤
      riemannianEDist I x y := by
  rw [edist_dist, Real.dist_eq,
    ← ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y)]
  exact ENNReal.ofReal_le_ofReal (busemann_dist_le (I := I) hray x y)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem continuous_busemann
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) :
    Continuous (busemann (I := I) γ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, EMetric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_riemannianEDist_lt I x hε] with y hy
  exact (edist_busemann_le_riemannianEDist (I := I) hray y x).trans_lt
    (by rwa [riemannianEDist_comm])

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem busemann_apply_ray
    {g : SmoothRiemannianMetric I M} {p : M} {γ : Real → M}
    (hray : Geodesic.Minimizing.IsMinimizingRay (I := I) g p γ) {s : Real} (hs : 0 ≤ s) :
    busemann (I := I) γ (γ s) = -s := by
  obtain ⟨N, hN⟩ := exists_nat_ge s
  have hconst :
      Tendsto (fun n : ℕ => busemannApprox (I := I) γ n (γ s)) atTop
        (nhds (-s)) := by
    apply tendsto_atTop_of_eventually_const (i₀ := N)
    intro n hn
    have hNn : (N : Real) ≤ (n : Real) := by exact_mod_cast hn
    have hsn : s ≤ (n : Real) := hN.trans hNn
    have hdist :
        (riemannianEDist I (γ (n : Real)) (γ s)).toReal =
          (n : Real) - s := by
      rw [edist_real_comm (I := I) (γ (n : Real)) (γ s)]
      exact ray_dist_real (I := I) hray hs hsn
    unfold busemannApprox
    rw [hdist]
    ring
  exact tendsto_nhds_unique (tendsto_busemannApprox (I := I) hray (γ s)) hconst

end BusemannMetricCore


end Geometry.Comparison.Busemann
end DifferentialGeometry

section BusemannHessian

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def busemannRay (ξ : Metric.sphere (0 : E) 1) : ℝ → Hyperboloid E :=
  geodesicLine origin (0, (ξ : E))
    (by
      rw [DifferentialGeometry.lorentzForm_apply]
      simp)
    (by
      rw [DifferentialGeometry.lorentzForm_apply]
      simp)

@[simp] theorem busemannRay_time (ξ : Metric.sphere (0 : E) 1) (t : ℝ) :
    (busemannRay ξ t).time = Real.cosh t := by
  simp [busemannRay]

@[simp] theorem busemannRay_space (ξ : Metric.sphere (0 : E) 1) (t : ℝ) :
    (busemannRay ξ t).space = Real.sinh t • (ξ : E) := by
  simp [busemannRay]

theorem isometry_busemannRay (ξ : Metric.sphere (0 : E) 1) :
    Isometry (busemannRay ξ) :=
  isometry_geodesicLine _ _ _ _

private theorem inner_le_norm_space (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    inner ℝ x.space (ξ : E) ≤ ‖x.space‖ := by
  have h : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
  simpa only [h, mul_one] using real_inner_le_norm x.space (ξ : E)

private theorem sq_inner_le_sq_norm (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    inner ℝ x.space (ξ : E) ^ 2 ≤ ‖x.space‖ ^ 2 := by
  have h := abs_real_inner_le_norm x.space (ξ : E)
  have hξ : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
  rw [hξ, mul_one] at h
  nlinarith [abs_nonneg (inner ℝ x.space (ξ : E)), sq_abs (inner ℝ x.space (ξ : E))]

theorem pos_time_sub_inner (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    0 < x.time - inner ℝ x.space (ξ : E) := by
  have hi := inner_le_norm_space ξ x
  have ht : ‖x.space‖ < x.time := by
    nlinarith [x.time_sq, x.time_pos, norm_nonneg x.space]
  exact sub_pos.mpr (hi.trans_lt ht)

private theorem one_le_mul_time_add_inner (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    1 ≤ (x.time - inner ℝ x.space (ξ : E)) *
      (x.time + inner ℝ x.space (ξ : E)) := by
  have hs := sq_inner_le_sq_norm ξ x
  have ht : x.time ^ 2 - ‖x.space‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact x.time_sq_sub_inner_self
  nlinarith

private theorem cosh_dist_busemannRay (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E)
    (t : ℝ) :
    Real.cosh (dist x (busemannRay ξ t)) =
      (Real.exp t * (x.time - inner ℝ x.space (ξ : E)) +
        Real.exp (-t) * (x.time + inner ℝ x.space (ξ : E))) / 2 := by
  rw [Hyperboloid.cosh_dist]
  simp only [busemannRay_time, busemannRay_space, real_inner_smul_right]
  rw [Real.cosh_eq, Real.sinh_eq]
  rw [Real.exp_neg]
  field_simp
  ring

private theorem cosh_add_log (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) (t r : ℝ) :
    Real.cosh (t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r) =
      (Real.exp t * (x.time - inner ℝ x.space (ξ : E)) * Real.exp r +
        Real.exp (-t) * (Real.exp r * (x.time - inner ℝ x.space (ξ : E)))⁻¹) / 2 := by
  have hpos := pos_time_sub_inner ξ x
  rw [Real.cosh_eq]
  have h1 : Real.exp (t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r) =
      Real.exp t * (x.time - inner ℝ x.space (ξ : E)) * Real.exp r := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hpos]
  have h2 : Real.exp (-(t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r)) =
      Real.exp (-t) * (Real.exp r * (x.time - inner ℝ x.space (ξ : E)))⁻¹ := by
    rw [show -(t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r) =
      -t + -(Real.log (x.time - inner ℝ x.space (ξ : E))) + -r by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hpos]
    rw [Real.exp_neg]
    field_simp
  rw [h1, h2]

private theorem le_dist_sub_busemannRay (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E)
    (t : ℝ) :
    Real.log (x.time - inner ℝ x.space (ξ : E)) ≤ dist x (busemannRay ξ t) - t := by
  have hpos := pos_time_sub_inner ξ x
  by_cases ht : t + Real.log (x.time - inner ℝ x.space (ξ : E)) ≤ 0
  · linarith [dist_nonneg (x := x) (y := busemannRay ξ t)]
  · have ht' : 0 < t + Real.log (x.time - inner ℝ x.space (ξ : E)) := lt_of_not_ge ht
    have h1 : Real.cosh (t + Real.log (x.time - inner ℝ x.space (ξ : E))) ≤
        Real.cosh (dist x (busemannRay ξ t)) := by
      rw [show t + Real.log (x.time - inner ℝ x.space (ξ : E)) =
        t + Real.log (x.time - inner ℝ x.space (ξ : E)) + 0 by ring]
      rw [cosh_add_log ξ x t 0, cosh_dist_busemannRay]
      norm_num only [Real.exp_zero, mul_one, inv_one, one_mul]
      have hle1 : (x.time - inner ℝ x.space (ξ : E))⁻¹ ≤
          x.time + inner ℝ x.space (ξ : E) := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        simpa [mul_comm] using one_le_mul_time_add_inner ξ x
      have he : 0 < Real.exp (-t) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_left hle1 he.le
      linarith
    have h2 := (Real.cosh_le_cosh.mp h1)
    rw [abs_of_nonneg (le_of_lt ht'), abs_of_nonneg dist_nonneg] at h2
    linarith

private theorem eventually_le_dist_sub_busemannRay (ξ : Metric.sphere (0 : E) 1)
    (x : Hyperboloid E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop,
      dist x (busemannRay ξ t) - t ≤ Real.log (x.time - inner ℝ x.space (ξ : E)) + ε := by
  have hpos := pos_time_sub_inner ξ x
  let C : ℝ := (x.time + inner ℝ x.space (ξ : E)) -
    (Real.exp ε * (x.time - inner ℝ x.space (ξ : E)))⁻¹
  have hC : ∀ᶠ t : ℝ in Filter.atTop,
      |C| + 1 ≤ Real.exp t * ((x.time - inner ℝ x.space (ξ : E)) * (Real.exp ε - 1)) := by
    have hpos' : 0 < (x.time - inner ℝ x.space (ξ : E)) * (Real.exp ε - 1) := by
      have h1 : 1 < Real.exp ε := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr hε
      positivity
    have h := (Real.tendsto_exp_atTop.const_mul_atTop hpos').eventually
      (eventually_ge_atTop (|C| + 1))
    filter_upwards [h] with t ht
    simpa only [mul_comm] using ht
  have ht0 : ∀ᶠ t : ℝ in Filter.atTop,
      0 ≤ t + Real.log (x.time - inner ℝ x.space (ξ : E)) + ε := by
    have h : Tendsto (fun t : ℝ => t + Real.log (x.time - inner ℝ x.space (ξ : E)) + ε)
        Filter.atTop Filter.atTop := by
      simpa only [id_eq, add_assoc] using
        (tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => Real.log (x.time - inner ℝ x.space (ξ : E)) + ε)
            Filter.atTop (nhds (Real.log (x.time - inner ℝ x.space (ξ : E)) + ε)))
    exact h.eventually (eventually_ge_atTop 0)
  have htpos : ∀ᶠ t : ℝ in Filter.atTop, 0 ≤ t := eventually_ge_atTop 0
  filter_upwards [hC, ht0, htpos] with t hCt ht0 htpos
  have hcoshle : Real.cosh (dist x (busemannRay ξ t)) ≤
      Real.cosh (t + Real.log (x.time - inner ℝ x.space (ξ : E)) + ε) := by
    rw [cosh_dist_busemannRay, cosh_add_log ξ x t ε]
    have he : 0 < Real.exp (-t) := Real.exp_pos _
    have he1 : Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hCineq : Real.exp (-t) * C ≤ |C| := by
      calc
        Real.exp (-t) * C ≤ Real.exp (-t) * |C| :=
          mul_le_mul_of_nonneg_left (le_abs_self C) he.le
        _ ≤ 1 * |C| := mul_le_mul_of_nonneg_right he1 (abs_nonneg C)
        _ = |C| := one_mul _
    have hmul : |C| + 1 ≤ Real.exp t *
        ((x.time - inner ℝ x.space (ξ : E)) * (Real.exp ε - 1)) := hCt
    dsimp only [C] at hCineq
    rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hCineq, hmul]
  have h2 := (Real.cosh_le_cosh.mp hcoshle)
  rw [abs_of_nonneg ht0, abs_of_nonneg dist_nonneg] at h2
  linarith

theorem busemannFunction_busemannRay (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemannFunction (busemannRay ξ) x =
      Real.log (x.time - inner ℝ x.space (ξ : E)) := by
  have hlim : Tendsto (fun t : ℝ => dist x (busemannRay ξ t) - t) Filter.atTop
      (nhds (Real.log (x.time - inner ℝ x.space (ξ : E)))) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards with t
      exact lt_of_lt_of_le ha (le_dist_sub_busemannRay ξ x t)
    · intro a ha
      have hε : 0 < (a - Real.log (x.time - inner ℝ x.space (ξ : E))) / 2 := by linarith
      filter_upwards [eventually_le_dist_sub_busemannRay ξ x hε] with t ht
      linarith
  exact tendsto_nhds_unique
    (DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemannFunction_tendsto (isometry_busemannRay ξ) x) hlim

end DifferentialGeometry.Hyperboloid

end

end BusemannHessian

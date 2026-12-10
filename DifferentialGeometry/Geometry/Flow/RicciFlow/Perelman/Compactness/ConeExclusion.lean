module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeExclusion

public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.Compactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [SigmaCompactSpace M] {W : Type*} [MetricSpace W]

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.actual_curvature_scale_bounds
    (Q A d : ℕ → ℝ) (hA : ∀ i, 0 < A i) (hd : ∀ i, 0 ≤ d i)
    (hQ : Tendsto Q atTop atTop)
    (hratio : Tendsto (fun i => A i / Q i) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ i in atTop, c ≤ Q i * d i ^ 2)
    (hupper : ∃ B : ℝ, ∀ᶠ i in atTop, Q i * d i ^ 2 ≤ B) :
    Tendsto A atTop atTop ∧ ∃ B : ℝ,
      ∀ᶠ i in atTop, d i / (1 / Real.sqrt (A i)) ∈ Icc (Real.sqrt (c / 2)) B := by
  have hratio' : ∀ᶠ i in atTop, A i / Q i ∈ Ioo (1 / 2) 2 :=
    hratio.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hcompare : ∀ᶠ i in atTop, Q i / 2 ≤ A i ∧ A i ≤ 2 * Q i := by
    filter_upwards [hratio', hQ.eventually_gt_atTop 0] with i hi hQi
    have hl := (lt_div_iff₀ hQi).mp hi.1
    have hu := (div_lt_iff₀ hQi).mp hi.2
    exact ⟨by linarith only [hl], hu.le⟩
  refine ⟨tendsto_atTop_mono' atTop (hcompare.mono fun _ hi => hi.1)
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hQ), ?_⟩
  obtain ⟨B, hB⟩ := hupper
  refine ⟨Real.sqrt (max 1 (2 * B)) + 1, ?_⟩
  filter_upwards [hcompare, hlower, hB] with i hi hlow hup
  let z := d i / (1 / Real.sqrt (A i))
  have hz : 0 ≤ z := div_nonneg (hd i) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have hzsq : z ^ 2 = A i * d i ^ 2 := by
    dsimp [z]
    rw [one_div, div_inv_eq_mul, mul_pow, Real.sq_sqrt (hA i).le]
    ring
  have hc0 : 0 ≤ c := hc.le
  have hlo : c / 2 ≤ z ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hi.1 (sq_nonneg (d i))
    rw [hzsq]
    nlinarith only [hh, hlow, hc0]
  have hup' : z ^ 2 ≤ 2 * B := by
    have hh := mul_le_mul_of_nonneg_right hi.2 (sq_nonneg (d i))
    rw [hzsq]
    nlinarith only [hh, hup]
  have hroot : z ≤ Real.sqrt (max 1 (2 * B)) :=
    Real.le_sqrt_of_sq_le (hup'.trans (le_max_right _ _))
  change z ∈ Icc (Real.sqrt (c / 2)) (Real.sqrt (max 1 (2 * B)) + 1)
  exact ⟨(Real.sqrt_le_iff).mpr ⟨hz, hlo⟩, by linarith only [hroot]⟩

theorem rescaled_end_cone_exclusion
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    (gW : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    {q0 : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d)
    (x : ℕ → W) (j : ℕ → ℕ) (hj : StrictMono j) (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hratio : Tendsto (fun n => A n / Q (j n)) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ n in atTop, c ≤ Q n * dist (x n : UniformSpace.Completion W) q0 ^ 2)
    (hupper : ∃ B : ℝ, ∀ᶠ n in atTop, Q n * dist (x n : UniformSpace.Completion W) q0 ^ 2 ≤ B)
    (P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (hpath : PathConnectedSpace P.M)
    (tau : ℝ) (htau : 0 < tau)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M))
    (C : ℕ → P.M → W) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith))) (hterminal : S.metric 0 = P.metric)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ)
    (hscalar : metricScalarAt P.metric P.basepoint ≠ 0)
    (hbase : ∀ n, C n P.basepoint = x (j n))
    (r : ℝ) (hr : 0 < r) (hK : IsCompact (riemannianClosedBallOf P.metric P.basepoint r))
    (hcapture : ∀ᶠ n in atTop,
      riemannianClosedBallOf (scaleMetric (A n) (hA n) gW) (x (j n)) (r / 4) ⊆
        (C n) '' riemannianClosedBallOf P.metric P.basepoint r)
    (hdist : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
      ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
        |DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (A n) (hA n) gW) (C n a) (C n b) -
          DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b| < eta) : False := by
  have hupper' : ∃ B : ℝ, ∀ᶠ n in atTop,
      Q (j n) * dist (x (j n) : UniformSpace.Completion W) q0 ^ 2 ≤ B := by
    obtain ⟨B, hB⟩ := hupper
    exact ⟨B, hj.tendsto_atTop hB⟩
  obtain ⟨hAtop, B, hcenter⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.actual_curvature_scale_bounds (fun n => Q (j n)) A
    (fun n => dist (x (j n) : UniformSpace.Completion W) q0) hA (fun _ => dist_nonneg)
    (hQ.comp hj.tendsto_atTop) hratio hc (hj.tendsto_atTop hlower) hupper'
  exact CanonicalNeighborhood.riemannian_rescaled_cone_solution_exclusion gW hWmetric cone (fun n => x (j n)) A hA hAtop (Real.sqrt (c / 2)) B
    (Real.sqrt_pos.mpr (half_pos hc)) hcenter
    P hpath tau htau S C hS hterminal hsec hscalar hbase r hr hK hcapture hdist

end DifferentialGeometry.RicciFlow.Perelman.Compactness

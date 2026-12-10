module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Evaluation
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Restriction
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.Geometry

universe u

private theorem curvDerivNormSq_zero_eq_normSq0S_metricRm04At_threeModel
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (z : M) :
    curvDerivNormSq 0 g z = normSq0S g z 4 (metricRm04At g z) := by
  have h0 : curvCovDeriv (I := ThreeModel) (M := M) g 0 = metricRm04 g := rfl
  rw [curvDerivNormSq, h0, metricRm04_apply]

private theorem curvDerivNormSq_restrictOpen_threeModel
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (U : Opens M) (k : ℕ) (x : U) :
    curvDerivNormSq k (g.restrictOpen U) x = curvDerivNormSq k g (x : M) := by
  have h : curvCovDeriv (g.restrictOpen U) k x = curvCovDeriv g k (x : M) := by
    ext slots
    exact curvCovDeriv_restrictOpen g U k x slots
  unfold curvDerivNormSq
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_restrictOpen_apply, h]

theorem normSq0S_metricRm04At_le_of_local_flow_limit_on_window
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} ThreeModel}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} ThreeModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric ThreeModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph ThreeModel ThreeModel ∞ (φ k j hj)}
    {T : ℝ} {c : ℕ → ℝ} (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric ThreeModel P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-c k) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {K : ℝ} (hbound : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-c k) 0, ∀ x : W k n,
      curvDerivNormSq 0 (h k n s) x ≤ K ^ 2) :
    ∀ s ∈ Ioc (-T) 0, ∀ x : P.M,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (G s) x 4 (metricRm04At (G s) x) ≤ K ^ 2 := by
  intro s hs x
  rw [← curvDerivNormSq_zero_eq_normSq0S_metricRm04At_threeModel]
  obtain ⟨k, hxk⟩ := hVcover x
  obtain ⟨l, hl⟩ := hcT s hs
  set m := max k l with hm
  have hxm : x ∈ V m := hVmono (le_max_left k l) hxk
  have hsm : s ∈ Icc (-c m) 0 :=
    ⟨(neg_le_neg (hcmono (le_max_right k l))).trans hl.le, hs.2⟩
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N m))).and
      (hfψ.eventually (hbound m)))
  let seq : ℕ → SmoothRiemannianMetric ThreeModel (V m) := fun i =>
    localPullMetric (h m (f (ψ (i + i0))) s) (φ m (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
      (hφ m (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
  have hconvU : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts seq ((G s).restrictOpen (V m))
      (P.metric.restrictOpen (V m)) := by
    intro K' hK' p η hη
    obtain ⟨j₀, hj₀⟩ := hconv m K' hK' p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ (i + i0) (by omega)
    exact hb s hsm
  have hKs : IsCompact ({⟨x, hxm⟩} : Set (V m)) := isCompact_singleton
  have hlim := (hconvU _ hKs 2).tendsto_normSq_metricRm04At hKs (mem_singleton _)
  have hterm : ∀ i, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (seq i) ⟨x, hxm⟩ 4
      (metricRm04At (seq i) ⟨x, hxm⟩) ≤ K ^ 2 := by
    intro i
    have h1 := (hi0 (i + i0) (by omega)).2 s hsm
      (φ m (ψ (i + i0)) (hi0 (i + i0) (by omega)).1 ⟨x, hxm⟩)
    rw [← curvDerivNormSq_localPullMetric (h m (f (ψ (i + i0))) s)
      (φ m (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
      (hφ m (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
      0 ⟨x, hxm⟩, curvDerivNormSq_zero_eq_normSq0S_metricRm04At_threeModel] at h1
    exact h1
  have hle := le_of_tendsto hlim (Eventually.of_forall hterm)
  rw [← curvDerivNormSq_zero_eq_normSq0S_metricRm04At_threeModel, curvDerivNormSq_restrictOpen_threeModel] at hle
  exact hle

end DifferentialGeometry.Geometry

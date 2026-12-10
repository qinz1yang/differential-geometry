module

public import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Refl
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm
open DifferentialGeometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem restrictOpen_scaleMetric {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] (g : SmoothRiemannianMetric I N) {c : ℝ} (hc : 0 < c)
    (U : TopologicalSpace.Opens N) :
    (scaleMetric c hc g).restrictOpen U = scaleMetric c hc (g.restrictOpen U) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rfl

theorem exists_shifted_buffered_maps_at_scale {N : Type*} [MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : SmoothRiemannianMetric I N) (gSeq : ∀ i, SmoothRiemannianMetric I (M i)) (n : N)
    (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hC1 : ∀ r : ℝ, 0 < r → ∃ i₀ : ℕ, ∃ hsub : ∀ k,
      ((⟨Metric.ball n r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens N) : Set N) ⊆
        (j (k + i₀)).source,
      ∀ C : Set (⟨Metric.ball n r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens N),
        IsCompact C → MetricCPConvergenceOn C 1
          (fun k => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (j (k + i₀)) _ (hsub k) (gSeq (k + i₀)))
          (g.restrictOpen _) (g.restrictOpen _))
    {R : ℝ} (hR : 0 < R) :
    ∃ i₀ : ℕ, ∃ hsub : ∀ k,
      ((⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ : TopologicalSpace.Opens N) : Set N) ⊆
        (j (k + i₀)).source,
      ∃ hU : Nonempty (⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ : TopologicalSpace.Opens N),
      (∀ k, ((openSubtypePartialDiffeomorph I _ hU).trans (j (k + i₀))).source = univ) ∧
      (∀ k (x : (⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ : TopologicalSpace.Opens N))
          (v w : TangentSpace I x),
        (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2)
          (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (j (k + i₀)) _ (hsub k) (gSeq (k + i₀)))).inner
            x v w =
          (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (gSeq (k + i₀))).inner
            (((openSubtypePartialDiffeomorph I _ hU).trans (j (k + i₀))) x)
            (mfderiv I I ((openSubtypePartialDiffeomorph I _ hU).trans (j (k + i₀))) x v)
            (mfderiv I I ((openSubtypePartialDiffeomorph I _ hU).trans (j (k + i₀))) x w)) ∧
      (∀ C : Set (⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ : TopologicalSpace.Opens N),
        IsCompact C → MetricCPConvergenceOn C 1
          (fun k => scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2)
            (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (j (k + i₀)) _ (hsub k) (gSeq (k + i₀))))
          ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).restrictOpen _)
          ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).restrictOpen _)) ∧
      Metric.closedBall n (10 * R) ⊆
        ((⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ : TopologicalSpace.Opens N) : Set N) := by
  obtain ⟨i₀, hsub, hconv⟩ := hC1 (11 * R) (by positivity)
  set U : TopologicalSpace.Opens N := ⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ with hUdef
  have hU : Nonempty U := ⟨⟨n, Metric.mem_ball_self (by positivity)⟩⟩
  have hc : 0 < R⁻¹ ^ 2 := pow_pos (inv_pos.mpr hR) 2
  refine ⟨i₀, hsub, hU, fun k => ?_, fun k x v w => ?_, fun C hC => ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, openSubtypePartialDiffeomorph_source]
    refine eq_univ_of_forall fun x => ⟨mem_univ x, hsub k x.2⟩
  · have hfun : (((openSubtypePartialDiffeomorph I U hU).trans (j (k + i₀))) : U → M (k + i₀)) =
        (j (k + i₀) : N → M (k + i₀)) ∘ Subtype.val := rfl
    have hjd : MDifferentiableAt I I (j (k + i₀) : N → M (k + i₀)) (x : N) :=
      (j (k + i₀)).mdifferentiableAt (by decide) (hsub k x.2)
    have hvd : MDifferentiableAt I I (Subtype.val : U → N) x :=
      (contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by decide)
    have hmf : ∀ u : TangentSpace I x,
        mfderiv I I (((openSubtypePartialDiffeomorph I U hU).trans (j (k + i₀))) : U → M (k + i₀))
          x u = mfderiv I I (j (k + i₀) : N → M (k + i₀)) (x : N) u := by
      intro u
      rw [hfun, mfderiv_comp x hjd hvd, ContinuousLinearMap.comp_apply,
        mfderiv_subtype_val_apply]
    rw [scaleMetric_inner, scaleMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner, hmf v,
      hmf w]
    rfl
  · rw [restrictOpen_scaleMetric g hc U]
    exact metricCPConvOn_scale_all (R⁻¹ ^ 2) hc hC 1 _ _ _ (hconv C hC)
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    change dist x n < 11 * R
    linarith

theorem identity_buffered_maps_at_scale {N : Type*} [MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (g : SmoothRiemannianMetric I N) (n : N) {R : ℝ} (hR : 0 < R) :
    ∃ hU : Nonempty (⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ : TopologicalSpace.Opens N),
      ((openSubtypePartialDiffeomorph I _ hU).trans
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) N)).source = univ ∧
      Metric.closedBall n (10 * R) ⊆ Metric.ball n (11 * R) := by
  obtain ⟨i₀, -, hU, hsrc, -, -, hball⟩ := exists_shifted_buffered_maps_at_scale (M := fun _ => N)
    g (fun _ => g) n (fun _ => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) N)
    (fun r _ => ⟨0, fun _ => subset_univ _, fun C _ => by
      intro ε hε
      refine ⟨0, fun k _ => ?_⟩
      simp only [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_refl]
      rw [metricDerivNormSupOn_self]
      exact hε⟩) hR
  exact ⟨hU, hsrc i₀, hball⟩

end DifferentialGeometry.Geometry.Metric.Convergence

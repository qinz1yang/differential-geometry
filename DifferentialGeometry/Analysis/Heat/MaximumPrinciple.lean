module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Connection.Laplacian.Trivial
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Operator.HessianExtrema
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter SignType
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace Matrix

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma sndFDeriv_apply_self_nonpos_of_isLocalMax
    {ftilde : E → ℝ} {y₀ : E} (hf_max : IsLocalMax ftilde y₀)
    (hf_C2 : ContDiffAt ℝ 2 ftilde y₀) (v : E) :
    (fderiv ℝ (fderiv ℝ ftilde) y₀ v) v ≤ 0 :=
  IsLocalMax.iteratedFDeriv_two_apply_self_nonpos hf_max hf_C2 v

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacian_nonpos_at_max
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x_max : M} (h_max : ∀ x : M, f x ≤ f x_max) :
    ΔG (I := I) g ⟨_, hf⟩ x_max ≤ 0 := by
  have hf2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x_max :=
    hf.contMDiffAt.of_le (by norm_num)
  have hmax : IsLocalMax f x_max := Filter.Eventually.of_forall h_max
  have hraw := IsLocalMax.rawBundleConnLap_trivial_nonpos (I := I) g hf2
    BoundarylessManifold.isInteriorPoint hmax
  rw [DifferentialGeometry.Geometry.Connection.rawBundleConnLap_trivial_eq_laplacian
    (I := I) g hf2] at hraw
  rwa [DifferentialGeometry.Geometry.Operator.laplacian_levi_eq (I := I) g hf x_max] at hraw

section MaxPrinciple

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem weak_maximum_principle_of_closed
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (u : ℝ → M → ℝ)
    (hu_smooth : ∀ t : ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (Du : ℝ → M → ℝ)
    (h_t_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasDerivAt (fun s : ℝ => u s x) (Du t x) t)
    (h_ineq : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      Du t x ≤ ΔG (I := I) g ⟨u t, hu_smooth t⟩ x)
    (h_initial : ∀ x : M, u 0 x ≤ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : M, u t x ≤ 0 := by
  classical
  let G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := fun _ => g
      connection := fun _ => DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
      metricCompatible := fun _ =>
        DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
          (I := I) g }
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : M, 0 ≤ -u t x := by
    refine DifferentialGeometry.Analysis.Parabolic.strict_barrier_nonnegative_of_positive_time_interior
      (I := I) (M := M) G T (fun _ _ => 0) (fun t x => -u t x) ?_ ?_ ?_ ?_ ?_ ?_
    · have hneg : ContinuousOn (fun p : ℝ × M => -u p.1 p.2)
          (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
        continuous_neg.comp_continuousOn hu_cont
      simpa [DifferentialGeometry.Analysis.Parabolic.spacetimeSlab] using hneg
    · intro x
      exact neg_nonneg.mpr (h_initial x)
    · intro t ht x
      exact ((h_t_diff t ht x).neg.differentiableAt).differentiableWithinAt
    · intro t ht x
      exact ((hu_smooth t).neg.contMDiffAt.mdifferentiableAt (by simp))
    · intro t ht x
      simpa using gradientFun_mdiffAt (I := I) g ((hu_smooth t).neg) x
    · intro t ht x _hwneg
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) T) t :=
        (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ⟨ht.1.le, ht.2.le⟩
      have hu_time : DifferentiableWithinAt ℝ (fun s : ℝ => u s x) (Set.Icc (0 : ℝ) T) t :=
        (h_t_diff t ht x).differentiableAt.differentiableWithinAt
      have hu_space : ∀ y : M, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
        fun y => (hu_smooth t).contMDiffAt.mdifferentiableAt (by simp)
      have hu_grad : MDiffAt (T% fun y : M =>
          gradientFun (I := I) (G.metric t) (u t) y) x := by
        simpa using gradientFun_mdiffAt (I := I) g (hu_smooth t) x
      have hop_u : DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift
          (I := I) G T (fun _ _ => 0) u t x =
          Du t x - ΔG (I := I) g ⟨u t, hu_smooth t⟩ x := by
        unfold DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift
        rw [DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift_zero_drift]
        rw [DifferentialGeometry.Geometry.Curvature.heatOperator_eq_laplacianAt]
        rw [DifferentialGeometry.Geometry.Operator.laplacianAt_eq_delta
          (I := I) G t (hu_smooth t) rfl x]
        rw [(h_t_diff t ht x).hasDerivWithinAt.derivWithin huniq]
      have hPu : DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift
          (I := I) G T (fun _ _ => 0) u t x ≤ 0 := by
        rw [hop_u]
        linarith [h_ineq t ht x]
      have hPw : DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift
          (I := I) G T (fun _ _ => 0) (fun s y => -u s y) t x =
          -DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift
            (I := I) G T (fun _ _ => 0) u t x := by
        have h := DifferentialGeometry.Analysis.Parabolic.parabolic_const_sub
          (I := I) G T (fun _ _ => 0) u 0 t x huniq hu_time hu_space hu_grad
        simpa [zero_sub] using h
      rw [hPw]
      exact neg_nonneg.mpr hPu
  intro t ht x
  exact neg_nonneg.mp (hnonneg t ht x)

end MaxPrinciple

end HeatEquation
end Analysis
end DifferentialGeometry

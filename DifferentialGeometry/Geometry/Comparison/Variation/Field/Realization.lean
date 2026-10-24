import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Bijective.ChartCoverBijective
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartLocalPicard
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartOverlapUniqueness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities
import DifferentialGeometry.Geometry.Exponential.Defs
import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
import DifferentialGeometry.Geometry.Geodesic.Flow.CrossVectorFieldReduction
import DifferentialGeometry.Geometry.Comparison.Variation.EndpointParallel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.PrescribedVelocityHomotopy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

open Bundle Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hM : IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_var_fix_ends
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) (V : Real → E) (a b : Real)
    (hV : ContMDiff 𝓘(Real, Real) I.tangent (8 : Nat)
      (fun t => (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) (V t) :
          TangentBundle I M)))
    (hVa : V a = 0) (hVb : V b = 0) :
    ∃ f : Real → Real → M,
      IsSmoothVariation (I := I) f ∧
      (∀ t, f 0 t = gamma t) ∧
      (∀ t ∈ uIcc a b,
        (mfderiv 𝓘(Real, Real) I (fun u => f u t) 0 1 : E) = V t) ∧
      (∀ u, f u a = gamma a) ∧
      (∀ u, f u b = gamma b) := by
  classical
  let R : Real := |a| + |b| + 1
  let chi : ContDiffBump (0 : Real) :=
    { rIn := R, rOut := R + 1,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let W : Real → E := fun t => chi t • V t
  have hW : ContMDiff 𝓘(Real, Real) I.tangent (8 : Nat)
      (fun t => (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) (W t) :
          TangentBundle I M)) := by
    change ∀ t, ContMDiffAt 𝓘(Real, Real) I.tangent (8 : Nat)
      (fun t => (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) (W t) :
          TangentBundle I M)) t
    intro t
    exact DifferentialGeometry.Geometry.Riemannian.Variation.ContMDiffAt.smul_tangentBundleAlong
      (gamma := gamma) (a := fun t : Real => chi t) (V := V) (t := t) (n := (8 : WithTop ℕ∞))
      (chi.contDiff.contMDiff.contMDiffAt.of_le
        (by norm_num : (8 : WithTop ℕ∞) ≤ ∞)) (hV.contMDiffAt)
  have hWc : IsCompact (closure {t : Real | W t ≠ 0}) := by
    have hsupp0 : Function.support W ⊆ Function.support chi := by
      intro t ht
      simp only [Function.mem_support] at ht ⊢
      intro hchi
      exact ht (by simp only [W, hchi, zero_smul])
    have hsupp : {t : Real | W t ≠ 0} ⊆ tsupport chi :=
      fun t ht => subset_closure (hsupp0 ht)
    have hchic : IsCompact (tsupport chi) := chi.hasCompactSupport.isCompact
    exact hchic.of_isClosed_subset isClosed_closure
      (closure_minimal hsupp hchic.isClosed)
  obtain ⟨F, hF, hF0, hFv, hstat⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_homotopy_with_prescribed_initial_velocity
      (g := g) (n := (8 : ℕ∞)) hW hWc
  let f : Real → Real → M := fun s t => F (s, t)
  have hf : IsSmoothVariation (I := I) f := by
    change ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat) F
    exact hF
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro t
    exact hF0 t
  · intro t ht
    have htmem : t ∈ Metric.closedBall (0 : Real) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have htmin : min a b ≤ t := by
        rcases mem_uIcc.mp ht with h | h
        · exact le_trans (min_le_left a b) h.1
        · exact le_trans (min_le_right a b) h.1
      have htmax : t ≤ max a b := by
        rcases mem_uIcc.mp ht with h | h
        · exact le_trans h.2 (le_max_right a b)
        · exact le_trans h.2 (le_max_left a b)
      have hmin : -(|a| + |b|) ≤ t := by
        have h : -(|a| + |b|) ≤ min a b := by
          rcases le_total a b with h | h
          · rw [min_eq_left h]
            nlinarith [neg_abs_le a, abs_nonneg b]
          · rw [min_eq_right h]
            nlinarith [neg_abs_le b, abs_nonneg a]
        linarith
      have hmax : t ≤ |a| + |b| := by
        have h : max a b ≤ |a| + |b| := by
          rcases le_total a b with h | h
          · rw [max_eq_right h]
            nlinarith [le_abs_self b, abs_nonneg a]
          · rw [max_eq_left h]
            nlinarith [le_abs_self a, abs_nonneg b]
        linarith
      have htabs : |t| ≤ |a| + |b| := abs_le.mpr ⟨hmin, hmax⟩
      change |t| ≤ |a| + |b| + 1
      linarith
    have hchi1 : chi t = 1 := chi.one_of_mem_closedBall htmem
    have hWt : W t = V t := by simp only [W, hchi1, one_smul]
    change (mfderiv 𝓘(Real, Real) I (fun s => F (s, t)) 0 (1 : Real) : E) = V t
    simpa only [hWt] using hFv t
  · intro u
    have hWa : W a = 0 := by
      change chi a • V a = 0
      rw [hVa, smul_zero]
    simpa only [f] using hstat a hWa u
  · intro u
    have hWb : W b = 0 := by
      change chi b • V b = 0
      rw [hVb, smul_zero]
    simpa only [f] using hstat b hWb u

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

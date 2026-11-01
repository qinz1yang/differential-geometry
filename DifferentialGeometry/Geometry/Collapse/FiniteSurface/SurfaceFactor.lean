import DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting.SplittingRow
import DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting.FiniteLimitSplitting
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.ExactSplitting

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "P" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

local instance nezero_finrank_euclidean_three_splittingFactor :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; decide⟩

theorem finrank_euclidean_three_sub_one :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ = 2 := by
  rw [finrank_euclideanSpace_fin, Module.finrank_self]

section Kernel

variable {N W : Type*} [MetricSpace N] [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)] [IsRiemannianManifold 𝓘(ℝ, E3) N]
  [CompleteSpace N] [MetricSpace W] {r : ℕ∞}

theorem surfaceFactor_of_exactSplitting [ConnectedSpace N] [CompactSpace W]
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((r : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    {D : ℝ} (hD : ∀ a b : W, dist a b ≤ D) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hr hnorm e
    letI := splittingFactor_isManifold_one G hr hnorm e
    Module.finrank ℝ E3 - Module.finrank ℝ ℝ = 2 ∧
    CompactSpace {x : N // (e x).fst = 0} ∧ ConnectedSpace {x : N // (e x).fst = 0} ∧
    (∀ z z' : {x : N // (e x).fst = 0}, dist z z' ≤ D) ∧
    (𝓘(ℝ, P)).Boundaryless ∧
    IsManifold 𝓘(ℝ, P) ((r : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
    (letI : RiemannianBundle (TangentSpace 𝓘(ℝ, P) : {x : N // (e x).fst = 0} → Type _) :=
      ⟨(inducedMetric G hr hnorm e).toRiemannianMetric⟩
     IsRiemannianManifold 𝓘(ℝ, P) {x : N // (e x).fst = 0}) ∧
    (∀ (z : {x : N // (e x).fst = 0}) (v w : TangentSpace 𝓘(ℝ, P) z),
      0 ≤ (inducedMetric G hr hnorm e).sectionalCurvature z v w) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) ((r : ℕ∞ω) + 2)
      (splittingProductDiffeomorph G hr hnorm e) ∧
    ContMDiff 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) ((r : ℕ∞ω) + 2)
      (splittingProductDiffeomorph G hr hnorm e).symm ∧
    (∀ (p : ℝ × {x : N // (e x).fst = 0})
      (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) p),
      G.inner (splittingProductDiffeomorph G hr hnorm e p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) (splittingProductDiffeomorph G hr hnorm e) p v)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) (splittingProductDiffeomorph G hr hnorm e) p w) =
      inner ℝ v.1 w.1 + (inducedMetric G hr hnorm e).inner p.2 v.2 w.2) := by
  let _ : ChartedSpace P {x : N // (e x).fst = 0} :=
    splittingFactorChartedSpace G hr hnorm e
  let _ : IsManifold 𝓘(ℝ, P) 1 {x : N // (e x).fst = 0} :=
    splittingFactor_isManifold_one G hr hnorm e
  have hreg := exactSplitting_regularity G hr hnorm e
  let φ : W ≃ᵢ {x : N // (e x).fst = 0} := splittingFactorEquiv e
  have hdiam : ∀ z z' : {x : N // (e x).fst = 0}, dist z z' ≤ D := by
    intro z z'
    exact (φ.symm.dist_eq z z') ▸ hD (φ.symm z) (φ.symm z')
  exact ⟨finrank_euclidean_three_sub_one, φ.toHomeomorph.compactSpace,
    hreg.2.2.2.2.2.2.2.2.1 inferInstance, hdiam, inferInstance, hreg.2.1,
    hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hsec,
    hreg.2.2.2.2.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2.2.2.2.2.1,
    hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Kernel

section FiniteLimit

variable {N W : Type*} [MetricSpace N] [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N]
  [MetricSpace W]

def finiteMetricReindex (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _) :=
  { G with
    contMDiff := by
      have h : ((K - 1 : ℕ) : ℕ∞ω) = (((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1 := by
        have hk : K - 1 = (K - 2) + 1 := by omega
        rw [hk]
        push_cast
        rfl
      exact h ▸ G.contMDiff }

theorem finiteMetricReindex_inner (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) (x : N) :
    (finiteMetricReindex K hK G).inner x = G.inner x := rfl

theorem finiteMetricReindex_enorm (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) :
    letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
    ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((finiteMetricReindex K hK G).inner x v v)) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  intro x v
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

theorem surfaceFactor_of_finite_limit [ProperSpace N] [ConnectedSpace N] [CompactSpace W]
    (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hRiem : letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) :=
        ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E3) N)
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    {D : ℝ} (hD : ∀ a b : W, dist a b ≤ D) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
    letI := splittingFactorChartedSpace (finiteMetricReindex K hK G) (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK)
      (finiteMetricReindex_enorm K hK G) e
    letI := splittingFactor_isManifold_one (finiteMetricReindex K hK G) (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK)
      (finiteMetricReindex_enorm K hK G) e
    CompactSpace {x : N // (e x).fst = 0} ∧ ConnectedSpace {x : N // (e x).fst = 0} ∧
    (∀ z z' : {x : N // (e x).fst = 0}, dist z z' ≤ D) ∧
    IsManifold 𝓘(ℝ, P) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
    (∀ (z : {x : N // (e x).fst = 0}) (v w : TangentSpace 𝓘(ℝ, P) z),
      0 ≤ (inducedMetric (finiteMetricReindex K hK G) (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK)
        (finiteMetricReindex_enorm K hK G) e).sectionalCurvature z v w) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
      (splittingProductDiffeomorph (finiteMetricReindex K hK G) (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK)
        (finiteMetricReindex_enorm K hK G) e) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) N := hRiem
  let _ := splittingFactorChartedSpace (finiteMetricReindex K hK G) (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK)
    (finiteMetricReindex_enorm K hK G) e
  let _ := splittingFactor_isManifold_one (finiteMetricReindex K hK G) (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK)
    (finiteMetricReindex_enorm K hK G) e
  have hsec' : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x),
      0 ≤ (finiteMetricReindex K hK G).sectionalCurvature x v w := fun x v w => hsec x v w
  obtain ⟨-, hc, hconn, hdiam, -, hZm, -, hnn, hΨ, -, -⟩ :=
    surfaceFactor_of_exactSplitting (finiteMetricReindex K hK G) (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK)
      (finiteMetricReindex_enorm K hK G) hsec' hD e
  exact ⟨hc, hconn, hdiam, hZm, hnn, hΨ⟩

end FiniteLimit

end DifferentialGeometry.Geometry.Collapse

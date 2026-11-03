module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RelativeShaveExit
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RelativeShaveSteps
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftGeneral
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem relShift_hypothesis_of_sectional_nonneg
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hconv : IsTotallyConvexFinite g C) :
    ∀ (x : M) (L : ℝ), ∃ ρ > 0, ∀ p : TangentBundle I M, dist x p.proj < ρ →
      g.inner p.proj p.snd p.snd = 1 → ∀ w : E, g.inner p.proj w w = 1 → g.inner p.proj w p.snd = 0 →
        ∃ ξ : ℝ → E, ξ 0 = w ∧
          (∀ t ∈ Icc 0 L, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
            g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) ∧
          (∀ T ∈ Icc 0 L,
            (∀ t ∈ Icc 0 T, (g.geodesicFlow p t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) →
            w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) p.proj →
            ∀ t ∈ Icc 0 T,
              ξ t ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) (g.geodesicFlow p t).proj) ∧
          ∀ h ∈ Ico 0 ρ, ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L,
            dist (g.expMap (⟨(g.geodesicFlow p t₁).proj, h • ξ t₁⟩ : TangentBundle I M))
              (g.expMap (⟨(g.geodesicFlow p t₂).proj, h • ξ t₂⟩ : TangentBundle I M)) ≤
                |t₁ - t₂| := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have hZ := isEmbeddedSliceOfOrder_maxSliceLocusOfOrder g hr2 hnorm hconv
  have htg := isTotallyGeodesicFinite_maxSliceLocusOfOrder g hr2 hnorm hconv
  intro x L
  obtain ⟨ρ, hρ, hb⟩ := exists_transverse_shift_lipschitz_prefix g hr hnorm hsec x L
  refine ⟨ρ, hρ, fun p hxp hp w hw hwp => ?_⟩
  obtain ⟨ξ, hξ0, -, -, hξu, hξL, hξZ⟩ := hb p hxp hp w hw hwp
  exact ⟨ξ, hξ0, fun t _ => hξu t, fun T hT hγ hwZ => hξZ r hr _ _ hZ htg T hT hγ hwZ, hξL⟩

theorem exists_relative_orthogonal_shift_of_sectional_nonneg [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) :
    ∀ x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, ∃ ρ > 0,
      ∀ y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, dist x y < ρ → ∀ u w : E,
      g.inner y u u = 1 → g.inner y w w = 1 → g.inner y u w = 0 →
      u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C →
      ∀ h ∈ Ico 0 ρ, infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M))
          (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤ infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) :=
  fun _ hx => exists_relative_orthogonal_shift_of_transverseShift g (le_trans (by norm_num) hr) hnorm
    hsec hCcl hconv (relShift_hypothesis_of_sectional_nonneg g hr hnorm hsec hconv) hx

theorem infDist_relBoundaryOfOrder_step_of_sectional_nonneg [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {x : M}
    (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {u : E} (hu : g.inner x u u = 1)
    (huT : u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x)
    (hfoot : g.expMap (⟨x, infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
      relBoundaryOfOrder I (r : ℕ∞ω) C)
    {e : E} (he : g.inner x e e = 1) (heT : e ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), infDist (g.expMap (⟨x, h • e⟩ : TangentBundle I M))
        (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤
      infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) - h * g.inner x u e :=
  infDist_relBoundaryOfOrder_step_of_shift g (le_trans (by norm_num) hr) hnorm hsec hCcl hconv
    (exists_relative_orthogonal_shift_of_sectional_nonneg g hr hnorm hsec hCcl hconv) hx hu huT hfoot
    he heT

end DifferentialGeometry.Geometry.FiniteSoul

end

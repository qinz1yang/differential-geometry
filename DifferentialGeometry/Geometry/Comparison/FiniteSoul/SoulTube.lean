module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalTubeApplications
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulFlag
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

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_finite_soul_strict_outward_tube_data [NeZero (Module.finrank ℝ E)]
    [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧ IsTotallyConvexFinite g S ∧
      IsEmbeddedSliceOfOrder I (r : ℕ∞ω) (maxSliceDimOfOrder I (r : ℕ∞ω) S) S ∧
      relBoundaryOfOrder I (r : ℕ∞ω) S = ∅ ∧
      maxSliceDimOfOrder I (r : ℕ∞ω) S < Module.finrank ℝ E ∧ IsTotallyGeodesicFinite g S ∧
      (∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
        ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0) ∧
      ∃ ε > 0, ∃ ψ : M → TangentBundle I M,
        ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ {x | infDist x S < ε} ∧
        (∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
          Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S) ∧
        (∀ v ∈ normalSetFinite g S, Real.sqrt (g.inner v.proj v.snd v.snd) < ε →
          ψ (g.expMap v) = v ∧ infDist (g.expMap v) S = Real.sqrt (g.inner v.proj v.snd v.snd)) ∧
        (∀ s ∈ S, ψ s = (⟨s, 0⟩ : TangentBundle I M)) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => infDist x S)
          {x | 0 < infDist x S ∧ infDist x S < ε} ∧
        ContMDiffOn I I ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => (ψ x).proj) {x | infDist x S < ε} ∧
        (∀ x, infDist x S < ε → (ψ x).proj ∈ S ∧ dist x (ψ x).proj = infDist x S) := by
  obtain ⟨S, hSne, hSc, hSconn, hconv, hslice, hrel, hdim, htg, hout⟩ :=
    exists_finite_soul_strict_outward g hr hnorm hsec
  obtain ⟨ε, hε, ψ, hψs, hψ, hψexp, hψS, hdS, hfoot, hfootS⟩ :=
    exists_normalTube_finite_foot g (le_trans (by norm_num) hr) hnorm hSc hSne hslice
  exact ⟨S, hSne, hSc, hSconn, hconv, hslice, hrel, hdim, htg, hout, ε, hε, ψ, hψs, hψ, hψexp,
    hψS, hdS, hfoot, hfootS⟩

theorem exists_finite_soul_strict_outward_tube [NeZero (Module.finrank ℝ E)] [NoncompactSpace M]
    [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧ IsTotallyConvexFinite g S ∧
      IsEmbeddedSliceOfOrder I (r : ℕ∞ω) (maxSliceDimOfOrder I (r : ℕ∞ω) S) S ∧
      maxSliceDimOfOrder I (r : ℕ∞ω) S < Module.finrank ℝ E ∧ IsTotallyGeodesicFinite g S ∧
      (∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
        ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0) ∧
      ∃ ε > 0, ∃ ψ : M → TangentBundle I M,
        ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ {x | infDist x S < ε} ∧
        (∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
          Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S) ∧
        (∀ v ∈ normalSetFinite g S, Real.sqrt (g.inner v.proj v.snd v.snd) < ε →
          ψ (g.expMap v) = v ∧ infDist (g.expMap v) S = Real.sqrt (g.inner v.proj v.snd v.snd)) ∧
        (∀ s ∈ S, ψ s = (⟨s, 0⟩ : TangentBundle I M)) := by
  obtain ⟨S, hSne, hSc, hSconn, hconv, hslice, -, hdim, htg, hout, ε, hε, ψ, hψs, hψ, hψexp,
    hψS, -⟩ := exists_finite_soul_strict_outward_tube_data g hr hnorm hsec
  exact ⟨S, hSne, hSc, hSconn, hconv, hslice, hdim, htg, hout, ε, hε, ψ, hψs, hψ, hψexp, hψS⟩

end DifferentialGeometry.Geometry.FiniteSoul

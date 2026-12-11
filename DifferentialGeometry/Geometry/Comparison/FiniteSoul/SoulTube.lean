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

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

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

theorem exists_finite_soul_strict_outward_tube_dim_three [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧
      relBoundaryOfOrder I (r : ℕ∞ω) S = ∅ ∧ maxSliceDimOfOrder I (r : ℕ∞ω) S ≤ 2 ∧
      (∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
        ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0) ∧
      ∃ ε > 0, ∃ ψ : M → TangentBundle I M,
        (∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
          Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => infDist x S)
          {x | 0 < infDist x S ∧ infDist x S < ε} := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨S, hSne, hSc, hSconn, -, -, hrel, hd, -, hout, ε, hε, ψ, -, hψ, -, -, hdS, -⟩ :=
    exists_finite_soul_strict_outward_tube_data g hr hnorm hsec
  exact ⟨S, hSne, hSc, hSconn, hrel, by omega, hout, ε, hε, ψ, hψ, hdS⟩

theorem infDist_eq_sqrt_tube [NeZero (Module.finrank ℝ E)] [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) :
    ∃ S : Set M, IsCompact S ∧ ∃ ε > 0, ∃ ψ : M → TangentBundle I M,
      ∀ x, infDist x S < ε → (ψ x).proj ∈ S ∧
        (ψ x = (⟨(ψ x).proj, 0⟩ : TangentBundle I M) ↔ x ∈ S) ∧
        g.inner (ψ x).proj (ψ x).snd (ψ x).snd = infDist x S ^ 2 := by
  obtain ⟨S, -, hSc, -, -, -, -, -, -, -, ε, hε, ψ, -, hψ, -, hψS, -, -, hfootS⟩ :=
    exists_finite_soul_strict_outward_tube_data g hr hnorm hsec
  refine ⟨S, hSc, ε, hε, ψ, fun x hx => ⟨(hfootS x hx).1, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩⟩
  · obtain ⟨-, hexp, -⟩ := hψ x hx
    have hx' : g.expMap (⟨(ψ x).proj, 0⟩ : TangentBundle I M) = x := by rw [← h]; exact hexp
    rw [g.expMap_zero (le_trans (by norm_num) hr)] at hx'
    rw [← hx']
    exact (hfootS x hx).1
  · rw [hψS x h]
  · obtain ⟨-, -, hlen⟩ := hψ x hx
    have h0 : 0 ≤ g.inner (ψ x).proj (ψ x).snd (ψ x).snd := by
      by_cases hw : (ψ x).snd = 0
      · rw [hw]; simp
      · exact (g.pos _ _ hw).le
    rw [← hlen, Real.sq_sqrt h0]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

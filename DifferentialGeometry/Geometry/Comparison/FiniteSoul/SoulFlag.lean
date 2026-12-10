module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RelativeShaveDrop
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulStrictOutward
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

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.Soul (rayExhaustion lipschitzWith_rayExhaustion
  rayExhaustion_self)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_soul_flag_of_isCompact [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) :
    ∀ (n : ℕ) (C : Set M), maxSliceDimOfOrder I (r : ℕ∞ω) C = n → IsCompact C → C.Nonempty →
      IsTotallyConvexFinite g C →
      ∃ S ⊆ C, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvexFinite g S ∧
        relBoundaryOfOrder I (r : ℕ∞ω) S = ∅ ∧
        ∀ q ∈ C, q ∉ S → ∃ v : E, g.inner q v v = 1 ∧
          ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0 := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn hCc hCne hconv
    by_cases hB : (relBoundaryOfOrder I (r : ℕ∞ω) C).Nonempty
    · have hdrop := maxSliceDimOfOrder_argmax_lt g hr hnorm hsec hCc hconv hB
      dsimp only at hdrop
      obtain ⟨hC₁ne, hC₁c, hC₁conv, -, hlt⟩ := hdrop
      set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
      set C₁ := {x ∈ C | ∀ y ∈ C, infDist y B ≤ infDist x B} with hC₁def
      obtain ⟨S, hSC₁, hSne, hSc, hSconv, hSB, hout⟩ :=
        ih (maxSliceDimOfOrder I (r : ℕ∞ω) C₁) (hn ▸ hlt) C₁ rfl hC₁c hC₁ne hC₁conv
      have hSC : S ⊆ C := fun x hx => (hSC₁ hx).1
      refine ⟨S, hSC, hSne, hSc, hSconv, hSB, fun q hqC hqS => ?_⟩
      by_cases hq₁ : q ∈ C₁
      · exact hout q hq₁ hqS
      · refine exists_unit_strict_outward_of_lt g hr2 hnorm hconv hSC hSc.isClosed hSne
          (φ := fun x => -infDist x B) (lipschitz_infDist_pt B).neg
          (fun p ℓ _ hmaps => (concaveOn_infDist_relBoundaryOfOrder_geodesicFlow g hr hnorm hsec
            hCc.isClosed hconv p ℓ hmaps).neg) hqC hqS fun s hs => ?_
        have hnot : ¬ ∀ y ∈ C, infDist y B ≤ infDist q B := fun h => hq₁ ⟨hqC, h⟩
        push Not at hnot
        obtain ⟨y, hyC, hy⟩ := hnot
        have hsy := (hSC₁ hs).2 y hyC
        change -infDist s B < -infDist q B
        linarith
    · refine ⟨C, subset_rfl, hCne, hCc, hconv, not_nonempty_iff_eq_empty.1 hB,
        fun q hq hqS => absurd hq hqS⟩

theorem exists_finite_soul_strict_outward [NeZero (Module.finrank ℝ E)] [NoncompactSpace M]
    [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧ IsTotallyConvexFinite g S ∧
      IsEmbeddedSliceOfOrder I (r : ℕ∞ω) (maxSliceDimOfOrder I (r : ℕ∞ω) S) S ∧
      relBoundaryOfOrder I (r : ℕ∞ω) S = ∅ ∧
      maxSliceDimOfOrder I (r : ℕ∞ω) S < Module.finrank ℝ E ∧ IsTotallyGeodesicFinite g S ∧
      ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
        ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0 := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  obtain ⟨o⟩ : Nonempty M := inferInstance
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have : SigmaCompactSpace M := inferInstance
  set C₀ : Set M := {x | rayExhaustion o x ≤ 0} with hC₀def
  obtain ⟨hC₀c, hC₀conv⟩ := isCompact_isTotallyConvexFinite_rayExhaustion_sublevel g hr2 hnorm hsec o 0
  have hoC₀ : o ∈ C₀ := by
    change rayExhaustion o o ≤ 0
    rw [rayExhaustion_self]
  obtain ⟨S, hSC₀, hSne, hSc, hSconv, hSB, hout⟩ :=
    exists_soul_flag_of_isCompact g hr hnorm hsec _ C₀ rfl hC₀c ⟨o, hoC₀⟩ hC₀conv
  have hSeq : maxSliceLocusOfOrder I (r : ℕ∞ω) S = S := relBoundaryOfOrder_eq_empty_iff.1 hSB
  have hslice : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) (maxSliceDimOfOrder I (r : ℕ∞ω) S) S := by
    have h := isEmbeddedSliceOfOrder_maxSliceLocusOfOrder g hr2 hnorm hSconv
    rwa [hSeq] at h
  have htg : IsTotallyGeodesicFinite g S := by
    have h := isTotallyGeodesicFinite_maxSliceLocusOfOrder g hr2 hnorm hSconv
    rwa [hSeq] at h
  have hdim : maxSliceDimOfOrder I (r : ℕ∞ω) S < Module.finrank ℝ E := by
    by_contra hge
    push Not at hge
    have heq : maxSliceDimOfOrder I (r : ℕ∞ω) S = Module.finrank ℝ E :=
      le_antisymm (maxSliceDimOfOrder_le S) hge
    have hint := maxSliceLocusOfOrder_eq_interior g hr2 hnorm hSconv heq
    rw [hSeq] at hint
    have hopen : IsOpen S := by rw [hint]; exact isOpen_interior
    have huniv : S = univ := (IsClopen.eq_univ ⟨hSc.isClosed, hopen⟩ hSne)
    exact noncompact_univ M (huniv ▸ hSc)
  refine ⟨S, hSne, hSc, ⟨hSne, hSconv.isPreconnected_of_finite hr2 hnorm⟩, hSconv, hslice, hSB, hdim,
    htg, fun q hqS => ?_⟩
  by_cases hqC₀ : q ∈ C₀
  · exact hout q hqC₀ hqS
  · refine exists_unit_strict_outward_of_lt g hr2 hnorm (isTotallyConvexFinite_univ g)
      (subset_univ S) hSc.isClosed hSne (φ := rayExhaustion o) (lipschitzWith_rayExhaustion o)
      (fun p ℓ _ _ => (convexOn_rayExhaustion_geodesicFlow g hr2 hnorm hsec o p).subset
        (subset_univ _) (convex_Icc 0 ℓ)) (mem_univ q) hqS fun s hs => ?_
    have hs0 : rayExhaustion o s ≤ 0 := hSC₀ hs
    have hq0 : ¬ rayExhaustion o q ≤ 0 := hqC₀
    push Not at hq0
    linarith

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end

section SoulFlagApplications

public section

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_finite_soul_strict_outward_dim_three [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧ IsTotallyConvexFinite g S ∧
      IsEmbeddedSliceOfOrder I (r : ℕ∞ω) (maxSliceDimOfOrder I (r : ℕ∞ω) S) S ∧
      relBoundaryOfOrder I (r : ℕ∞ω) S = ∅ ∧ maxSliceDimOfOrder I (r : ℕ∞ω) S ≤ 2 ∧
      IsTotallyGeodesicFinite g S ∧
      ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
        ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨S, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_finite_soul_strict_outward g hr hnorm hsec
  exact ⟨S, h1, h2, h3, h4, h5, h6, by omega, h8, h9⟩

theorem exists_finite_soul_strict_outward_dim_le_one [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvexFinite g S ∧
      relBoundaryOfOrder I (r : ℕ∞ω) S = ∅ ∧ maxSliceDimOfOrder I (r : ℕ∞ω) S ≤ 1 ∧
      ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
        ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨S, h1, h2, -, h4, -, h6, h7, -, h9⟩ := exists_finite_soul_strict_outward g hr hnorm hsec
  exact ⟨S, h1, h2, h4, h6, by omega, h9⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end

end

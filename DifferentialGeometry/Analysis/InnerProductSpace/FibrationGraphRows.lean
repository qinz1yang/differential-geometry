module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import DifferentialGeometry.Analysis.Calculus.GraphCoverage
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectedGraphRank
public import DifferentialGeometry.Analysis.ParameterSelection.AcyclicBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Analysis

section FC06

variable {V F K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem graph_projection_surjective_and_norm_bounds_of_approximation (G : F →L[ℝ] K) (T : F →L[ℝ] WithLp 2 (F × K))
    (hgraph : ∀ z, T z = WithLp.toLp 2 (z, G z)) {b ℓ a e : ℝ} (hT : ‖T‖ ≤ b)
    (L : V →L[ℝ] F) (hL : ‖L‖ ≤ ℓ) (ha : 0 < a) (hLadj : ∀ z, a * ‖z‖ ≤ ‖L.adjoint z‖)
    (D : V →L[ℝ] WithLp 2 (F × K)) (herror : ‖D - T.comp L‖ ≤ e) (he : e < a) :
    let P := T.range.orthogonalProjectionOnto.comp D
    Function.Surjective P ∧ ‖D - T.range.subtypeL.comp P‖ ≤ e ∧
      ∀ v ∈ P.kerᗮ, (a - e) * ‖v‖ ≤ ‖P v‖ ∧ ‖P v‖ ≤ (b * ℓ + e) * ‖v‖ := by
  have hTlower : ∀ z, ‖z‖ ≤ ‖T z‖ := by
    intro z
    have h := WithLp.norm_fst_le (x := T z)
    rw [hgraph z] at h ⊢
    exact h
  exact ContinuousLinearMap.projected_range_surjective_of_approximation T L D ha he hLadj
    hTlower hT hL herror

end FC06

section FC25

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem fc25_row (h : E → V) (X : Set (WithLp 2 (E × V))) (x : WithLp 2 (E × V)) (hx : x ∈ X)
    {R B e : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hreg : ∀ u ∈ closedBall x.fst R, ContDiffAt ℝ 2 (fun w => WithLp.toLp 2 (w, h w)) u)
    (hsecond : ∀ u ∈ closedBall x.fst R,
      ‖iteratedFDeriv ℝ 2 (fun w => WithLp.toLp 2 (w, h w)) u‖ ≤ B)
    (hforward : ∀ y ∈ X ∩ closedBall x R, dist y (WithLp.toLp 2 (y.fst, h y.fst)) ≤ e)
    (hbackward : ∀ u ∈ closedBall x.fst R,
      ∃ xu ∈ X, xu.fst = u ∧ dist xu (WithLp.toLp 2 (u, h u)) ≤ e) :
    hausdorffDist (X ∩ closedBall x R)
      ((fun v => x + fderiv ℝ (fun w => WithLp.toLp 2 (w, h w)) x.fst v) '' (univ : Set E) ∩
        closedBall x R) ≤ 3 * (2 * e + B * R ^ 2 / 2) := by
  have h' := DifferentialGeometry.MetricGeometry.hausdorffDist_graph_tangent_closedBall_le
    (fun w => WithLp.toLp 2 (w, h w)) (WithLp.fstL 2 ℝ E V) (fun z => WithLp.norm_fst_le (x := z))
    (fun u => by simp) X x hx hR hB he (by simpa using hreg) (by simpa using hsecond)
    (by simpa using hforward)
    (fun u hu => by
      obtain ⟨xu, hxu, -, hd⟩ := hbackward u (by simpa using hu)
      exact ⟨xu, hxu, hd⟩)
  simpa using h'

end FC25

section FC46

open ParameterSelection

theorem exists_positive_choice_of_acyclic_bounds {ι : Type*} [Finite ι] {r : ι → ι → Prop}
    (hr : ∀ i, ¬ Relation.TransGen r i i) (A : ∀ i, (∀ j, r j i → ℝ) → Set ℝ)
    (hA : ∀ i (v : ∀ j, r j i → ℝ), (∀ j hj, 0 < v j hj) →
      (∃ U : Finset ℝ, (∀ b ∈ U, 0 < b) ∧ A i v = {x | 0 < x ∧ ∀ b ∈ U, x < b}) ∨
      (∃ L : Finset ℝ, A i v = {x | 0 < x ∧ ∀ b ∈ L, b < x}) ∨
      (∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ Ioo lo hi ⊆ A i v)) :
    ∃ f : ι → ℝ, (∀ i, 0 < f i) ∧ ∀ i, f i ∈ A i (fun j _ => f j) := by
  refine exists_positive_parameters_of_acyclic hr A fun i v hv => ?_
  rcases hA i v hv with ⟨U, hU, hUA⟩ | ⟨L, hLA⟩ | ⟨lo, hi, hlo, hlohi, hI⟩
  · exact Or.inl ⟨U, hU, hUA.ge⟩
  · refine Or.inr (Or.inr (exists_pos_mem_of_lower_bounds (insert 0 L) ?_))
    intro x hx
    rw [hLA]
    exact ⟨hx 0 (Finset.mem_insert_self 0 L), fun b hb => hx b (Finset.mem_insert_of_mem hb)⟩
  · exact Or.inr (Or.inr ⟨(lo + hi) / 2, hI ⟨by linarith, by linarith⟩,
      mem_Ioi.mpr (by linarith)⟩)

end FC46

end DifferentialGeometry.Analysis

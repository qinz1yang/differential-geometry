module

public import DifferentialGeometry.Topology.Compactness.SublevelComponents
public import DifferentialGeometry.Topology.Morse.CriticalExtrema
public import DifferentialGeometry.Topology.Morse.ExtremumIndex
public import DifferentialGeometry.Topology.Morse.Rearrangement.NegDual

public section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

theorem exists_index_zero_mem_connectedComponentIn_lt
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | f x ≤ a})
    (hnd : ∀ p, f p < a → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    {x : M} (hx : f x < a) :
    ∃ p ∈ connectedComponentIn {y | f y < a} x,
      IsLocalMin f p ∧ IsCriticalPointAt I f p ∧
        sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0 := by
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨p, hp, _, hmin⟩ := hf.continuous.exists_isLocalMin_mem_connectedComponentIn_lt ha hx
  have hpc := isCriticalPointAt_of_isLocalMin (I := I) hmin BoundarylessManifold.isInteriorPoint
  have hpa : f p < a := connectedComponentIn_subset {y | f y < a} x hp
  exact ⟨p, hp, hmin, hpc, minimum_morse_index_eq_zero hf (hnd p hpa hpc) hmin⟩

private theorem sigPos_add_sigNeg_eq_finrank_of_separatingLeft (Q : QuadraticForm ℝ E)
    (hQ : (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft) :
    sigPos Q + sigNeg Q = Module.finrank ℝ E := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (𝕜 := ℝ) (Q := Q)
  have hrad : Q.radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_associated, ← LinearMap.separatingLeft_iff_ker_eq_bot]
    exact hQ
  rw [hrad, finrank_bot, add_zero] at h
  exact h

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem sigNeg_neg_chartHessianAt_eq_zero_iff {f : M → ℝ} {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) :
    sigNeg (chartHessianAt (fun y => -f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0 ↔
      sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) =
        Module.finrank ℝ E := by
  let Q := chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)
  change sigNeg (chartHessianAt (fun y => -f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0 ↔
    sigNeg Q = Module.finrank ℝ E
  have hneg : chartHessianAt (fun y => -f ((extChartAt I p).symm y)) (extChartAt I p p) = -Q :=
    Rearrangement.chartHessianAt_neg _ _
  have hsum : sigPos Q + sigNeg Q = Module.finrank ℝ E :=
    sigPos_add_sigNeg_eq_finrank_of_separatingLeft Q hnd.2
  rw [hneg, sigNeg_neg]
  omega

theorem exists_embedding_connectedComponents_lt_index_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | f x ≤ a})
    (hnd : ∀ p, f p < a → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p) :
    ∃ ι : ConnectedComponents {x : M // f x < a} ↪
        {p : M // f p < a ∧ IsCriticalPointAt I f p ∧
          sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0},
      ∀ C, ConnectedComponents.mk (⟨(ι C).val, (ι C).property.1⟩ : {x : M // f x < a}) = C := by
  classical
  have hex (C : ConnectedComponents {x : M // f x < a}) :
      ∃ p : {p : M // f p < a ∧ IsCriticalPointAt I f p ∧
          sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0},
        ConnectedComponents.mk (⟨p.val, p.property.1⟩ : {x : M // f x < a}) = C := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨p, hp, _, hpc, hpindex⟩ :=
      exists_index_zero_mem_connectedComponentIn_lt hf ha hnd x.property
    have hpU : f p < a := connectedComponentIn_subset {y | f y < a} x.val hp
    refine ⟨⟨p, hpU, hpc, hpindex⟩, ?_⟩
    rw [connectedComponentIn_eq_image (F := {y | f y < a}) (x := x.val) x.property] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have hqeq : q = (⟨p, hpU⟩ : {y : M // f y < a}) := Subtype.ext hqp
    rw [hqeq] at hq
    exact ConnectedComponents.coe_eq_coe'.mpr hq
  choose ι hι using hex
  refine ⟨⟨ι, ?_⟩, hι⟩
  intro C D hCD
  have hp : (⟨(ι C).val, (ι C).property.1⟩ : {x : M // f x < a}) =
      ⟨(ι D).val, (ι D).property.1⟩ :=
    Subtype.ext (congrArg (fun p : {p : M // f p < a ∧ IsCriticalPointAt I f p ∧
      sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0} =>
        p.val) hCD)
  exact (hι C).symm.trans ((congrArg ConnectedComponents.mk hp).trans (hι D))

theorem isPreconnected_lt_of_subsingleton_index_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | f x ≤ a})
    (hnd : ∀ p, f p < a → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    (hzero : {p | f p < a ∧ IsCriticalPointAt I f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0}.Subsingleton) :
    IsPreconnected {x | f x < a} := by
  by_cases hne : ({x | f x < a} : Set M).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp, _, hpc, hpindex⟩ := exists_index_zero_mem_connectedComponentIn_lt hf ha hnd hx
    have hpeq : connectedComponentIn {y | f y < a} x = {y | f y < a} := by
      apply Subset.antisymm (connectedComponentIn_subset _ _)
      intro y hy
      obtain ⟨q, hq, _, hqc, hqindex⟩ :=
        exists_index_zero_mem_connectedComponentIn_lt hf ha hnd hy
      have hqp : q = p := hzero
        ⟨connectedComponentIn_subset {z | f z < a} y hq, hqc, hqindex⟩
        ⟨connectedComponentIn_subset {z | f z < a} x hp, hpc, hpindex⟩
      rw [hqp] at hq
      have heq := (connectedComponentIn_eq hp).trans ((connectedComponentIn_eq hq).symm)
      rw [heq]
      exact mem_connectedComponentIn hy
    rw [← hpeq]
    exact isPreconnected_connectedComponentIn
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

theorem exists_index_finrank_mem_connectedComponentIn_gt
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | a ≤ f x})
    (hnd : ∀ p, a < f p → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    {x : M} (hx : a < f x) :
    ∃ p ∈ connectedComponentIn {y | a < f y} x,
      IsLocalMax f p ∧ IsCriticalPointAt I f p ∧
        sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) =
          Module.finrank ℝ E := by
  have hnd' : ∀ p, -f p < -a → IsCriticalPointAt I (fun y => -f y) p →
      IsNondegenerateCriticalPointAt I (fun y => -f y) p := by
    intro p hp hc
    exact (Rearrangement.isNondegenerateCriticalPointAt_neg_iff I f p).mpr
      (hnd p (by simpa only [neg_lt_neg_iff] using hp)
        ((Rearrangement.isCriticalPointAt_neg_iff I f p).1 hc))
  obtain ⟨p, hp, hmin, hpc, hpindex⟩ :=
    exists_index_zero_mem_connectedComponentIn_lt (f := fun y => -f y) hf.neg
      (by simpa only [neg_le_neg_iff] using ha) hnd' (by simpa only [neg_lt_neg_iff] using hx)
  have hpp : p ∈ connectedComponentIn {y | a < f y} x := by
    simpa only [neg_lt_neg_iff] using hp
  have hpa : a < f p := connectedComponentIn_subset {y | a < f y} x hpp
  refine ⟨p, hpp, ?_, (Rearrangement.isCriticalPointAt_neg_iff I f p).1 hpc, ?_⟩
  · simpa only [neg_neg] using hmin.neg
  · exact (sigNeg_neg_chartHessianAt_eq_zero_iff (hnd p hpa
      ((Rearrangement.isCriticalPointAt_neg_iff I f p).1 hpc))).1 hpindex

theorem isPreconnected_gt_of_subsingleton_index_finrank
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | a ≤ f x})
    (hnd : ∀ p, a < f p → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    (hmax : {p | a < f p ∧ IsCriticalPointAt I f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) =
        Module.finrank ℝ E}.Subsingleton) :
    IsPreconnected {x | a < f x} := by
  have hnd' : ∀ p, -f p < -a → IsCriticalPointAt I (fun y => -f y) p →
      IsNondegenerateCriticalPointAt I (fun y => -f y) p := by
    intro p hp hc
    exact (Rearrangement.isNondegenerateCriticalPointAt_neg_iff I f p).mpr
      (hnd p (by simpa only [neg_lt_neg_iff] using hp)
        ((Rearrangement.isCriticalPointAt_neg_iff I f p).1 hc))
  have hzero : Set.Subsingleton {p | -f p < -a ∧ IsCriticalPointAt I (fun y => -f y) p ∧
      sigNeg (chartHessianAt (fun y => -f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0} := by
    intro p hp q hq
    have hp' : a < f p := by simpa only [neg_lt_neg_iff] using hp.1
    have hq' : a < f q := by simpa only [neg_lt_neg_iff] using hq.1
    have hcp : IsCriticalPointAt I f p := (Rearrangement.isCriticalPointAt_neg_iff I f p).1 hp.2.1
    have hcq : IsCriticalPointAt I f q := (Rearrangement.isCriticalPointAt_neg_iff I f q).1 hq.2.1
    exact hmax ⟨hp', hcp, (sigNeg_neg_chartHessianAt_eq_zero_iff (hnd p hp' hcp)).1 hp.2.2⟩
      ⟨hq', hcq, (sigNeg_neg_chartHessianAt_eq_zero_iff (hnd q hq' hcq)).1 hq.2.2⟩
  have hconn := isPreconnected_lt_of_subsingleton_index_zero (f := fun y => -f y) hf.neg
    (by simpa only [neg_le_neg_iff] using ha) hnd' hzero
  simpa only [neg_lt_neg_iff] using hconn

end DifferentialGeometry.Topology.Morse

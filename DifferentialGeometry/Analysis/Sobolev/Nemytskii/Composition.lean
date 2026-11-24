module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Hom.ContinuousEvalConst
public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Topology.ContinuousMap.CompactRange
public import DifferentialGeometry.Topology.MetricSpace.DenseExtension

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {E H Y X : Type*}
variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
variable [PseudoMetricSpace H] [CompleteSpace H]
variable [MetricSpace Y] [CompleteSpace Y] [Zero Y]
variable [PseudoMetricSpace X] [LocallyCompactSpace X]

omit [CompleteSpace H] [Zero Y] in
private theorem exists_nemytskii_ball_data
    (e : E → H) (he : DenseRange e)
    (A : H → C(M, X)) (hA : Continuous A)
    (B : Y → C(M, ℝ)) (hB : Continuous B)
    (F : X → ℝ) {U : Set X} (hF : ContinuousOn F U) (hU : IsOpen U)
    (u0 : H) (hu0 : range (A u0) ⊆ U)
    (f : E → Y)
    (hbound : ∀ (K : Set X) (c0 : H) (r : ℝ), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧
      ∀ S T : E, (∀ x, A (e S) x ∈ K) → (∀ x, A (e T) x ∈ K) →
      e S ∈ Metric.ball c0 r → e T ∈ Metric.ball c0 r →
      dist (f S) (f T) ≤ C * dist (e S) (e T))
    (hagree : ∀ S : E, (∀ x, A (e S) x ∈ U) →
      ∀ x, B (f S) x = F (A (e S) x)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∃ N : Metric.ball u0 r → Y,
      LipschitzWith C N ∧
      (∀ u ∈ Metric.ball u0 r, range (A u) ⊆ U) ∧
      (∀ (u : H) (hu : u ∈ Metric.ball u0 r) (x : M),
        B (N ⟨u, hu⟩) x = F (A u x)) ∧
      ∀ (S : E) (hS : e S ∈ Metric.ball u0 r), N ⟨e S, hS⟩ = f S := by
  classical
  obtain ⟨K, hK, hKU, hball⟩ :=
    hA.continuousAt.exists_isCompact_range_subset hU hu0
  obtain ⟨r, hr, hrange⟩ := Metric.eventually_nhds_iff.mp hball
  obtain ⟨C, hC, hboundC⟩ := hbound K u0 r hK hKU
  let Bball := Metric.ball u0 r
  have hRange (S : E) (hS : e S ∈ Bball) : ∀ x, A (e S) x ∈ K :=
    fun x => hrange hS (mem_range_self x)
  let f' : (e ⁻¹' Bball) → Y := fun S => f S.1
  have hf' (S T : e ⁻¹' Bball) :
      edist (f' S) (f' T) ≤ ENNReal.ofReal C *
        edist (Bball.restrictPreimage e S) (Bball.restrictPreimage e T) := by
    have h := hboundC S.1 T.1 (hRange S.1 S.2) (hRange T.1 T.2) S.2 T.2
    simpa [edist_dist, Subtype.dist_eq, ENNReal.ofReal_mul hC] using
      ENNReal.ofReal_le_ofReal h
  have heB : DenseRange (Bball.restrictPreimage e) :=
    he.restrictPreimage_of_isOpen Metric.isOpen_ball
  obtain ⟨N, hN, hNe⟩ := heB.exists_lipschitz_extension f' hf'
  refine ⟨r, hr, Real.toNNReal C, N, hN, ?_, ?_, ?_⟩
  · intro u hu
    exact (hrange hu).trans hKU
  · intro u hu x
    have hleft : Continuous (fun v : Bball => B (N v) x) :=
      (continuous_eval_const x).comp (hB.comp hN.continuous)
    have hright : Continuous (fun v : Bball => F (A v x)) := by
      apply hF.comp_continuous
      · exact ((continuous_eval_const x).comp hA).comp continuous_subtype_val
      · intro v
        exact hKU (hrange v.2 (mem_range_self x))
    refine heB.induction_on ⟨u, hu⟩
      (p := fun b : Bball => B (N b) x = F (A b x))
      (isClosed_eq hleft hright) ?_
    intro S
    rw [hNe]
    dsimp only [f']
    change B (f S.1) x = F (A (e S.1) x)
    exact hagree S.1 (fun x => hKU (hRange S.1 S.2 x)) x
  · intro S hS
    exact hNe ⟨S, hS⟩

omit [CompleteSpace H] [Zero Y] in
theorem exists_lipschitzWith_nemytskii
    (e : E → H) (he : DenseRange e)
    (A : H → C(M, X)) (hA : Continuous A)
    (B : Y → C(M, ℝ)) (hB : Continuous B)
    (F : X → ℝ) {U : Set X} (hF : ContinuousOn F U) (hU : IsOpen U)
    (u0 : H) (hu0 : range (A u0) ⊆ U)
    (f : E → Y)
    (hbound : ∀ (K : Set X) (c0 : H) (r : ℝ), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧
      ∀ S T : E, (∀ x, A (e S) x ∈ K) → (∀ x, A (e T) x ∈ K) →
      e S ∈ Metric.ball c0 r → e T ∈ Metric.ball c0 r →
      dist (f S) (f T) ≤ C * dist (e S) (e T))
    (hagree : ∀ S : E, (∀ x, A (e S) x ∈ U) →
      ∀ x, B (f S) x = F (A (e S) x)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∃ N : Metric.ball u0 r → Y,
      LipschitzWith C N ∧
      (∀ u ∈ Metric.ball u0 r, range (A u) ⊆ U) ∧
      (∀ (u : H) (hu : u ∈ Metric.ball u0 r) (x : M),
        B (N ⟨u, hu⟩) x = F (A u x)) ∧
      ∀ (S : E) (hS : e S ∈ Metric.ball u0 r), N ⟨e S, hS⟩ = f S := by
  exact exists_nemytskii_ball_data e he A hA B hB F hF hU u0 hu0 f hbound hagree

omit [CompleteSpace H] in
theorem exists_continuous_nemytskii
    (e : E → H) (he : DenseRange e)
    (A : H → C(M, X)) (hA : Continuous A)
    (B : Y → C(M, ℝ)) (hB : Continuous B) (hBinj : Function.Injective B)
    (F : X → ℝ) {U : Set X} (hF : ContinuousOn F U) (hU : IsOpen U)
    (f : E → Y)
    (hbound : ∀ (K : Set X) (c0 : H) (r : ℝ), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧
      ∀ S T : E, (∀ x, A (e S) x ∈ K) → (∀ x, A (e T) x ∈ K) →
      e S ∈ Metric.ball c0 r → e T ∈ Metric.ball c0 r →
      dist (f S) (f T) ≤ C * dist (e S) (e T))
    (hagree : ∀ S : E, (∀ x, A (e S) x ∈ U) →
      ∀ x, B (f S) x = F (A (e S) x)) :
    ∃ N : H → Y,
      ContinuousOn N {u : H | range (A u) ⊆ U} ∧
      (∀ u : H, range (A u) ⊆ U → ∀ x : M, B (N u) x = F (A u x)) ∧
      (∀ u : H, range (A u) ⊆ U → ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
        (∀ v ∈ Metric.ball u r, range (A v) ⊆ U) ∧
        LipschitzOnWith C N (Metric.ball u r)) ∧
      (∀ S : E, range (A (e S)) ⊆ U → N (e S) = f S) := by
  classical
  let D (u : H) (hu : range (A u) ⊆ U) :=
    Classical.choice (Nonempty.intro
      (exists_nemytskii_ball_data e he A hA B hB F hF hU u hu f hbound hagree))
  let N : H → Y := fun u =>
    if hu : range (A u) ⊆ U then
      (D u hu).choose_spec.2.choose_spec.choose
        ⟨u, Metric.mem_ball_self (D u hu).choose_spec.1⟩
    else 0
  have hN_eval (u : H) (hu : range (A u) ⊆ U) :
      ∀ x : M, B (N u) x = F (A u x) := by
    dsimp only [N]
    rw [dite_eq_left hu]
    exact (D u hu).choose_spec.2.choose_spec.choose_spec.2.2.1 u
      (Metric.mem_ball_self (D u hu).choose_spec.1)
  have hN_core (S : E) (hSU : range (A (e S)) ⊆ U) : N (e S) = f S := by
    dsimp only [N]
    rw [dite_eq_left hSU]
    exact (D (e S) hSU).choose_spec.2.choose_spec.choose_spec.2.2.2 S
      (Metric.mem_ball_self (D (e S) hSU).choose_spec.1)
  have hN_agree (u : H) (hu : range (A u) ⊆ U) :
      ∀ (v : H) (hv : v ∈ Metric.ball u (D u hu).choose),
        N v = (D u hu).choose_spec.2.choose_spec.choose ⟨v, hv⟩ := by
    intro v hv
    apply hBinj
    apply ContinuousMap.ext
    intro x
    rw [hN_eval v ((D u hu).choose_spec.2.choose_spec.choose_spec.2.1 v hv),
      (D u hu).choose_spec.2.choose_spec.choose_spec.2.2.1 v hv]
  have hN_cont : ContinuousOn N {u : H | range (A u) ⊆ U} := by
    intro u hu
    have hmem := Metric.ball_mem_nhds u (D u hu).choose_spec.1
    let g : H → Y := fun v =>
      if hv : v ∈ Metric.ball u (D u hu).choose then
        (D u hu).choose_spec.2.choose_spec.choose ⟨v, hv⟩ else 0
    have hg : ContinuousOn g (Metric.ball u (D u hu).choose) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have heq : (Metric.ball u (D u hu).choose).domRestrict g =
          (D u hu).choose_spec.2.choose_spec.choose := by
        funext v
        change (if hv : (v : H) ∈ Metric.ball u (D u hu).choose then
          (D u hu).choose_spec.2.choose_spec.choose ⟨v, hv⟩ else 0) =
          (D u hu).choose_spec.2.choose_spec.choose v
        rw [dite_eq_left v.property]
      rw [heq]
      exact (D u hu).choose_spec.2.choose_spec.choose_spec.1.continuous
    have hgu : ContinuousAt g u :=
      (hg u (Metric.mem_ball_self (D u hu).choose_spec.1)).continuousAt hmem
    have hEq : N =ᶠ[𝓝 u] g := by
      filter_upwards [hmem] with v hv
      change N v = (if h : v ∈ Metric.ball u (D u hu).choose then
        (D u hu).choose_spec.2.choose_spec.choose ⟨v, h⟩ else 0)
      rw [dite_eq_left hv]
      exact hN_agree u hu v hv
    exact (hgu.congr hEq.symm).continuousWithinAt
  refine ⟨N, hN_cont, hN_eval, ?_, hN_core⟩
  intro u hu
  refine ⟨(D u hu).choose, (D u hu).choose_spec.1,
    (D u hu).choose_spec.2.choose,
    (D u hu).choose_spec.2.choose_spec.choose_spec.2.1, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro v hv w hw
  rw [hN_agree u hu v hv, hN_agree u hu w hw]
  simpa [Subtype.dist_eq] using
    (D u hu).choose_spec.2.choose_spec.choose_spec.1.dist_le_mul ⟨v, hv⟩ ⟨w, hw⟩

end DifferentialGeometry.Analysis.Sobolev

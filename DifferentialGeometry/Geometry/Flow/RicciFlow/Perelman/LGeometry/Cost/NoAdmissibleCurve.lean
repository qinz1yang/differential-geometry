import Mathlib
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.TwoPieceSplicing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.CurveConnectivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.CurveSplice

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Bundle Set
open scoped ContDiff Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
theorem exists_lC1_join
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a c b : Real) (hac : a < c) (hcb : c < b)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (alpha beta : Real → M)
    (halpha : ContMDiffOn (modelWithCornersSelf Real Real) I 1 alpha
      (Icc a c))
    (hbeta : ContMDiffOn (modelWithCornersSelf Real Real) I 1 beta
      (Icc c b))
    (hnode : alpha c = beta c) :
    ∃ gamma : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 gamma ∧
        gamma a = alpha a ∧ gamma b = beta b := by
  have _ : IsSolutionOn (I := I) S := hS
  have _ : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular := hreg
  let _ : I.Boundaryless := inferInstance
  exact DifferentialGeometry.exists_contMDiffOn_join (I := I) (M := M)
    (α := alpha) (β := beta) (a := a) (c := c) (b := b)
    hac hcb halpha hbeta hnode

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
theorem exists_lC1_move
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (b : Real) (hb : 0 < b)
    (hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular)
    (p : M) {K : Set E} (hK : Convex Real K)
    (hKtar : K ⊆ (extChartAt I p).target) {q q0 : E}
    (hq : q ∈ K) (hq0 : q0 ∈ K)
    (alpha : Real → M)
    (halpha : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha)
    (hstart : alpha 0 = x)
    (hend : alpha b = (extChartAt I p).symm q) :
    ∃ gamma : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 gamma ∧
        gamma 0 = x ∧ gamma b = (extChartAt I p).symm q0 := by
  have _ : IsSolutionOn (I := I) S := hS
  have _ : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := hreg
  let R : Set M := {y : M | ∃ γ : Real → M,
    ContMDiff (modelWithCornersSelf Real Real) I 1 γ ∧ γ 0 = x ∧ γ 1 = y}
  have hRclopen : IsClopen R :=
    ⟨DifferentialGeometry.isClosed_setOf_exists_contMDiff_curve (I := I) (x := x),
      DifferentialGeometry.isOpen_setOf_exists_contMDiff_curve (I := I) (x := x)⟩
  let alpha1 : Real → M := fun t => alpha (b * t)
  have halpha1 : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha1 := by
    exact halpha.comp (contDiff_const.mul contDiff_id).contMDiff
  have halpha10 : alpha1 0 = x := by
    change alpha (b * 0) = x
    rw [mul_zero, hstart]
  have halpha11 : alpha1 1 = (extChartAt I p).symm q := by
    change alpha (b * 1) = (extChartAt I p).symm q
    rw [mul_one, hend]
  have hqR : (extChartAt I p).symm q ∈ R :=
    ⟨alpha1, halpha1, halpha10, halpha11⟩
  let S : Set M := (extChartAt I p).symm '' K
  have hSpre : IsPreconnected S :=
    hK.isPreconnected.image _ ((continuousOn_extChartAt_symm (I := I) p).mono hKtar)
  have hSR : (S ∩ R).Nonempty :=
    ⟨(extChartAt I p).symm q, ⟨⟨q, hq, rfl⟩, hqR⟩⟩
  have hSsub : S ⊆ R := hSpre.subset_isClopen hRclopen hSR
  have hq0R : (extChartAt I p).symm q0 ∈ R := hSsub ⟨q0, hq0, rfl⟩
  obtain ⟨gamma, hgamma, hgamma0, hgamma1⟩ := hq0R
  let delta : Real → M := fun t => gamma (t / b)
  refine ⟨delta, ?_, ?_, ?_⟩
  · exact hgamma.comp (by
      rw [contMDiff_iff_contDiff]
      fun_prop)
  · change gamma (0 / b) = x
    rw [zero_div, hgamma0]
  · change gamma (b / b) = (extChartAt I p).symm q0
    rw [div_self hb.ne', hgamma1]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
theorem lCost_zero_no_curve
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x y : M) (b : Real) (hb : 0 < b)
    (hno : ¬ ∃ alpha : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 alpha ∧
        alpha 0 = x ∧ alpha b = y) :
    lCost S T x y (b ^ 2) = 0 := by
  unfold lCost
  have hempty : {r : Real | ∃ alpha : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 alpha ∧
        alpha 0 = x ∧ alpha (Real.sqrt (b ^ 2)) = y ∧
        lLength S T (squareRootReparametrization alpha) 0 (b ^ 2) = r} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨alpha, halpha, hstart, hend, _hr⟩
    exact hno ⟨alpha, halpha, hstart, by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hb] using hend⟩
  rw [hempty, Real.sInf_empty]

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
theorem lNoCurve_nhds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (b : Real) (hb : 0 < b)
    (hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular)
    (p : M) {q0 : E} (hq0 : q0 ∈ (extChartAt I p).target)
    (hno : ¬ ∃ alpha : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 alpha ∧
        alpha 0 = x ∧ alpha b = (extChartAt I p).symm q0) :
    ∃ ε > 0, ∀ q ∈ Metric.ball q0 ε,
      ¬ ∃ alpha : Real → M,
        ContMDiff (modelWithCornersSelf Real Real) I 1 alpha ∧
          alpha 0 = x ∧ alpha b = (extChartAt I p).symm q := by
  have _ : IsSolutionOn (I := I) S := hS
  have _ : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := hreg
  let R : Set M := {y : M | ∃ γ : Real → M,
    ContMDiff (modelWithCornersSelf Real Real) I 1 γ ∧ γ 0 = x ∧ γ 1 = y}
  have hRclosed : IsClosed R :=
    DifferentialGeometry.isClosed_setOf_exists_contMDiff_curve (I := I) (x := x)
  have hq0notR : (extChartAt I p).symm q0 ∉ R := by
    rintro ⟨gamma, hgamma, hgamma0, hgamma1⟩
    apply hno
    refine ⟨fun t => gamma (t / b), ?_, ?_, ?_⟩
    · exact hgamma.comp (by
        rw [contMDiff_iff_contDiff]
        fun_prop)
    · change gamma (0 / b) = x
      rw [zero_div, hgamma0]
    · change gamma (b / b) = (extChartAt I p).symm q0
      rw [div_self hb.ne', hgamma1]
  have hOopen : IsOpen ((extChartAt I p).target ∩
      (extChartAt I p).symm ⁻¹' Rᶜ) :=
    (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) p) hRclosed.isOpen_compl
  have hq0O : q0 ∈ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' Rᶜ :=
    ⟨hq0, hq0notR⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOopen q0 hq0O
  refine ⟨ε, hε, ?_⟩
  intro q hq hreach
  have hqO : q ∈ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' Rᶜ :=
    hball hq
  have hqnotR : (extChartAt I p).symm q ∉ R := hqO.2
  apply hqnotR
  obtain ⟨gamma, hgamma, hgamma0, hgammab⟩ := hreach
  refine ⟨fun t => gamma (b * t), ?_, ?_, ?_⟩
  · exact hgamma.comp (contDiff_const.mul contDiff_id).contMDiff
  · change gamma (b * 0) = x
    rw [mul_zero, hgamma0]
  · change gamma (b * 1) = (extChartAt I p).symm q
    rw [mul_one, hgammab]

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
theorem lCost_zero_lip
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (x : M) (b : Real) (hb : 0 < b)
    (hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular)
    (p : M) {q0 : E} (hq0 : q0 ∈ (extChartAt I p).target)
    (hno : ¬ ∃ alpha : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 alpha ∧
        alpha 0 = x ∧ alpha b = (extChartAt I p).symm q0) :
    ∃ ε > 0, LipschitzOnWith 0
      (fun q ↦ lCost S T x ((extChartAt I p).symm q) (b ^ 2))
      (Metric.ball q0 ε) := by
  obtain ⟨ε, hε, hnoBall⟩ :=
    lNoCurve_nhds (I := I) S hS T x b hb hreg p hq0 hno
  refine ⟨ε, hε, (LipschitzOnWith.zero_iff _).2 ?_⟩
  intro q hq r hr
  rw [lCost_zero_no_curve (I := I) S T x
      ((extChartAt I p).symm q) b hb (hnoBall q hq),
    lCost_zero_no_curve (I := I) S T x
      ((extChartAt I p).symm r) b hb (hnoBall r hr)]

end DifferentialGeometry.RicciFlow.Perelman

end

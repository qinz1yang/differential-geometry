import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CarrierJoinCost
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Analysis.Calculus.Variation.PathCostConcatenation
import DifferentialGeometry.Geometry.Curve.Connecting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.Existence

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman
open Set MeasureTheory
open scoped ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [UniformSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [PreconnectedSpace M] {D : RealTimeInterval}

theorem lCost_le_add_lRegularizedAction_of_curvature_bound_on_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (K T : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcarrier : Icc (T - b ^ 2) T ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc (T - b ^ 2) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    (p : M) (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lCost S T p (alpha b) (b ^ 2) ≤
      lCost S T p (alpha a) (a ^ 2) + lRegularizedAction S T alpha a b := by
  let Sset : Set ℝ := {r : ℝ | ∃ beta : ℝ → M,
    ContMDiff 𝓘(ℝ, ℝ) I 1 beta ∧ beta 0 = p ∧ beta a = alpha a ∧
      lRegularizedAction S T beta 0 a = r}
  have hne : Sset.Nonempty := by
    obtain ⟨beta, hbeta, hbeta0, hbetaa⟩ :=
      exists_contMDiff_curve_endpoints (S.base.metric 0) p (alpha a) (a := 0) (b := a) ha.ne
    exact ⟨_, beta, hbeta, hbeta0, hbetaa, rfl⟩
  have hbacka : ∀ s ∈ Icc (0 : ℝ) a, T - s ^ 2 ∈ D.carrier := by
    intro s hs
    apply hcarrier
    constructor
    · nlinarith [hs.1, hs.2, ha.le, hab.le]
    · exact sub_le_self T (sq_nonneg s)
  have hRma : ∀ t ∈ Icc (T - a ^ 2) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K := by
    intro t ht y
    apply hRm
    exact ⟨by nlinarith [ht.1, ha.le, hab.le], ht.2⟩
  have hbdd0 := lCost_competitors_bddBelow_of_rm_on_carrier S hS K T a ha.le
    p (alpha a) hbacka hRma
  have hbdd : BddBelow Sset := by
    refine hbdd0.mono ?_
    rintro r ⟨beta, hbeta, hbeta0, hbetaa, rfl⟩
    exact ⟨beta, hbeta, hbeta0, by simpa only [Real.sqrt_sq ha.le] using hbetaa,
      by rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T beta (a ^ 2)
        (sq_nonneg a), Real.sqrt_sq ha.le]⟩
  have hback : ∀ s ∈ Icc (0 : ℝ) b, T - s ^ 2 ∈ D.carrier := by
    intro s hs
    apply hcarrier
    constructor
    · nlinarith [hs.1, hs.2, ha.le, hab.le]
    · exact sub_le_self T (sq_nonneg s)
  have hforall : ∀ x ∈ Sset, lCost S T p (alpha b) (b ^ 2) ≤
      x + lRegularizedAction S T alpha a b := by
    rintro x ⟨beta, hbeta, hbeta0, hbetaa, rfl⟩
    have hjoin := lCost_le_join_on_carrier_of_bounded_rm S hS T b ha hab
      beta alpha hbeta.contMDiffOn halpha.contMDiffOn hbetaa hback ⟨K, hRm⟩
    simpa only [hbeta0] using hjoin
  have hmain := DifferentialGeometry.Analysis.Calculus.le_sInf_add_of_forall_le
    hne hbdd hforall
  have hcost : sInf Sset = lCost S T p (alpha a) (a ^ 2) := by
    unfold Sset lCost
    congr 1
    ext r
    constructor
    · rintro ⟨beta, hbeta, hbeta0, hbetaa, hr⟩
      refine ⟨beta, hbeta, hbeta0, ?_, ?_⟩
      · simpa only [Real.sqrt_sq ha.le] using hbetaa
      · rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T beta (a ^ 2)
          (sq_nonneg a), Real.sqrt_sq ha.le]
        exact hr
    · rintro ⟨beta, hbeta, hbeta0, hbetaa, hr⟩
      refine ⟨beta, hbeta, hbeta0, ?_, ?_⟩
      · simpa only [Real.sqrt_sq ha.le] using hbetaa
      · rw [← Real.sqrt_sq ha.le, ← lLength_squareRootReparametrization_eq_lRegularizedAction
          S T beta (a ^ 2) (sq_nonneg a)]
        exact hr
  linarith

end DifferentialGeometry.RicciFlow.Perelman

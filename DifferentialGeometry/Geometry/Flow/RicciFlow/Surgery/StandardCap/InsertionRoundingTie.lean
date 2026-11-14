module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InsertionMetric
public import DifferentialGeometry.Geometry.Metric.RoundingJets
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Continuity
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.StandardCap
private abbrev InsertionRoundingTie.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : InsertionRoundingTie.E3) 1
abbrev InsertionRoundingTie.IC := (𝓡 2).prod 𝓘(ℝ)

theorem insertionMap_isLocalDiffeomorph {A B : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) :
    IsLocalDiffeomorph InsertionRoundingTie.IC (𝓡 3) ∞ (insertionMap hA hAB) :=
  isLocalDiffeomorph_of_injective_mfderiv (insertionMap hA hAB)
    (contMDiff_insertionMap hA hAB) (insertionMap_mfderiv_injective hA hAB) (by simp)

def insertedPullbackMetric {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionRoundingTie.IC (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    SmoothRiemannianMetric InsertionRoundingTie.IC (insertionCylinder A B) :=
  pullbackMetricOfInjectiveLocalDiffeomorph (insertedMetric hA hAB hη h)
    (insertionMap hA hAB) (insertionMap_isLocalDiffeomorph hA hAB)
    (injective_insertionMap hA hAB)

theorem insertedPullbackMetric_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionRoundingTie.IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : insertionCylinder A B) (v w : TangentSpace InsertionRoundingTie.IC q) :
    (insertedPullbackMetric hA hAB hη h).inner q v w =
      (insertedMetric hA hAB hη h).inner (insertionMap hA hAB q)
        (mfderiv InsertionRoundingTie.IC (𝓡 3) (insertionMap hA hAB) q v)
        (mfderiv InsertionRoundingTie.IC (𝓡 3) (insertionMap hA hAB) q w) :=
  pullbackMetricOfInjectiveLocalDiffeomorph_inner _ _ _ _ _ _ _

theorem insertedPullbackMetric_rounded_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionRoundingTie.IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : insertionCylinder A B) (hq : -5 * A / 4 ≤ q.val.2)
    (v w : TangentSpace InsertionRoundingTie.IC q) :
    (insertedPullbackMetric hA hAB hη h).inner q v w =
      Real.exp (2 * Geometry.Neck.StandardCap.conformalFactor q.val.2) *
        (h.restrictOpenOfSubset (insertionCylinder_le_original hAB)).inner q v w := by
  have hc : insertionCutoff A q.val.2 = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hA).mpr
    linarith
  rw [insertedPullbackMetric_inner, insertedMetric_interpolation, hc]
  simp only [one_mul, sub_self, zero_mul, add_zero]
  rfl

theorem insertedPullbackMetric_metricCovDeriv_at_height_zero {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric InsertionRoundingTie.IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (gRef : SmoothRiemannianMetric InsertionRoundingTie.IC (insertionCylinder A B))
    (q : insertionCylinder A B) (hq : q.val.2 = 0) (m : ℕ) :
    metricCovDeriv (insertedPullbackMetric hA hAB hη h) gRef m q =
      metricCovDeriv (h.restrictOpenOfSubset (insertionCylinder_le_original hAB)) gRef m q := by
  let : SigmaCompactSpace (insertionCylinder A B) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen InsertionRoundingTie.IC (insertionCylinder A B).isOpen)
  let W : Opens (insertionCylinder A B) :=
    ⟨{y | -5 * A / 4 < y.val.2},
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen InsertionRoundingTie.IC W.isOpen)
  let h₀ : SmoothRiemannianMetric InsertionRoundingTie.IC (insertionCylinder A B) :=
    h.restrictOpenOfSubset (insertionCylinder_le_original hAB)
  have hf : ContMDiff InsertionRoundingTie.IC 𝓘(ℝ) ∞
      (fun y : insertionCylinder A B => Geometry.Neck.StandardCap.conformalFactor y.val.2) :=
    Geometry.Neck.StandardCap.contDiff_conformalFactor.contMDiff.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (I := InsertionRoundingTie.IC) (U := insertionCylinder A B)))
  let r : SmoothRiemannianMetric InsertionRoundingTie.IC (insertionCylinder A B) :=
    conformalMetricOfContDiff h₀ (fun y : insertionCylinder A B => Geometry.Neck.StandardCap.conformalFactor y.val.2) hf
  have hW : q ∈ W := by change -5 * A / 4 < q.val.2; rw [hq]; linarith
  have heq : ∀ y : insertionCylinder A B, y ∈ W →
      ∀ v w : TangentSpace InsertionRoundingTie.IC y,
        (insertedPullbackMetric hA hAB hη h).inner y v w = r.inner y v w := by
    intro y hy v w
    rw [conformalMetricOfContDiff_inner]
    exact insertedPullbackMetric_rounded_inner hA hAB hη h y (show -5 * A / 4 ≤ y.val.2 from (show -5 * A / 4 < y.val.2 from hy).le) v w
  have hjet : metricCovDeriv (insertedPullbackMetric hA hAB hη h) gRef m q =
      metricCovDeriv r gRef m q :=
    DFunLike.ext _ _ (metricCovDeriv_eq_of_eqOn
      (insertedPullbackMetric hA hAB hη h) r gRef W heq m ⟨q, hW⟩)
  exact hjet.trans (Geometry.Neck.StandardCap.metricCovDeriv_conformalFactor_eq_at_height_zero
    (insertionCylinder A B) h₀ gRef q hq m)

end DifferentialGeometry.RicciFlow.StandardCap

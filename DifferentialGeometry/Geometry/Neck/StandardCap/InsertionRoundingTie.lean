module

public import DifferentialGeometry.Geometry.Neck.InsertionMetric
public import DifferentialGeometry.Geometry.Neck.StandardCap.RoundingJets
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Continuity
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Neck.StandardCap
private abbrev InsertionRoundingTie.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : InsertionRoundingTie.E3) 1

theorem insertionMap_isLocalDiffeomorph {A B : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) :
    IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (𝓡 3) ∞ (Geometry.Neck.insertionMap hA hAB) :=
  isLocalDiffeomorph_of_injective_mfderiv (Geometry.Neck.insertionMap hA hAB)
    (Geometry.Neck.contMDiff_insertionMap hA hAB) (Geometry.Neck.insertionMap_mfderiv_injective hA hAB) (by simp)

def insertedPullbackMetric {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (Geometry.Neck.insertionCylinder A B) :=
  pullbackMetricOfInjectiveLocalDiffeomorph (Geometry.Neck.insertedMetric hA hAB hη h)
    (Geometry.Neck.insertionMap hA hAB) (insertionMap_isLocalDiffeomorph hA hAB)
    (Geometry.Neck.injective_insertionMap hA hAB)

theorem insertedPullbackMetric_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : Geometry.Neck.insertionCylinder A B) (v w : TangentSpace DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel q) :
    (insertedPullbackMetric hA hAB hη h).inner q v w =
      (Geometry.Neck.insertedMetric hA hAB hη h).inner (Geometry.Neck.insertionMap hA hAB q)
        (mfderiv DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (𝓡 3) (Geometry.Neck.insertionMap hA hAB) q v)
        (mfderiv DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (𝓡 3) (Geometry.Neck.insertionMap hA hAB) q w) :=
  pullbackMetricOfInjectiveLocalDiffeomorph_inner _ _ _ _ _ _ _

theorem insertedPullbackMetric_rounded_inner {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : Geometry.Neck.insertionCylinder A B) (hq : -5 * A / 4 ≤ q.val.2)
    (v w : TangentSpace DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel q) :
    (insertedPullbackMetric hA hAB hη h).inner q v w =
      Real.exp (2 * Geometry.Neck.StandardCap.conformalFactor q.val.2) *
        (h.restrictOpenOfSubset (Geometry.Neck.insertionCylinder_le_original hAB)).inner q v w := by
  have hc : Geometry.Neck.insertionCutoff A q.val.2 = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hA).mpr
    linarith
  rw [insertedPullbackMetric_inner, Geometry.Neck.insertedMetric_interpolation, hc]
  simp only [one_mul, sub_self, zero_mul, add_zero]
  rfl

theorem insertedPullbackMetric_metricCovDeriv_at_height_zero {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (gRef : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (Geometry.Neck.insertionCylinder A B))
    (q : Geometry.Neck.insertionCylinder A B) (hq : q.val.2 = 0) (m : ℕ) :
    metricCovDeriv (insertedPullbackMetric hA hAB hη h) gRef m q =
      metricCovDeriv (h.restrictOpenOfSubset (Geometry.Neck.insertionCylinder_le_original hAB)) gRef m q := by
  let : SigmaCompactSpace (Geometry.Neck.insertionCylinder A B) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (Geometry.Neck.insertionCylinder A B).isOpen)
  let W : Opens (Geometry.Neck.insertionCylinder A B) :=
    ⟨{y | -5 * A / 4 < y.val.2},
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel W.isOpen)
  let h₀ : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (Geometry.Neck.insertionCylinder A B) :=
    h.restrictOpenOfSubset (Geometry.Neck.insertionCylinder_le_original hAB)
  have hf : ContMDiff DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel 𝓘(ℝ) ∞
      (fun y : Geometry.Neck.insertionCylinder A B => Geometry.Neck.StandardCap.conformalFactor y.val.2) :=
    Geometry.Neck.StandardCap.contDiff_conformalFactor.contMDiff.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (I := DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel) (U := Geometry.Neck.insertionCylinder A B)))
  let r : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel (Geometry.Neck.insertionCylinder A B) :=
    conformalMetricOfContDiff h₀ (fun y : Geometry.Neck.insertionCylinder A B => Geometry.Neck.StandardCap.conformalFactor y.val.2) hf
  have hW : q ∈ W := by change -5 * A / 4 < q.val.2; rw [hq]; linarith
  have heq : ∀ y : Geometry.Neck.insertionCylinder A B, y ∈ W →
      ∀ v w : TangentSpace DifferentialGeometry.Geometry.Neck.InsertionMetric.CylinderModel y,
        (insertedPullbackMetric hA hAB hη h).inner y v w = r.inner y v w := by
    intro y hy v w
    rw [conformalMetricOfContDiff_inner]
    exact insertedPullbackMetric_rounded_inner hA hAB hη h y (show -5 * A / 4 ≤ y.val.2 from (show -5 * A / 4 < y.val.2 from hy).le) v w
  have hjet : metricCovDeriv (insertedPullbackMetric hA hAB hη h) gRef m q =
      metricCovDeriv r gRef m q :=
    DFunLike.ext _ _ (Convergence.CovariantDerivative.Norm.metricCovDeriv_eq_of_eqOn
      (insertedPullbackMetric hA hAB hη h) r gRef W heq m ⟨q, hW⟩)
  exact hjet.trans (Geometry.Neck.StandardCap.metricCovDeriv_conformalFactor_eq_at_height_zero
    (Geometry.Neck.insertionCylinder A B) h₀ gRef q hq m)

end DifferentialGeometry.Geometry.Neck.StandardCap

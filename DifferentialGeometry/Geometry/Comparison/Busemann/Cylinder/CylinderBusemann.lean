module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder.CylinderMinimizingLine
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.Busemann
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
namespace DifferentialGeometry.Geometry.Metric

abbrev CylinderBusemann.Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CylinderBusemann.Cyl3 := CylinderBusemann.Sphere3 × ℝ
abbrev CylinderBusemann.ICyl3 := (𝓡 2).prod 𝓘(ℝ)

private local instance : NeZero
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_busemann_functions_on_cylinder
    (g : SmoothRiemannianMetric CylinderBusemann.ICyl3 CylinderBusemann.Cyl3)
    (hcomplete : RiemannianMetricComplete g) :
    ∃ gamma : ℝ → CylinderBusemann.Cyl3,
      ContMDiff 𝓘(ℝ, ℝ) CylinderBusemann.ICyl3 ∞ gamma ∧ IsGeodesic g gamma ∧
      (gamma 0).2 = 0 ∧
      (∀ s t : ℝ,
        riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|) ∧
      let bplus : CylinderBusemann.Cyl3 → ℝ := fun x ↦
        ⨅ t : ℝ, (riemannianEDistOf g x (gamma t)).toReal - t
      let bminus : CylinderBusemann.Cyl3 → ℝ := fun x ↦
        ⨅ t : ℝ, (riemannianEDistOf g x (gamma (-t))).toReal - t
      Continuous bplus ∧ Continuous bminus ∧
      (∀ x y, |bplus x - bplus y| ≤ (riemannianEDistOf g x y).toReal) ∧
      (∀ x y, |bminus x - bminus y| ≤ (riemannianEDistOf g x y).toReal) ∧
      (∀ x, Tendsto (fun t : ℝ ↦ (riemannianEDistOf g x (gamma t)).toReal - t)
        atTop (𝓝 (bplus x))) ∧
      (∀ x, Tendsto (fun t : ℝ ↦ (riemannianEDistOf g x (gamma (-t))).toReal - t)
        atTop (𝓝 (bminus x))) ∧
      (∀ s : ℝ, bplus (gamma s) = -s ∧ bminus (gamma s) = s) ∧
      (∀ x, 0 ≤ bplus x + bminus x) := by
  obtain ⟨gamma, hsmooth, hgeo, hzero, hline⟩ :=
    exists_minimizing_line_on_cylinder g hcomplete
  have hsphereConnected : IsConnected (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply isConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace CylinderBusemann.Sphere3 := Subtype.connectedSpace hsphereConnected
  let : ConnectedSpace CylinderBusemann.Cyl3 := inferInstance
  let : IsManifold CylinderBusemann.ICyl3 1 CylinderBusemann.Cyl3 :=
    IsManifold.of_le (I := CylinderBusemann.ICyl3) (M := CylinderBusemann.Cyl3) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace CylinderBusemann.Cyl3 := Manifold.metrizableSpace CylinderBusemann.ICyl3 CylinderBusemann.Cyl3
  let : T3Space CylinderBusemann.Cyl3 := inferInstance
  let : RiemannianBundle (fun x : CylinderBusemann.Cyl3 ↦ TangentSpace CylinderBusemann.ICyl3 x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2) × ℝ)
      (fun x : CylinderBusemann.Cyl3 ↦ TangentSpace CylinderBusemann.ICyl3 x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace CylinderBusemann.Cyl3 := EMetricSpace.ofRiemannianMetric CylinderBusemann.ICyl3 CylinderBusemann.Cyl3
  let m : MetricSpace CylinderBusemann.Cyl3 := HopfRinow.riemMetricSpace (I := CylinderBusemann.ICyl3) (M := CylinderBusemann.Cyl3)
  let : MetricSpace CylinderBusemann.Cyl3 := m
  let : PseudoMetricSpace CylinderBusemann.Cyl3 := m.toPseudoMetricSpace
  let : PseudoEMetricSpace CylinderBusemann.Cyl3 := m.toPseudoEMetricSpace
  let : UniformSpace CylinderBusemann.Cyl3 := m.toUniformSpace
  let : IsRiemannianManifold CylinderBusemann.ICyl3 CylinderBusemann.Cyl3 := ⟨by intro x y; rfl⟩
  have hEnorm : IsMetricNorm (I := CylinderBusemann.ICyl3) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hed (x y : CylinderBusemann.Cyl3) : edist x y = riemannianEDistOf g x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
    exact IsRiemannianManifold.out (I := CylinderBusemann.ICyl3) x y
  have hdist (x y : CylinderBusemann.Cyl3) : dist x y = (riemannianEDistOf g x y).toReal := by
    rw [← hed, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hisometry : Isometry gamma := by
    intro s t
    rw [hed, hline, edist_dist, Real.dist_eq]
  have hreverse : Isometry (fun t : ℝ ↦ gamma (-t)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [hisometry.dist_eq, Real.dist_eq, Real.dist_eq]
    have hneg : -s - -t = -(s - t) := by ring
    rw [hneg, abs_neg]
  have hplusLip := busemannFunction_lipschitz hisometry
  have hminusLip := busemannFunction_lipschitz hreverse
  refine ⟨gamma, hsmooth, hgeo, hzero, hline, ?_⟩
  change Continuous (fun x ↦ ⨅ t : ℝ, (riemannianEDistOf g x (gamma t)).toReal - t) ∧ _
  have hplus (x : CylinderBusemann.Cyl3) : busemannFunction gamma x =
      ⨅ t : ℝ, (riemannianEDistOf g x (gamma t)).toReal - t := by
    simp only [busemannFunction, hdist]
  have hminus (x : CylinderBusemann.Cyl3) : busemannFunction (fun t : ℝ ↦ gamma (-t)) x =
      ⨅ t : ℝ, (riemannianEDistOf g x (gamma (-t))).toReal - t := by
    simp only [busemannFunction, hdist]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [funext hplus] using hplusLip.continuous
  · simpa only [funext hminus] using hminusLip.continuous
  · intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hplus, hdist] using
      hplusLip.dist_le_mul x y
  · intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hminus, hdist] using
      hminusLip.dist_le_mul x y
  · intro x
    simpa only [hdist, hplus] using busemannFunction_tendsto hisometry x
  · intro x
    simpa only [hdist, hminus] using busemannFunction_tendsto hreverse x
  · intro s
    constructor
    · simpa only [hplus] using busemannFunction_apply_line hisometry s
    · simpa only [hminus] using busemannFunction_reverse_apply_line hisometry s
  · intro x
    simpa only [hplus, hminus] using busemannFunction_add_reverse_nonneg hisometry x

end DifferentialGeometry.Geometry.Metric

end

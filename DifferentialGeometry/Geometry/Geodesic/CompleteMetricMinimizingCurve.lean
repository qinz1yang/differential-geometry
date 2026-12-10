module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff _root_.Topology ENNReal

universe u

namespace DifferentialGeometry.Geometry.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem completeMetric_exists_minimizing_curve
    (g : SmoothRiemannianMetric I N) (hcomplete : RiemannianMetricComplete (I := I) g)
    (p q : N) (hfin : riemannianEDistOf (I := I) g p q ≠ ⊤) :
    ∃ γ : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
      γ 0 = p ∧ γ 1 = q ∧
      metricPathELength (I := I) g γ 0 1 = riemannianEDistOf (I := I) g p q := by
  let _ : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let _ : T3Space N := inferInstance
  let _ : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let _ : PseudoEMetricSpace N := (EMetricSpace.ofRiemannianMetric I N).toPseudoEMetricSpace
  let _ : CompleteSpace N := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hfin' : riemannianEDist I p q ≠ ⊤ := by
    simpa [riemannianEDistOf] using hfin
  obtain ⟨v, hvexp, hvnorm⟩ := Exponential.minExp_of_ne_top g hEnorm p q hfin'
  let γ : ℝ → N := intrinsicGeodesic (I := I) g hEnorm p v
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p v).mono (subset_univ _)
  have hγ0 : γ 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
  have hγ1 : γ 1 = q := by
    change intrinsicGeodesic (I := I) g hEnorm p v 1 = q
    rw [← expMapIntrinsic_def]
    exact hvexp
  refine ⟨γ, hγ, hγ0, hγ1, ?_⟩
  rw [metricPathELength_eq]
  calc
    _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      exact congrArg (fun z : ℝ => ENNReal.ofReal (Real.sqrt z))
        (Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v t)
    _ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
      rw [setLIntegral_const, Real.volume_Ioo]
      norm_num
    _ = riemannianEDist I p q := by
      rw [hvnorm]
      exact ENNReal.ofReal_toReal hfin'
    _ = riemannianEDistOf (I := I) g p q :=
      (riemannianEDistOf_eq_riemannianEDist g hEnorm p q).symm

theorem exists_minimizing_curve_constant_speed
    (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : SmoothRiemannianMetric ThreeModel Q.Carrier)
    (p q : Q.Carrier) (hfin : riemannianEDistOf g p q ≠ ⊤) :
    ∃ (γ : ℝ → Q.Carrier) (c : ℝ), 0 ≤ c ∧
      ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t : ℝ, riemannianCurveSpeed g γ t = c) ∧
      (∀ l r : ℝ, l ≤ r → riemannianCurveELength g γ l r = ENNReal.ofReal (c * (r - l))) ∧
      (∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 →
        riemannianEDistOf g (γ l) (γ r) = ENNReal.ofReal (c * (r - l))) := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  let : IsManifold ThreeModel 1 Q.Carrier :=
    IsManifold.of_le (I := ThreeModel) (M := Q.Carrier) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : MetrizableSpace Q.Carrier := Manifold.metrizableSpace ThreeModel Q.Carrier
  let : T3Space Q.Carrier := inferInstance
  let : RiemannianBundle (fun x : Q.Carrier => TangentSpace ThreeModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (fun x : Q.Carrier => TangentSpace ThreeModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace Q.Carrier := EMetricSpace.ofRiemannianMetric ThreeModel Q.Carrier
  let : PseudoEMetricSpace Q.Carrier :=
    (EMetricSpace.ofRiemannianMetric ThreeModel Q.Carrier).toPseudoEMetricSpace
  let : CompleteSpace Q.Carrier := (RiemannianMetricComplete.of_compact g).complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := ThreeModel) (M := Q.Carrier) g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := ThreeModel) g x v
  obtain ⟨γ, c, hc, hγ, hγ0, hγ1, hspeed, hlen, hdist⟩ :=
    DifferentialGeometry.Geometry.Exponential.exists_minimizing_geodesic_of_finite_distance g hEnorm p q hfin
  refine ⟨γ, c, hc, hγ, hγ0, hγ1, fun t => ?_, fun l r hlr => ?_, hdist⟩
  · exact (ENNReal.ofReal_eq_ofReal_iff (riemannianCurveSpeed_nonneg g γ t) hc).mp
      ((hEnorm (γ t) (mfderiv 𝓘(ℝ, ℝ) ThreeModel γ t (1 : ℝ))).symm.trans (hspeed t))
  · rw [riemannianCurveELength_eq_pathELength]
    exact hlen l r hlr

end DifferentialGeometry.Geometry.Geodesic

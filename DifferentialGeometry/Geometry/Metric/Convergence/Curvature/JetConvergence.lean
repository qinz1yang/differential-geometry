module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.Curvature


open scoped _root_.Manifold ContDiff _root_.Topology
open Filter _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]

theorem tendsto_metricScalarAt_of_jetConvergence [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (gSeq : Nat -> SmoothRiemannianMetric I M) (gInf : SmoothRiemannianMetric I M)
    (lam B : Real) (hlam : 0 < lam) (hB : 0 <= B)
    (hlowSeq : forall k : Nat, forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= (gSeq k).inner x ξ ξ)
    (hlowInf : forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= gInf.inner x ξ ξ)
    (hbddSeq : forall k : Nat, forall a : Nat, a <= 2 ->
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a (gSeq k) gRef x <= B)
    (hbddInf : forall a : Nat, a <= 2 ->
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a gInf gRef x <= B)
    (hconv : forall ε : Real, 0 < ε -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= 2 -> metricDerivNorm (I := I) a (gSeq k) gInf gRef x < ε) :
    Tendsto (fun k : Nat => metricScalarAt (I := I) (gSeq k) x) atTop
      (nhds (metricScalarAt (I := I) gInf x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hconv' : forall δ : Real, 0 < δ -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall s : Real, s ∈ Set.Icc (0 : Real) 0 ->
        forall a : Nat, a <= 2 ->
          metricDerivNorm (I := I) a ((fun k _ => gSeq k) k s) ((fun _ => gInf) s) gRef x < δ := by
    intro δ hδ
    obtain ⟨k0, hk0⟩ := hconv δ hδ
    exact ⟨k0, fun k hk s _ a ha => hk0 k hk a ha⟩
  obtain ⟨k0, hk0⟩ :=
    scalarConvergence_of_dnConvergence (I := I) gRef x (fun k _ => gSeq k) (fun _ => gInf)
      (0 : Real) (0 : Real) lam B hlam hB
      (fun k _ _ => hlowSeq k) (fun _ _ => hlowInf)
      (fun k _ _ => hbddSeq k) (fun _ _ => hbddInf)
      hconv' ε hε
  refine ⟨k0, fun k hk => ?_⟩
  simpa [Real.dist_eq] using hk0 k hk (0 : Real) ⟨le_rfl, le_rfl⟩

theorem tendsto_metricRicciAt_of_jetConvergence [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (gSeq : Nat -> SmoothRiemannianMetric I M) (gInf : SmoothRiemannianMetric I M)
    (lam B : Real) (hlam : 0 < lam) (hB : 0 <= B)
    (hlowSeq : forall k : Nat, forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= (gSeq k).inner x ξ ξ)
    (hlowInf : forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= gInf.inner x ξ ξ)
    (hbddSeq : forall k : Nat, forall a : Nat, a <= 2 ->
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a (gSeq k) gRef x <= B)
    (hbddInf : forall a : Nat, a <= 2 ->
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a gInf gRef x <= B)
    (hconv : forall ε : Real, 0 < ε -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= 2 -> metricDerivNorm (I := I) a (gSeq k) gInf gRef x < ε)
    (v w : TangentSpace I x) :
    Tendsto (fun k : Nat => metricRicciAt (I := I) (gSeq k) x (vec2 v w)) atTop
      (nhds (metricRicciAt (I := I) gInf x (vec2 v w))) :=
  by
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using
      tendsto_ricciTensor_of_jetConvergence (I := I) gRef x gSeq gInf lam B hlam hB
        hlowSeq hlowInf hbddSeq hbddInf hconv v w

theorem tendsto_metricRicciNormSq_of_jetConvergence [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (gSeq : Nat -> SmoothRiemannianMetric I M) (gInf : SmoothRiemannianMetric I M)
    (lam B : Real) (hlam : 0 < lam) (hB : 0 <= B)
    (hlowSeq : forall k : Nat, forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= (gSeq k).inner x ξ ξ)
    (hlowInf : forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= gInf.inner x ξ ξ)
    (hbddSeq : forall k : Nat, forall a : Nat, a <= 2 ->
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a (gSeq k) gRef x <= B)
    (hbddInf : forall a : Nat, a <= 2 ->
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a gInf gRef x <= B)
    (hconv : forall ε : Real, 0 < ε -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= 2 -> metricDerivNorm (I := I) a (gSeq k) gInf gRef x < ε) :
    Tendsto (fun k : Nat =>
        normSq0S (I := I) (gSeq k) x 2 (metricRicci (I := I) (M := M) (gSeq k) x)) atTop
      (nhds (normSq0S (I := I) gInf x 2 (metricRicci (I := I) (M := M) gInf x))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hconv' : forall δ : Real, 0 < δ -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall s : Real, s ∈ Set.Icc (0 : Real) 0 ->
        forall a : Nat, a <= 2 ->
          metricDerivNorm (I := I) a ((fun k _ => gSeq k) k s) ((fun _ => gInf) s) gRef x < δ := by
    intro δ hδ
    obtain ⟨k0, hk0⟩ := hconv δ hδ
    exact ⟨k0, fun k hk s _ a ha => hk0 k hk a ha⟩
  obtain ⟨k0, hk0⟩ :=
    ricNormConvergence_of_dn (I := I) gRef x (fun k _ => gSeq k) (fun _ => gInf)
      (0 : Real) (0 : Real) lam B hlam hB
      (fun k _ _ => hlowSeq k) (fun _ _ => hlowInf)
      (fun k _ _ => hbddSeq k) (fun _ _ => hbddInf)
      hconv' ε hε
  refine ⟨k0, fun k hk => ?_⟩
  simpa [Real.dist_eq] using hk0 k hk (0 : Real) ⟨le_rfl, le_rfl⟩


end DifferentialGeometry.Geometry.Metric.Convergence.Curvature

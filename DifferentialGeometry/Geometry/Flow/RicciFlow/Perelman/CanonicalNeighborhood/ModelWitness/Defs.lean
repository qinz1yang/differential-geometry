module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.Interfaces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.ScalarDifferential
public import DifferentialGeometry.Geometry.Neck.ModelWitness

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

universe u uE uH

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

section Definitions

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

def frozenBackwardCylinder (S : SolutionOn (I := I) (M := M) D)
    (x : M) (t A depth Q : Real) : Set (M × Real) :=
  riemannianClosedBallOf (I := I) (S.base.metric t) x (A / Real.sqrt Q) ×ˢ
    Set.Icc (t - depth / Q) t

def FrozenBackwardCylinderAdmissible
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) (t depth Q : Real) : Prop :=
  Set.Icc (t - depth / Q) t ⊆ D.carrier

def PointedFlowNonnegativeCurvatureOperator
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (t : Real) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H F.M := F.charted
  letI : IsManifold I ∞ F.M := F.smooth
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
    change IsManifold I ∞ F.M
    infer_instance
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  ∀ x : F.M, ∀ (n : Nat) (c : Fin n → Real) (v w : Fin n → TangentSpace I x),
    0 ≤ ∑ i, ∑ j, c i * c j *
      F.S.base.rm04 t x (vec4 (I := I) (v i) (w i) (w j) (v j))

def PointedFlowScalarBounded
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (C : Real) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H F.M := F.charted
  letI : IsManifold I ∞ F.M := F.smooth
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
    change IsManifold I ∞ F.M
    infer_instance
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  ∀ t ∈ D.carrier, ∀ x : F.M, 0 ≤ F.S.scalar t x ∧ F.S.scalar t x ≤ C

def PointedFlowRmNormSqBounded
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (C : Real) : Prop :=
  ∀ t ∈ D.carrier, ∀ x : F.M, F.rmNormSq (I := I) t x ≤ C

def PointedFlowScalarAtBase
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (r : Real) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H F.M := F.charted
  letI : IsManifold I ∞ F.M := F.smooth
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
    change IsManifold I ∞ F.M
    infer_instance
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  F.S.scalar 0 F.basepoint = r

def PointedFlowNotFlat (F : PointedFlowData.{u, uE, uH} (I := I) D) : Prop :=
  ∃ t ∈ D.carrier, ∃ x : F.M, F.rmNormSq (I := I) t x ≠ 0

def PointedFlowNoncollapsedAllScales
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (kappa : Real) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H F.M := F.charted
  letI : IsManifold I ∞ F.M := F.smooth
  letI : IsManifold I 1 F.M :=
    IsManifold.of_le (I := I) (M := F.M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
    change IsManifold I ∞ F.M
    infer_instance
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  ∀ (time : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D)
    (B : Perelman.FlowMetricBall (I := I) (M := F.M) F.S time),
    B.IsSpatiallyKappaNoncollapsed kappa

structure IsAncientKappaSolution (kappa : Real)
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : Prop where
  kappa_pos : 0 < kappa
  carrier_eq : D.carrier = Set.Iic 0
  regular_eq : D.regular = Set.Iio 0
  connected :
    letI : TopologicalSpace F.M := F.topology
    ConnectedSpace F.M
  complete : ∀ t ∈ D.carrier, MetricComplete (I := I) (F.atTime (I := I) t)
  nonnegativeCurvatureOperator :
    ∀ t ∈ D.carrier, PointedFlowNonnegativeCurvatureOperator (I := I) F t
  globalScalarBound : ∃ C : Real, PointedFlowScalarBounded (I := I) F C
  noncollapsed : PointedFlowNoncollapsedAllScales (I := I) F kappa
  notFlat : PointedFlowNotFlat (I := I) F

def modelRadius (eps : Real) : Real := (Real.sqrt eps)⁻¹

def modelDepth (eps : Real) : Real := eps⁻¹

def modelOrder (eps : Real) : Nat := ⌈eps⁻¹⌉₊ + 1

def rescaledMetric (S : SolutionOn (I := I) (M := M) D) (t Q : Real) (hQ : 0 < Q) :
    Real → SmoothRiemannianMetric I M :=
  fun s => scaleMetric (I := I) Q hQ (S.base.metric (parabolicTime t Q s))

section ModelComparison

variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [IsManifold I 1 N] [T2Space N] [SigmaCompactSpace N]

structure ModelComparison (eps : Real)
    (h : Real → SmoothRiemannianMetric I N)
    (ghat : Real → SmoothRiemannianMetric I M)
    (p : N) (x : M)
    (F : PartialDiffeomorph I I N M (∞ : WithTop ℕ∞)) where
  buffered_ball_subset :
    riemannianClosedBallOf (I := I) (h 0) p (modelRadius eps + 1) ⊆ F.source
  base_map : F p = x
  pullback : Real → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2
  pullback_apply : ∀ (s : Real) (y : N), y ∈ F.source → ∀ (v : Fin 2 → TangentSpace I y),
    pullback s y v =
      (ghat s).inner (F y)
        (mfderiv I I (F : N → M) y (v 0)) (mfderiv I I (F : N → M) y (v 1))
  jet : Nat → Real → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2
  jet_zero : ∀ (s : Real) (y : N) (v : Fin 2 → TangentSpace I y),
    jet 0 s y v = pullback s y v - (h s).inner y (v 0) (v 1)
  jet_succ : ∀ (b : Nat) (s : Real) (y : N) (v : Fin 2 → TangentSpace I y),
    jet (b + 1) s y v = derivWithin (fun sigma : Real => jet b sigma y v) (Set.Iic 0) s
  metric_equivalence : ∀ s ∈ Set.Icc (-(modelDepth eps)) (0 : Real),
    ∀ y ∈ riemannianClosedBallOf (I := I) (h 0) p (modelRadius eps),
      ∀ v : TangentSpace I y,
        (1 - eps) * (h s).inner y v v ≤ pullback s y (fun _ => v) ∧
          pullback s y (fun _ => v) ≤ (1 + eps) * (h s).inner y v v
  cm_close : ∀ a b : Nat, a + 2 * b ≤ modelOrder eps →
    ∀ s ∈ Set.Icc (-(modelDepth eps)) (0 : Real),
      ∀ y ∈ riemannianClosedBallOf (I := I) (h 0) p (modelRadius eps),
        tensor02CovDerivNormWith (I := I) a (jet b s) (h s) (h s) y ≤ eps
  source_capture :
    riemannianBallOf (I := I) (ghat 0) x (modelRadius eps - 1) ⊆ (F : N → M) '' F.source

end ModelComparison

structure KappaModelWitness (eps kappa : Real)
    (S : SolutionOn (I := I) (M := M) D) (x : M) (t : Real) where
  eps_pos : 0 < eps
  eps_lt_one : eps < 1
  time_mem : t ∈ D.carrier
  scalar_pos : 0 < S.scalar t x
  window_mem : Set.Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D.carrier
  model : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval
  model_ancient : IsAncientKappaSolution (I := I) kappa model
  model_scalar_base : PointedFlowScalarAtBase (I := I) model 1
  embedding :
    letI : TopologicalSpace model.M := model.topology
    letI : ChartedSpace H model.M := model.charted
    PartialDiffeomorph I I model.M M (∞ : WithTop ℕ∞)
  comparison :
    letI : TopologicalSpace model.M := model.topology
    letI : ChartedSpace H model.M := model.charted
    letI : IsManifold I ∞ model.M := model.smooth
    letI : IsManifold I 1 model.M :=
      IsManifold.of_le (I := I) (M := model.M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) model.M := by
      change IsManifold I ∞ model.M
      infer_instance
    letI : SigmaCompactSpace model.M := model.sigmaCompact
    letI : T2Space model.M := model.t2
    ModelComparison (I := I) (M := M) (N := model.M) eps
      (fun s => model.S.base.metric s)
      (rescaledMetric (I := I) S t (S.scalar t x) scalar_pos)
      model.basepoint x embedding

def KappaModelWitness.IsOrientationPreserving {eps kappa : Real}
    {S : SolutionOn (I := I) (M := M) D} {x : M} {t : Real}
    (orient : ∀ P : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval,
      (letI : TopologicalSpace P.M := P.topology
       letI : ChartedSpace H P.M := P.charted
       PartialDiffeomorph I I P.M M (∞ : WithTop ℕ∞)) → Prop)
    (W : KappaModelWitness (I := I) eps kappa S x t) : Prop :=
  orient W.model W.embedding

def IsGoodPoint (eps kappa : Real) (S : SolutionOn (I := I) (M := M) D)
    (x : M) (t : Real) : Prop :=
  Nonempty (KappaModelWitness.{u, uE, uH} (I := I) eps kappa S x t)

def IsBadPoint (eps kappa : Real) (S : SolutionOn (I := I) (M := M) D)
    (x : M) (t : Real) : Prop :=
  ¬ IsGoodPoint.{u, uE, uH} (I := I) eps kappa S x t

def GoodSetOpen (eps kappa : Real) (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ U : Set (M × Real), IsOpen U →
    (∀ q ∈ U, Set.Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.carrier) →
      IsOpen (U ∩ {q : M × Real | IsGoodPoint.{u, uE, uH} (I := I) eps kappa S q.1 q.2})

end Definitions

section GoodPointDerivatives

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

def GoodPointDerivativeBounds (I : ModelWithCorners Real E H) (kappa : Real) : Prop :=
  ∃ epsStar CStar : Real, 0 < epsStar ∧ 0 ≤ CStar ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
      {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
      (S : SolutionOn (I := I) (M := M) D) (x : M) (t eps : Real),
      0 < eps → eps ≤ epsStar →
      IsGoodPoint.{u, uE, uH} (I := I) eps kappa S x t →
        (∀ v : TangentSpace I x,
            |scalarDifferential (I := I) S t x v| ≤
              2 * CStar * (S.scalar t x * Real.sqrt (S.scalar t x)) *
                Real.sqrt ((S.base.metric t).inner x v v)) ∧
          |deriv (fun tau : Real => S.scalar tau x) t| ≤ CStar * S.scalar t x ^ 2

end GoodPointDerivatives

section Compactness

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

abbrev PointedFlowSqrtRmNormLeScalar
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (Cn : Real) : Prop :=
  PointedFlowRmNormLeScalar (I := I) F Cn

end Compactness

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

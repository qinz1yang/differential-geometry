module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.MixedCurvatureTimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativeLocalCurvatureBound

@[expose] public section

section HighCurvatureFlowBridge

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem mixedCurvatureWeight_eq_one_add (a b : ℕ) :
    KappaSolutions.mixedCurvatureWeight a b = 1 + (a : ℝ) / 2 + (b : ℝ) := rfl

theorem mixedCurvatureNorm_eq_rpow_mul_curvatureNormalized
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Set.Iic b) (hregular : D.regular = Set.Iio b)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier) (p q : ℕ) (x : M) :
    Evolution.Curvature.mixedCurvatureNorm S D p q t₀ x =
      Q ^ KappaSolutions.mixedCurvatureWeight p q *
        Evolution.Curvature.mixedCurvatureNorm (KappaSolutions.curvatureNormalizedSolution S t₀ Q hQ) (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) p q 0 x := by
  have h := KappaSolutions.mixedCurvatureNorm_curvatureNormalizedSolution (I := I) (M := M) S hS
    hcarrier hregular t₀ Q hQ ht₀ p q (s := 0) le_rfl x
  rw [parabolicTime_zero] at h
  have hexp : (-(1 : ℝ) - (p : ℝ) / 2 - (q : ℝ)) = -KappaSolutions.mixedCurvatureWeight p q := by
    simp only [KappaSolutions.mixedCurvatureWeight]
    ring
  rw [hexp] at h
  have hpow : Q ^ KappaSolutions.mixedCurvatureWeight p q * Q ^ (-KappaSolutions.mixedCurvatureWeight p q) = 1 := by
    rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
  calc Evolution.Curvature.mixedCurvatureNorm S D p q t₀ x =
      (Q ^ KappaSolutions.mixedCurvatureWeight p q * Q ^ (-KappaSolutions.mixedCurvatureWeight p q)) *
          Evolution.Curvature.mixedCurvatureNorm S D p q t₀ x := by
        rw [hpow, one_mul]
    _ = Q ^ KappaSolutions.mixedCurvatureWeight p q *
        (Q ^ (-KappaSolutions.mixedCurvatureWeight p q) * Evolution.Curvature.mixedCurvatureNorm S D p q t₀ x) := by
        ring
    _ = Q ^ KappaSolutions.mixedCurvatureWeight p q *
        Evolution.Curvature.mixedCurvatureNorm (KappaSolutions.curvatureNormalizedSolution S t₀ Q hQ) (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) p q 0 x := by
        rw [h]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

def MixedNormLocalBound (a b : ℕ) (C eta : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (_ : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_ : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
    ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
      ∀ y ∈ DifferentialGeometry.riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
          (eta / Real.sqrt (S.scalar t x)),
        0 < S.scalar t y ∧ Evolution.Curvature.mixedCurvatureNorm S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) a b t y ≤
          C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b)

def JetLocalBound (a b : ℕ) (C eta : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (_ : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_ : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
    ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ J : MixedCurvatureJet S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT), ∀ x t, t ∈ Set.Ioo 0 T →
      Q0 ≤ S.scalar t x →
      ∀ y ∈ DifferentialGeometry.riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
          (eta / Real.sqrt (S.scalar t x)),
        0 < S.scalar t y ∧ J.norm a b t y ≤
          C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b)

theorem exists_jetLocalBound_of_exists_mixedNormLocalBound (a b : ℕ)
    (h : ∃ C eta, 0 < C ∧ 0 < eta ∧ MixedNormLocalBound.{u} a b C eta) :
    ∃ C eta, 0 < C ∧ 0 < eta ∧ JetLocalBound.{u} a b C eta :=
  high_curvature_derivatives_of_mixedCurvatureNorm_bound.{u} a b h

def HighCurvatureModelReduction (a b : ℕ) (C eta : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (_ : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_ : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
    ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
      ∀ y ∈ DifferentialGeometry.riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
          (eta / Real.sqrt (S.scalar t x)),
        0 < S.scalar t y ∧
          ∃ (kappa : ℝ) (P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
            0 < kappa ∧ IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P ∧
              PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 ∧
              Evolution.Curvature.mixedCurvatureNorm P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a b 0 P.basepoint ≤ C ∧
              Evolution.Curvature.mixedCurvatureNorm S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) a b t y ≤
                Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) *
                  Evolution.Curvature.mixedCurvatureNorm P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a b 0 P.basepoint

theorem high_curvature_derivatives_of_modelReduction (a b : ℕ) {C eta : ℝ}
    (hC : 0 < C) (heta : 0 < eta) (h : HighCurvatureModelReduction.{u} a b C eta) :
    ∃ C eta, 0 < C ∧ 0 < eta ∧ JetLocalBound.{u} a b C eta := by
  refine exists_jetLocalBound_of_exists_mixedNormLocalBound a b ⟨C, eta, hC, heta, ?_⟩
  intro M _ _ _ _ _ _ _ T hT S hS o
  obtain ⟨Q0, hQ0, hmain⟩ := h M T hT S hS o
  refine ⟨Q0, hQ0, fun x t ht hQ y hy => ?_⟩
  obtain ⟨hpos, kappa, P, hk, hP, hbase, hmodel, hle⟩ := hmain x t ht hQ y hy
  refine ⟨hpos, ?_⟩
  have hR : 0 ≤ Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) :=
    Real.rpow_nonneg hpos.le _
  calc Evolution.Curvature.mixedCurvatureNorm S _ a b t y
      ≤ Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) *
          Evolution.Curvature.mixedCurvatureNorm P.S _ a b 0 P.basepoint := hle
    _ ≤ Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) * C :=
        mul_le_mul_of_nonneg_left hmodel hR
    _ = C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) := by ring

def AncientModelMixedBound (a b : ℕ) (C : ℝ) : Prop :=
  ∀ (kappa : ℝ), 0 < kappa →
    ∀ (P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
      IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P → PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 →
        Evolution.Curvature.mixedCurvatureNorm P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a b 0 P.basepoint ≤ C

def AncientJetInhabited : Prop :=
  ∀ (kappa : ℝ) (P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
    IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P → PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 →
      Nonempty (MixedCurvatureJet P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

theorem ancientModelMixedBound_of_jetBound (a b : ℕ) {C : ℝ}
    (hjet : ∀ (kappa : ℝ), 0 < kappa →
      ∀ (P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P → PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 →
          ∀ J : MixedCurvatureJet P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval, J.norm a b 0 P.basepoint ≤ C)
    (hne : AncientJetInhabited.{u}) :
    AncientModelMixedBound.{u} a b C := by
  intro kappa hk P hP hbase
  obtain ⟨J⟩ := hne kappa P hP hbase
  have hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 → DifferentiableWithinAt ℝ
      (fun s : ℝ => Evolution.Curvature.mixedCurvatureTensor P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a q s P.basepoint) (Set.Iic 0) t :=
    fun q t ht =>
      ancientKappa_mixedCurvatureTensor_differentiableWithinAt_of_rmNormSqBounded P hP a q ht
  have hbridge : J.norm a b 0 P.basepoint = Evolution.Curvature.mixedCurvatureNorm P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a b 0 P.basepoint :=
    mixedCurvatureJet_norm_eq P.S J a P.basepoint hdiff b le_rfl
  rw [← hbridge]
  exact hjet kappa hk P hP hbase J

theorem exists_ancientModelMixedBound_of_localCurvatureBound (a b : ℕ)
    (hlocal : KLimLocalCurvatureBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) universalKappaConstant)
    (hgap : AncientKappaUniversalKappaGap.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (hne : AncientJetInhabited.{u}) :
    ∃ C : ℝ, 0 < C ∧ AncientModelMixedBound.{u} a b C := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_kappa_universal_derivatives_of_localCurvatureBound.{u} a b hlocal hgap
  exact ⟨C, hC, ancientModelMixedBound_of_jetBound a b hjet hne⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end HighCurvatureFlowBridge

section HighCurvatureDerivativeFrontier

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.DifferentialGeometry.Manifold ContDiff

section TensorSucc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem mixedCurvatureTensor_succ_apply (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (a b : ℕ) (t : ℝ) (x : M) (v : Fin (4 + a) → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    Evolution.Curvature.mixedCurvatureTensor S D a (b + 1) t x v =
      derivWithin (fun s : ℝ => Evolution.Curvature.mixedCurvatureTensor S D a b s x) D.carrier t v +
        ∑ j : Fin (4 + a), Evolution.Curvature.mixedCurvatureTensor S D a b t x
          (Function.update v j (ricciSharp (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x (v j))) := by
  simp only [Evolution.Curvature.mixedCurvatureTensor, DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin_succ, DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin,
    add_apply, covariantEndomorphismAction0S_apply]

end TensorSucc

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.DifferentialGeometry.Manifold ContDiff

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

universe u

section JetEndpoint

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem mixedCurvatureJet_norm_eq_of_regular (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S D) (J J' : MixedCurvatureJet S D) (a b : ℕ) (x : M) {t : ℝ}
    (ht : t ∈ D.regular) :
    J.norm a b t x = J'.norm a b t x :=
  (mixedCurvatureJet_norm_eq_mixedCurvatureNorm_of_regular S hS J a b x ht).trans
    (mixedCurvatureJet_norm_eq_mixedCurvatureNorm_of_regular S hS J' a b x ht).symm

omit [SigmaCompactSpace M] in
theorem mixedCurvatureJet_value_succ_leftEndpoint {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (J : MixedCurvatureJet S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (a b : ℕ) (x : M) (v : Fin (a + 4) → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    J.value a (b + 1) 0 x v =
      ∑ j : Fin (a + 4), J.value a b 0 x (Function.update v j
        (ricciEndAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric 0)
          (metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric 0) x) (v j))) := by
  have hmem : (0 : ℝ) ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier := ⟨le_rfl, hT⟩
  have hzero := DifferentialGeometry.Analysis.derivWithin_closedOpen_inter_Iic_leftEndpoint
    (fun s : ℝ => J.value a b s x v) hT
  have h := J.time a b 0 hmem x v
  rw [hzero, zero_add] at h
  exact h

end JetEndpoint

section Frontier

def HighCurvatureDerivativePullback (a b : ℕ) (eta : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (_ : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_ : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
    ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
      ∀ y ∈ DifferentialGeometry.riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
          (eta / Real.sqrt (S.scalar t x)),
        0 < S.scalar t y ∧
          ∃ (kappa : ℝ) (P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
            0 < kappa ∧ IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P ∧
              PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 ∧
              Evolution.Curvature.mixedCurvatureNorm S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) a b t y ≤
                Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) *
                  Evolution.Curvature.mixedCurvatureNorm P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a b 0 P.basepoint

theorem jetLocalBound_of_isEmpty (a b : ℕ) {C eta : ℝ}
    (h : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
      IsEmpty (MixedCurvatureJet S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))) :
    JetLocalBound.{u} a b C eta := by
  intro M _ _ _ _ _ _ _ T hT S _ _
  refine ⟨1, one_pos, fun J x t ht hQ y hy => False.elim ((h M T hT S).false J)⟩

theorem ancientModelMixedBound_of_universalMixedJetBound (a b : ℕ) {C : ℝ}
    (h : UniversalMixedJetBound.{u} a b C) :
    AncientModelMixedBound.{u} a b C := by
  intro kappa _ P hP hbase
  have h0 := h kappa P hP 0 le_rfl P.basepoint
  rw [hbase, Real.one_rpow, mul_one] at h0
  exact h0

theorem mixedNormLocalBound_of_derivativePullback (a b : ℕ) {C eta : ℝ}
    (hpb : HighCurvatureDerivativePullback.{u} a b eta)
    (hM : AncientModelMixedBound.{u} a b C) :
    MixedNormLocalBound.{u} a b C eta := by
  intro M _ _ _ _ _ _ _ T hT S hS o
  obtain ⟨Q0, hQ0, hmain⟩ := hpb M T hT S hS o
  refine ⟨Q0, hQ0, fun x t ht hQ y hy => ?_⟩
  obtain ⟨hpos, kappa, P, hk, hP, hbase, hle⟩ := hmain x t ht hQ y hy
  refine ⟨hpos, ?_⟩
  have hR : 0 ≤ Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) :=
    Real.rpow_nonneg hpos.le _
  calc Evolution.Curvature.mixedCurvatureNorm S _ a b t y
      ≤ Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) *
          Evolution.Curvature.mixedCurvatureNorm P.S _ a b 0 P.basepoint := hle
    _ ≤ Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) * C :=
        mul_le_mul_of_nonneg_left (hM kappa hk P hP hbase) hR
    _ = C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) := by ring

theorem high_curvature_derivatives_of_derivativePullback (a b : ℕ) {C eta : ℝ}
    (hC : 0 < C) (heta : 0 < eta)
    (hpb : HighCurvatureDerivativePullback.{u} a b eta)
    (hU : UniversalMixedJetBound.{u} a b C) :
    ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧ JetLocalBound.{u} a b C eta :=
  exists_jetLocalBound_of_exists_mixedNormLocalBound a b
    ⟨C, eta, hC, heta,
      mixedNormLocalBound_of_derivativePullback a b hpb
        (ancientModelMixedBound_of_universalMixedJetBound a b hU)⟩

end Frontier

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end HighCurvatureDerivativeFrontier

section HighCurvatureDerivativeEstimate

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

def HighCurvatureDerivativePullbackCore (a b : ℕ) (eta : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (_ : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_ : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
    ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
      ∀ y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
          (eta / Real.sqrt (S.scalar t x)),
        0 < S.scalar t y ∧
          ∃ (kappa : ℝ) (P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
            IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P ∧
              PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 ∧
              Evolution.Curvature.mixedCurvatureNorm S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) a b t y ≤
                Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) *
                  Evolution.Curvature.mixedCurvatureNorm P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a b 0 P.basepoint

theorem derivativePullback_iff_core (a b : ℕ) (eta : ℝ) :
    HighCurvatureDerivativePullback.{u} a b eta ↔
      HighCurvatureDerivativePullbackCore.{u} a b eta := by
  constructor
  · intro h M _ _ _ _ _ _ _ T hT S hS o
    obtain ⟨Q0, hQ0, hmain⟩ := h M T hT S hS o
    exact ⟨Q0, hQ0, fun x t ht hQ y hy => by
      obtain ⟨hpos, kappa, P, _hk, hP, hbase, hle⟩ := hmain x t ht hQ y hy
      exact ⟨hpos, kappa, P, hP, hbase, hle⟩⟩
  · intro h M _ _ _ _ _ _ _ T hT S hS o
    obtain ⟨Q0, hQ0, hmain⟩ := h M T hT S hS o
    exact ⟨Q0, hQ0, fun x t ht hQ y hy => by
      obtain ⟨hpos, kappa, P, hP, hbase, hle⟩ := hmain x t ht hQ y hy
      exact ⟨hpos, kappa, P, hP.kappa_pos, hP, hbase, hle⟩⟩

def HighCurvatureDerivativePullbackInput (a b : ℕ) : Prop :=
  ∃ eta : ℝ, 0 < eta ∧ HighCurvatureDerivativePullback.{u} a b eta

theorem derivativePullbackInput_of_pullback {a b : ℕ} {eta : ℝ} (heta : 0 < eta)
    (h : HighCurvatureDerivativePullback.{u} a b eta) :
    HighCurvatureDerivativePullbackInput.{u} a b :=
  ⟨eta, heta, h⟩

theorem high_curvature_derivatives_of_derivativePullback_modelBound (a b : ℕ) {C eta : ℝ}
    (hC : 0 < C) (heta : 0 < eta) (hM : AncientModelMixedBound.{u} a b C)
    (hpb : HighCurvatureDerivativePullback.{u} a b eta) :
    ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (_hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
        ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ J : MixedCurvatureJet S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT), ∀ x t,
          t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
          ∀ y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
              (eta / Real.sqrt (S.scalar t x)),
            0 < S.scalar t y ∧ J.norm a b t y ≤
              C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) := by
  obtain ⟨C', eta', hC', heta', hJet⟩ :=
    exists_jetLocalBound_of_exists_mixedNormLocalBound a b
      ⟨C, eta, hC, heta, mixedNormLocalBound_of_derivativePullback a b hpb hM⟩
  exact ⟨C', eta', hC', heta', hJet⟩

theorem highCurvatureModelReduction_of_derivativePullback (a b : ℕ) {C eta : ℝ}
    (hM : AncientModelMixedBound.{u} a b C)
    (hpb : HighCurvatureDerivativePullback.{u} a b eta) :
    HighCurvatureModelReduction.{u} a b C eta := by
  intro M _ _ _ _ _ _ _ T hT S hS o
  obtain ⟨Q0, hQ0, hmain⟩ := hpb M T hT S hS o
  exact ⟨Q0, hQ0, fun x t ht hQ y hy => by
    obtain ⟨hpos, kappa, P, hk, hP, hbase, hle⟩ := hmain x t ht hQ y hy
    exact ⟨hpos, kappa, P, hk, hP, hbase, hM kappa hk P hP hbase, hle⟩⟩

section Vacuity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem derivativePullback_inner_of_nonpositive_scalar {a b : ℕ} {eta : ℝ}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hneg : ∀ t ∈ D.regular, ∀ x : M, S.scalar t x ≤ 0) :
    ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ D.regular → Q0 ≤ S.scalar t x →
      ∀ y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
          (eta / Real.sqrt (S.scalar t x)),
        0 < S.scalar t y ∧
          ∃ (kappa : ℝ) (P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
            IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P ∧
              PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 ∧
              Evolution.Curvature.mixedCurvatureNorm S D a b t y ≤
                Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) *
                  Evolution.Curvature.mixedCurvatureNorm P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval a b 0 P.basepoint := by
  refine ⟨1, one_pos, fun x t ht hQ => ?_⟩
  exact absurd hQ (not_le.mpr (lt_of_le_of_lt (hneg t ht x) zero_lt_one))

end Vacuity

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end HighCurvatureDerivativeEstimate

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.Basic

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing
namespace StageConstruction

open Filter Set _root_.Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

def IsStableNet
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) : Prop :=
  ∀ a b : Nat,
    (∀ᶠ k in atTop,
      Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
    (∀ᶠ k in atTop,
      ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k))

def HasStageRefine
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (r : Real) (hr : 0 ≤ r) : Prop :=
  ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
      (U : CenterMap.LiveSlot L inp.pack r → Set E)
      (C0 C1 : CenterMap.LiveSlot L inp.pack r → Set E)
      (aInf : (alpha : CenterMap.LiveSlot L inp.pack r) →
        Fin (inp.pack.A r) → E → Real)
      (Jinf Jbarinf : (alpha : CenterMap.LiveSlot L inp.pack r) →
        Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
      (gInf : CenterMap.LiveSlot L inp.pack r →
        E → (E →L[Real] E →L[Real] Real)),
    StageComparison.HasStageJetConvergence inp P L hr phi hphi U C0 C1
      aInf Jinf Jbarinf gInf

def HasStageRefineOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (r : Real) (hr : 0 ≤ r) : Prop :=
  ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
      (V U C0 C1 : CenterMap.LiveSlot L inp.pack r → Set E)
      (aInf : (alpha : CenterMap.LiveSlot L inp.pack r) →
        Fin (inp.pack.A r) → E → Real)
      (Jinf Jbarinf : (alpha : CenterMap.LiveSlot L inp.pack r) →
        Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
      (gInf : CenterMap.LiveSlot L inp.pack r →
        E → (E →L[Real] E →L[Real] Real)),
    StageComparison.HasStageJetConvergenceOn inp P L hr phi hphi chart
      V U C0 C1 aInf Jinf Jbarinf gInf

def HasStageSeed
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) : Prop :=
  IsStableNet inp P L0 ∧
    ∀ (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P), IsStableNet inp P L →
      ∀ (r : Real) (hr : 0 ≤ r),
        HasStageRefine inp P L r hr

def HasStageSeedOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X) : Prop :=
  IsStableNet inp P L0 ∧
    ∀ (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P), IsStableNet inp P L →
      ∀ (r : Real) (hr : 0 ≤ r),
        HasStageRefineOn inp P L chart r hr

theorem HasStageSeed.refine
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) (hstable : IsStableNet inp P L)
    (r : Real) (hr : 0 ≤ r) :
    HasStageRefine inp P L r hr :=
  hseed.2 L hstable r hr

theorem HasStageSeed.subseq
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (r : Real) (hr : 0 ≤ r) :
    HasStageRefine inp P (L0.subseq hψ) r hr := by
  apply hseed.refine inp P L0 (L0.subseq hψ) _ r hr
  exact Covering.GoodCovering.Sequence.NetLimitData.stable_subseq inp.decay P L0 hψ hseed.1

theorem HasStageSeedOn.refine
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) (hstable : IsStableNet inp P L)
    (r : Real) (hr : 0 ≤ r) :
    HasStageRefineOn inp P L chart r hr :=
  hseed.2 L hstable r hr

theorem HasStageSeedOn.subseq
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (r : Real) (hr : 0 ≤ r) :
    HasStageRefineOn inp P (L0.subseq hψ) chart r hr := by
  apply hseed.refine inp P L0 chart (L0.subseq hψ) _ r hr
  exact Covering.GoodCovering.Sequence.NetLimitData.stable_subseq inp.decay P L0 hψ hseed.1

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.MetricCompactBase.exists_stage_seed
    (b : MetricCompactness.MetricCompactBase (I := I) X)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    ∃ (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
        (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D
          (MetricCompactness.properMetricsOfCompleteConnected (I := I) hcomplete hconn)),
      HasStageSeed inp (MetricCompactness.properMetricsOfCompleteConnected (I := I) hcomplete hconn) L0 := by
  classical
  obtain ⟨aMin, haMin, hread⟩ :=
    CenterMap.Selection.exists_hat_center_of_mass_min (I := I) b.normalRadius b.realizes
      hcomplete hconn
  let c0 :=
    (8 * Real.exp b.decay.C / aMin) * b.normalRadius.metricCoerciveRatio
  obtain ⟨D, hD_one, _hmuD, hc0, h8, _h16, hradD, hradRatio, hcap⟩ :=
    b.exists_large_divisor_for_exponential_scales c0
  have hD : 0 < D := zero_lt_one.trans hD_one
  let inp := MetricCompactness.MetricCompactnessAssumptions.ofBase b D hD hcap
  have h8' : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D := by
    simpa only [inp, MetricCompactness.MetricCompactnessAssumptions.ofBase] using h8
  have hradD' : 2 * Covering.exponentialBallRadiusFactor inp.decay inp.D < inp.D := by
    simpa only [inp, MetricCompactness.MetricCompactnessAssumptions.ofBase] using hradD
  have hradRatio' : 2 * Covering.exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D := by
    simpa only [inp, MetricCompactness.MetricCompactnessAssumptions.ofBase] using hradRatio
  have hc0' :
      (8 * Real.exp inp.decay.C / aMin) * inp.normalRadius.metricCoerciveRatio <
        inp.normalRadius.metricCoerciveRatio * inp.D := by
    simpa only [inp, c0, MetricCompactness.MetricCompactnessAssumptions.ofBase] using hc0
  have hphys : 8 * Real.exp inp.decay.C < aMin * inp.D :=
    inp.physScale_of_extra haMin hc0'
  let P := MetricCompactness.properMetricsOfCompleteConnected (I := I) hcomplete hconn
  obtain ⟨L0, hstable0⟩ := inp.exists_stable_net P
  refine ⟨inp, L0, ?_⟩
  dsimp only [HasStageSeed]
  refine ⟨hstable0, ?_⟩
  intro L hstable r hr
  dsimp only [IsStableNet] at hstable
  dsimp only [HasStageRefine]
  obtain ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, hconv,
      hptsTail⟩ :=
    inp.exists_support_points_fin h8' hradRatio' P L hstable r hr hconn
  let Lphi := L.subseq hphi
  obtain ⟨q, δ, hqdata, hqWide, hqAcc, herr, hinvErr,
      hbranchTail, hscaleTail, hreadTail⟩ :=
    hread inp.divisor_pos hphys P Lphi inp.pack r
  have hqdata0 : ∀ gamma : CenterMap.LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rhoMin := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
        2 * rhoMin < (q gamma : Real) := by
    with_unfolding_all
      exact hqdata
  have hqWide0 : ∀ gamma : CenterMap.LiveSlot L inp.pack r,
      6 * (q gamma : Real) < inp.normalRadius.phaseRadius
        (L.rInf (gamma.1 : Nat) + 1) := by
    with_unfolding_all
      exact hqWide
  have hqAcc0 := hqAcc
  have herr0 := herr
  have hinvErr0 := hinvErr
  simp only [Lphi, Covering.GoodCovering.Sequence.NetLimitData.subseq] at hqAcc0 herr0 hinvErr0
  have hC1q : ∀ gamma : CenterMap.LiveSlot L inp.pack r,
      C1 gamma ⊆ Metric.ball 0 ((q gamma : Real) / 2) := by
    intro gamma z hz
    have hconv0 := hconv
    dsimp only [CenterMap.Convergence.HasSupportedCenterMapConvergence] at hconv0
    have hzBall := (hconv0.2.1 gamma)
      ((hconv0.2.2.2.2.2.1 gamma) hz)
    have hlam := Gluing.Source.lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (gamma.1 : Nat)
    have hqGamma := hqdata0 gamma
    dsimp only at hqGamma
    rw [Metric.mem_ball] at hzBall ⊢
    linarith [hqGamma.2.2.2]
  have hcapTail : ∀ᶠ n in Filter.atTop,
      CenterMap.Construction.HasSupportedCenterMapConstruction (I := I) inp P L r hr phi hphi n
        hcomplete hconn U aInf q δ := by
    filter_upwards [hptsTail, hreadTail] with n hn hreadN
    let Y := X.obj (Lphi.φ n)
    let : TopologicalSpace Y.M := Y.topology
    let : ChartedSpace H Y.M := Y.charted
    let : IsManifold I ∞ Y.M := Y.smooth
    let : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    let : SigmaCompactSpace Y.M := Y.sigmaCompact
    let : T2Space Y.M := Y.t2
    let : ConnectedSpace Y.M := hconn (Lphi.φ n)
    let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    let : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    let : T3Space Y.M := inferInstance
    let : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
      Y.riemBundle (I := I)
    let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    let : IsContinuousRiemannianBundle E
        (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
    let : EMetricSpace Y.M := Y.emetricSpace (I := I)
    let : CompleteSpace Y.M :=
      CheegerGromov.Pointed.MetricComplete.complete (I := I) Y (hcomplete.complete (Lphi.φ n))
    let : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    let beta := fun (k : Nat) (alpha : CenterMap.LiveSlot L inp.pack r) =>
      CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
    let weightInf := fun (alpha : CenterMap.LiveSlot L inp.pack r) (z : E)
        (gamma : Fin (inp.pack.A r)) =>
      CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw
          (aInf alpha (AtomWeights.baseIndex inp.decay inp.realizes inp.pack hr))
          (aInf alpha) (AtomWeights.baseIndex inp.decay inp.realizes inp.pack hr))
        z gamma
    let chi := fun (alpha : CenterMap.LiveSlot L inp.pack r) =>
      NormalCoordinates.normalChartAt (I := I) Y.metric (beta n alpha)
    let sourceBall := Lphi.hatSourceBall inp.decay P r n
    let sourcePatch : CenterMap.LiveSlot L inp.pack r → Set Y.M := fun alpha =>
      sourceBall ∩ (chi alpha).source ∩ (chi alpha) ⁻¹' U alpha
    let localWeight := fun (alpha : CenterMap.LiveSlot L inp.pack r)
        (x : Y.M) (gamma : Fin (inp.pack.A r)) =>
      weightInf alpha (chi alpha x) gamma
    let pairPoints : (alpha : CenterMap.LiveSlot L inp.pack r) →
        Gluing.Transition.InterSlot L inp.pack r alpha → Nat → Nat → Y.M → Y.M :=
      fun alpha target a b x =>
        (chi alpha).symm
          (NormalCoordinates.Metric.normalTransition (I := I) (X.obj (Lphi.φ b))
            (beta b target.1) (beta b alpha)
            (NormalCoordinates.Metric.normalTransition (I := I) (X.obj (Lphi.φ a))
              (beta a alpha) (beta a target.1) (chi alpha x)))
    let points := fun (alpha : CenterMap.LiveSlot L inp.pack r) =>
      CenterMap.Selection.totalPoints (X := X) pairPoints alpha
    dsimp only at hn hreadN
    rcases hn with ⟨hcompact, hcover, hhat, hweight, hpts⟩
    dsimp only [CenterMap.Construction.HasSupportedCenterMapConstruction]
    refine ⟨hcompact, ?_⟩
    dsimp only [CenterMap.Construction.HasSupportedFiniteCenterMapConstruction]
    have hlocal := fun alpha =>
      hreadN.2 alpha (sourcePatch alpha) (hhat alpha)
        (localWeight alpha) (hweight alpha) (points alpha) (hpts alpha)
    choose radSeq hpos hactive hsmall hcapLocal using hlocal
    refine ⟨radSeq, hcover, hhat, hweight, hpos, hactive, ?_, ?_⟩
    · intro epsilon hepsilon
      exact @exists_forall_two_tail_of_finite (CenterMap.LiveSlot Lphi inp.pack r) _
        (Finite.of_injective Subtype.val Subtype.val_injective) _
        (fun alpha a b x => radSeq alpha a b x < epsilon)
        (fun alpha => hsmall alpha epsilon hepsilon)
    · exact @exists_forall_two_tail_of_finite (CenterMap.LiveSlot Lphi inp.pack r) _
        (Finite.of_injective Subtype.val Subtype.val_injective) _ _ hcapLocal
  have hq : ∀ alpha : CenterMap.LiveSlot L inp.pack r, 0 < q alpha := by
    intro alpha
    have h := hqdata0 alpha
    dsimp only at h
    exact h.1
  have hδ : ∀ alpha : CenterMap.LiveSlot L inp.pack r, 0 < δ alpha := by
    intro alpha
    have h := hqdata0 alpha
    dsimp only at h
    exact h.2.1
  have hqWidePhi : ∀ alpha : CenterMap.LiveSlot L inp.pack r,
      6 * (q alpha : Real) < inp.normalRadius.phaseRadius
        (Lphi.rInf (alpha.1 : Nat) + 1) := by
    simpa only [Lphi, Covering.GoodCovering.Sequence.NetLimitData.subseq] using hqWide0
  let ScaleAt : Nat → Prop := fun n =>
    ∀ gamma : CenterMap.LiveSlot L inp.pack r,
      let Rgamma := Lphi.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      let x := CenterMap.seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).topology
      letI : ChartedSpace H (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).charted
      letI : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
        (X.obj (Lphi.φ n)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆
          NormalCoordinates.Metric.normalQuarter (I := I) (X.obj (Lphi.φ n)) x ∧
        rho ≤ inp.normalBounds.radius (Lphi.φ n) x ∧
        rho / 2 ≤ Exponential.GaussLemma.metricCoerciveExpRadius
          (I := I) (X.obj (Lphi.φ n)).metric x
  let Q : Nat → Prop := fun n =>
    CenterMap.Construction.HasSupportedCenterMapConstruction (I := I) inp P L r hr phi hphi n
        hcomplete hconn U aInf q δ ∧
      ScaleAt n
  have hQ : ∀ᶠ n in Filter.atTop, Q n := by
    filter_upwards [hcapTail, hscaleTail] with n hcapN hscaleN
    exact ⟨hcapN, hscaleN⟩
  obtain ⟨psi, hpsi, gInf, deltaInf, e, eInf,
      _hcenter0, hQAll, hmetric0, hbranchAll, hpair0⟩ :=
    inp.exists_diagonal_subsequence_of_eventually P Lphi r hcomplete hconn aMin q δ hq hδ
      hqWidePhi hqAcc0 herr0 hinvErr0 hbranchTail Q hQ
  let theta := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  let Ltheta := L.subseq htheta
  have hconvTheta :
      CenterMap.Convergence.HasSupportedCenterMapConvergence (I := I) inp P L r hr theta htheta U C0 C1
        aInf Jinf Jbarinf := by
    simpa only [theta] using
      CenterMap.Convergence.HasSupportedCenterMapConvergence.subseq inp P L r hr hphi U C0 C1 aInf Jinf Jbarinf
        hconv hpsi
  have hmetric : ∀ alpha : CenterMap.LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      let Ualpha := Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha)
      ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts Ualpha
        (fun n => NormalCoordinates.Metric.normalCoordMetric (I := I)
          (X.obj (Ltheta.φ n))
          (CenterMap.seqCenterD inp.decay P Ltheta n (alpha.1 : Nat)))
        (gInf alpha) ∧
      ∀ z ∈ Ualpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
          gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro alpha
    with_unfolding_all
      exact hmetric0 alpha
  have hbranchTheta : ∀ n,
      CenterOfMass.Construction.HasControlledLiveNormalBranches (I := I) P Ltheta inp.pack r n
        hcomplete aMin q δ := by
    intro n
    with_unfolding_all
      exact hbranchAll n
  have hscaleAll : ∀ n (gamma : CenterMap.LiveSlot L inp.pack r),
      let Rgamma := Ltheta.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      let x := CenterMap.seqCenterD inp.decay P Ltheta n (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).topology
      letI : ChartedSpace H (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).charted
      letI : IsManifold I ∞ (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (Ltheta.φ n)).M) :=
        (X.obj (Ltheta.φ n)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆
          NormalCoordinates.Metric.normalQuarter (I := I) (X.obj (Ltheta.φ n)) x ∧
        rho ≤ inp.normalBounds.radius (Ltheta.φ n) x ∧
        rho / 2 ≤ Exponential.GaussLemma.metricCoerciveExpRadius
          (I := I) (X.obj (Ltheta.φ n)).metric x := by
    intro n gamma
    have hn := hQAll n
    dsimp only [Q] at hn
    with_unfolding_all
      exact hn.2 gamma
  let index : Nat → Nat := fun n => Ltheta.φ n
  let Xtheta : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
  let c : CenterMap.LiveSlot L inp.pack r → ∀ n : Nat, (Xtheta.obj n).M :=
    fun alpha n => CenterMap.seqCenterD inp.decay P Ltheta n (alpha.1 : Nat)
  have hpair : ∀ alpha,
      NormalCoordinates.DiagonalInverse.HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (c alpha) (q alpha) (q alpha / 2)
          (δ alpha) (deltaInf alpha) (e alpha) (eInf alpha) ∧
        ∀ n, NormalCoordinates.Phase.NormalDiagFence (I := I) (Xtheta.obj n)
          (c alpha n) (q alpha) (e alpha n) := by
    intro alpha
    with_unfolding_all
      exact hpair0 alpha
  obtain ⟨_W, _PhiInf, _rootRho, _Phi3, _hroot, _hreadRoot, hjet⟩ :=
    hconvTheta.exists_stage_tail inp aMin haMin hphys h8'
      hradRatio' P L hstable hr theta htheta U C0 C1 aInf Jinf Jbarinf
      hcomplete hconn q δ hqdata0 hqAcc0 hC1q hbranchTheta hscaleAll
      deltaInf e eInf (fun alpha => (hpair alpha).1)
      (fun alpha n => (hpair alpha).2 n)
  obtain ⟨hgp, _hrad⟩ :=
    inp.exponential_scale_tails h8' hradRatio' P L r
  have hgpTheta : Covering.ExponentialRadiusScaleTail (I := I) inp.decay inp.D P
      (L.subseq htheta) inp.pack r :=
    hgp.subseq inp.decay inp.D P L inp.pack r htheta
  have hbase : StageComparison.HasStageBaseTail (I := I) inp P L hr theta htheta := by
    dsimp only [StageComparison.HasStageBaseTail]
    filter_upwards [hgpTheta] with k hk
    intro l
    exact StageComparison.stageCompare_base inp P (L.subseq htheta) r hr k l
  have hmetric' : ∀ alpha : CenterMap.LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      let Ualpha := Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha)
      C1 alpha ⊆ Ualpha ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts Ualpha
        (fun n => NormalCoordinates.Metric.normalCoordMetric (I := I)
          (X.obj ((L.subseq htheta).φ n))
          (CenterMap.seqCenterD inp.decay P (L.subseq htheta) n
            (alpha.1 : Nat)))
        (gInf alpha) ∧
      ∀ z ∈ Ualpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
          gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro alpha
    rcases hmetric alpha with ⟨hgInf, hconvMetric, hequiv⟩
    refine ⟨?_, hgInf, hconvMetric, hequiv⟩
    have hqPos : 0 < (q alpha : Real) := by
      exact_mod_cast (hqdata0 alpha).1
    have hhalfSix : (q alpha : Real) / 2 < 6 * (q alpha : Real) := by
      linarith
    have hhalfPhase : (q alpha : Real) / 2 <
        inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1) :=
      hhalfSix.trans (hqWide0 alpha)
    exact (hC1q alpha).trans (_root_.Metric.ball_subset_ball hhalfPhase.le)
  refine ⟨theta, htheta, U, C0, C1, aInf, Jinf, Jbarinf, gInf, ?_⟩
  dsimp only [StageComparison.HasStageJetConvergence]
  exact ⟨hconvTheta, hmetric', hjet, hbase⟩

end StageConstruction
end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing

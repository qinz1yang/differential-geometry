module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Convergence.HigherRegularity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.MetricLimits
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageConstruction.Diagonal

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov


open Set _root_.Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

namespace BoundedGeometry.NormalChart.BoundedGeometryNormalChartData

theorem stage_root_tail
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj j))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : Gluing.CenterMap.LiveSlot L inp.pack r → NNReal)
    (δ : Gluing.CenterMap.LiveSlot L inp.pack r → Real)
    (hqdata : ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24)
    (hbranch : ∀ᶠ n in Filter.atTop,
      ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rho := aMin * inp.decay.mu Rgamma
        let x0 := Gluing.CenterMap.seqCenterD inp.decay P (L.subseq hphi) n
          (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).topology
        letI : ChartedSpace H (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).charted
        letI : IsManifold I ∞ (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).smooth
        letI : T2Space
            (TangentBundle I (X.obj ((L.subseq hphi).φ n)).M) :=
          (X.obj ((L.subseq hphi).φ n)).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj ((L.subseq hphi).φ n))
              (hcomplete.complete ((L.subseq hphi).φ n))
              x0 (q gamma) (δ gamma) e
              (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj ((L.subseq hphi).φ n))
              x0 (q gamma) e
                (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            ApproximatesLinearOn
              (e.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e.target
              (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                  (E × E) →L[Real] (E × E))‖₊ *
                (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))‖₊⁻¹ -
                  PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
            rho ≤ (d.chart ((L.subseq hphi).φ n) x0).radius / 4)
    (alpha : Gluing.CenterMap.LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (hdiag :
      let Lphi := L.subseq hphi
      ∀ n, NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (δ alpha) (e n)
        (c := d.chart (Lphi.φ n)
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (hfence :
      let Lphi := L.subseq hphi
      ∀ n, NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj (Lphi.φ n))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (e n)
        (c := d.chart (Lphi.φ n)
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (W : Set E) (PhiInf : E → E) (rootRho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : Gluing.CenterMap.Convergence.HasStageRootCube inp P L hr phi C1 alpha e
      W PhiInf rootRho Phi3 (chart := d.chart)) :
    Gluing.StageComparison.HasStageRootChartEquation inp P L hr phi hphi C0 alpha Phi3
      (chart := d.chart) := by
  dsimp only [Gluing.StageComparison.HasStageRootChartEquation]
  rcases hroot with
    ⟨_hW, _hWcpt, hC1W, hrootRho, hPhiInf, _htriple,
      Nroot, hrootTail⟩
  have heps : 0 < rootRho / 4 := by positivity
  obtain ⟨rad, hrad, hradSmall, Ncm, hcmTail⟩ :=
    d.cm_tail inp aMin haMin hphys P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn q δ
      hqdata hbranch alpha (rootRho / 4) heps
  obtain ⟨Ntgt, htgtTail⟩ :=
    d.points_target_tail inp aMin haMin hphys P L hstable hr
      phi hphi U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn
      q δ hqdata
  refine ⟨max Nroot (max Ncm Ntgt), ?_⟩
  intro k hk l hl z hz hx
  have hkRoot : Nroot ≤ k := by omega
  have hlRoot : Nroot ≤ l := by omega
  have hkCm : Ncm ≤ k := by omega
  have hlCm : Ncm ≤ l := by omega
  have hkTarget : Ntgt ≤ k := by omega
  have hlTarget : Ntgt ≤ l := by omega
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : IsManifold I 1 Yl.M := IsManifold.of_le
    (I := I) (M := Yl.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : T2Space Yl.M := Yl.t2
  let : ConnectedSpace Yl.M := hconn (Lphi.φ l)
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Yl.M :=
    Manifold.metrizableSpace I Yl.M
  let : T3Space Yl.M := inferInstance
  let : RiemannianBundle (fun y : Yl.M ↦ TangentSpace I y) :=
    Yl.riemBundle (I := I)
  let : (y : Yl.M) → InnerProductSpace Real (TangentSpace I y) :=
    Yl.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Yl.M ↦ TangentSpace I y) :=
    Yl.riemBundle_cont (I := I)
  let : EMetricSpace Yl.M := Yl.emetricSpace (I := I)
  let : CompleteSpace Yl.M :=
    CheegerGromov.Pointed.MetricComplete.complete (I := I) Yl (hcomplete.complete (Lphi.φ l))
  let : MetricSpace Yl.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Yl.M)
  let chiK := d.chart (Lphi.φ k)
    (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let chiL := d.chart (Lphi.φ l)
    (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let mu := Gluing.CenterMap.Construction.stageWeightSub inp P L hr phi alpha k
    (chart := d.chart)
  let stagePoints := fun w gamma =>
    chiL.hom (Gluing.CenterMap.Construction.stagePointsSub inp P L phi alpha k l w gamma
      (chart := d.chart))
  let qstar := chiL.hom
  let p := qstar z
  let x0 := Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let join := Comparison.Convexity.minJoin (I := I) Yl.metric (NormalCoordinates.Phase.normal_enorm (I := I) Yl)
  let points := CenterOfMass.Average.centerAverage.activeFill mu stagePoints qstar z
  have hcmOut := hcmTail k hkCm l hlCm z hz
  dsimp only at hcmOut
  rcases hcmOut with ⟨hcm, hstrict, hcoord⟩
  let c := CenterOfMass.centerOfMass (I := I) Yl.metric (mu z) points join p rad hcm
  let zc := chiL.inv c
  let xi : Fin (inp.pack.A r) → E := fun i => chiL.inv (points i)
  have hzcClose : dist zc z < rootRho := by
    have hfour : 4 * rad < rootRho := by nlinarith [hradSmall]
    have hcoordLe : dist zc z ≤ 4 * rad := by
      simpa only [zc, c, mu, points, join, p, qstar, stagePoints, chiL] using
        hcoord
    exact hcoordLe.trans_lt hfour
  dsimp only [CenterOfMass.Construction.HasLiveChartCenterSolution, Gluing.CenterMap.Construction.HasChartCenterOfMassSolution] at hstrict
  rcases hstrict with ⟨hqSel, eSel, heSel, hfSel, hread⟩
  rcases hread with ⟨hcTarget, hsol⟩
  let chartSel := chiL
  have hsolSel : CenterOfMass.NormalCoordinates.HasCenterOfMassChartSolution (I := I) Yl.metric
      (NormalCoordinates.Phase.normal_enorm (I := I) Yl) x0 chartSel
      (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Yl
        (hcomplete.complete (Lphi.φ l))
        x0 hqSel heSel) zc (mu z, xi) := by
    with_unfolding_all
      exact hsol
  have htgtSel : ∀ i, (zc, xi i) ∈ eSel.target := by
    intro i
    have hzcTarget : chartSel.hom zc ∈ chartSel.restrictBall.target := by
      have hmap := chartSel.restrictBall.map_source hsolSel.1
      change chartSel.hom zc ∈ chartSel.restrictBall.target at hmap
      exact hmap
    have hxiTarget :
        chartSel.hom (xi i) ∈ chartSel.restrictBall.target := by
      have hmap := chartSel.restrictBall.map_source (hsolSel.2.1 i)
      change chartSel.hom (xi i) ∈ chartSel.restrictBall.target at hmap
      exact hmap
    have hout := NormalCoordinates.Phase.IsNormalDiag.target_of_inv_dom (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
      x0 hqSel heSel hzcTarget hxiTarget (hsolSel.2.2.1 i).1
    have hzcDecode : chartSel.inv (chartSel.hom zc) = zc :=
      chartSel.hom.left_inv (chartSel.ball_subset hsolSel.1)
    have hxiDecode : chartSel.inv (chartSel.hom (xi i)) = xi i :=
      chartSel.hom.left_inv (chartSel.ball_subset (hsolSel.2.1 i))
    have hout' :
        (chartSel.inv (chartSel.hom zc),
          chartSel.inv (chartSel.hom (xi i))) ∈ eSel.target := by
      with_unfolding_all
        exact hout
    rwa [hzcDecode, hxiDecode] at hout'
  have hselZero : CenterOfMass.NormalCoordinates.invVelocitySum eSel (mu z) xi zc = 0 :=
    (NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
      x0 hqSel heSel hfSel zc (mu z) xi htgtSel).mp
        hsolSel.2.2.2.1
  have heCanon : NormalCoordinates.Phase.IsNormalDiag (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) x0
      (q alpha) (δ alpha) (e l) (c := chiL) := by
    simpa only [Lphi, Yl, x0, chiL] using hdiag l
  have hfCanon : NormalCoordinates.Phase.NormalDiagFence (I := I) Yl x0
      (q alpha) (e l) (c := chiL) := by
    simpa only [Lphi, Yl, x0, chiL] using hfence l
  have heq : e l ≈ eSel :=
    NormalCoordinates.Phase.IsNormalDiag.eqOnSource (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) x0
      heCanon hfCanon heSel hfSel
  have hcanonXiZero : CenterOfMass.NormalCoordinates.invVelocitySum (e l) (mu z) xi zc = 0 := by
    calc
      CenterOfMass.NormalCoordinates.invVelocitySum (e l) (mu z) xi zc =
          CenterOfMass.NormalCoordinates.invVelocitySum eSel (mu z) xi zc :=
        (CenterOfMass.NormalCoordinates.invVelocitySum_congr_br eSel (e l) (mu z) xi zc
          (Setoid.symm heq)
          (fun i _hne => by
            simpa only [zc, xi, c, mu, points, join, p] using
              htgtSel i)).symm
      _ = 0 := hselZero
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
      alpha
  have hzU : z ∈ U alpha :=
    hC1U (interior_subset (hC01 hz))
  have hxi : ∀ i, mu z i ≠ 0 →
      xi i = Gluing.CenterMap.Construction.stagePointsSub inp P L phi alpha k l z i
        (chart := d.chart) := by
    intro i hi
    have hdecode :=
      htgtTail k hkTarget l hlTarget alpha z hzU i hi
    dsimp only at hdecode
    dsimp only [xi, points]
    simp only [CenterOfMass.Average.centerAverage.activeFill, hi, ↓reduceIte]
    change chiL.inv
      (chiL.hom
        (Gluing.CenterMap.Construction.stagePointsSub inp P L phi alpha k l z i
          (chart := d.chart))) =
      Gluing.CenterMap.Construction.stagePointsSub inp P L phi alpha k l z i
        (chart := d.chart)
    rw [hdecode.1]
    exact hdecode.2
  have hcanonPointsZero : CenterOfMass.NormalCoordinates.invVelocitySum (e l) (mu z)
      (Gluing.CenterMap.Construction.stagePointsSub inp P L phi alpha k l z
        (chart := d.chart)) zc = 0 := by
    calc
      CenterOfMass.NormalCoordinates.invVelocitySum (e l) (mu z)
          (Gluing.CenterMap.Construction.stagePointsSub inp P L phi alpha k l z
            (chart := d.chart)) zc =
          CenterOfMass.NormalCoordinates.invVelocitySum (e l) (mu z) xi zc :=
        (CenterOfMass.NormalCoordinates.invVelocitySum_congr_ne (e l) (mu z) xi
          (Gluing.CenterMap.Construction.stagePointsSub inp P L phi alpha k l z
            (chart := d.chart)) zc hxi).symm
      _ = 0 := hcanonXiZero
  have hstageZero : Gluing.CenterMap.Convergence.stageInvVelocitySub inp P L hr phi alpha e
      l k l (z, zc) (chart := d.chart) = 0 := by
    simpa only [Gluing.CenterMap.Convergence.stageInvVelocitySub, Gluing.CenterMap.Construction.stageConfigurationSub, mu] using hcanonPointsZero
  have hzC1 : z ∈ C1 alpha := interior_subset (hC01 hz)
  have hzClosure : z ∈ closure W := subset_closure (hC1W hzC1)
  have hrootData := hrootTail l hlRoot k hkRoot l hlRoot
  have hspec := hrootData.2 z hzClosure
  rcases hspec with
    ⟨_hPhiClose, _hPhiZero, _hInvertible, _hPhiTarget, huniq⟩
  have hPhiInfZ : PhiInf z = z := by
    simpa only [id_eq] using hPhiInf hzC1
  have hzcTube : dist zc (PhiInf z) < rootRho := by
    rw [hPhiInfZ]
    exact hzcClose
  have hcenterRoot : zc = Phi3 l k l z :=
    (huniq zc hzcTube).mp hstageZero
  let x : Yk.M := chiK.hom z
  let i0 := Gluing.AtomWeights.baseIndex inp.decay inp.realizes inp.pack hr
  let muM := fun (y : Yk.M) (gamma : Fin (inp.pack.A r)) =>
    CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw
        (Gluing.AtomWeights.seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k i0)
        (Gluing.AtomWeights.seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k) i0)
      y gamma
  let qstarM : Yk.M → Yl.M := fun _ => p
  let pM : Yk.M → Yl.M := fun _ => p
  let radM : Yk.M → Real := fun _ => rad
  have hseqAtom :
      Gluing.AtomWeights.seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k =
        Gluing.AtomWeights.seqAtom inp.decay inp.divisor_pos P L inp.pack r (phi k) := by
    funext gamma
    simpa only [Lphi] using
      Gluing.AtomWeights.seqAtom_subseq inp.decay inp.divisor_pos P L inp.pack r hphi k gamma
  have hmu : muM x = mu z := by
    funext gamma
    dsimp only [muM, x, mu, i0]
    rw [hseqAtom]
    simpa only [Lphi, chiK,
      Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply, Gluing.CenterMap.seqCenterD_subseq,
      NormalCoordinates.NormalChartFamily.hom] using
        (Gluing.CenterMap.Construction.stageWeightSub_eq (I := I) inp P L hr phi alpha k z gamma
          (chart := d.chart)).symm
  have hptsEq : CenterOfMass.Average.centerAverage.activeFill muM
      (Gluing.StageComparison.stageTarget inp P Lphi r k l (chart := d.chart))
      qstarM x = points := by
    dsimp only [points]
    funext gamma
    simp only [CenterOfMass.Average.centerAverage.activeFill]
    rw [congrFun hmu gamma]
    by_cases hi : mu z gamma = 0
    · simp only [hi, ↓reduceIte, qstarM, qstar, p]
    · simp only [hi, ↓reduceIte]
      have hdecode :=
        htgtTail k hkTarget l hlTarget alpha z hzU gamma hi
      dsimp only at hdecode
      simpa only [x, stagePoints, chiK, Lphi] using hdecode.1.symm
  have hcmM : CenterOfMass.CenterOfMassConditions (I := I) Yl.metric (muM x)
      (CenterOfMass.Average.centerAverage.activeFill muM
        (Gluing.StageComparison.stageTarget inp P Lphi r k l (chart := d.chart))
        qstarM x) join (pM x) (radM x) := by
    rw [hmu, hptsEq]
    simpa only [pM, radM] using hcm
  have hmap := Gluing.StageComparison.stageCompare_eq_cm (I := I) inp P Lphi r hr hconn
    k l qstarM join pM radM x hx (chart := d.chart) hcmM
  have hcGlobal : c = CenterOfMass.centerOfMass (I := I) Yl.metric (muM x)
      (CenterOfMass.Average.centerAverage.activeFill muM
        (Gluing.StageComparison.stageTarget inp P Lphi r k l (chart := d.chart))
        qstarM x) join (pM x) (radM x) hcmM := by
    apply CenterOfMass.centerOfMass.unique hcmM c
    intro y
    rw [hmu, hptsEq]
    simpa only [c] using CenterOfMass.centerOfMass.min hcm y
  have hmapC :
      Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) = c :=
    hmap.trans hcGlobal.symm
  have hchartDiagonalInverseCoordinates :
      chiL.inv
          (Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l x
            (chart := d.chart)) =
        Phi3 l k l z := by
    rw [hmapC]
    exact hcenterRoot
  have hrootBall : Phi3 l k l z ∈ Metric.ball 0 chiL.radius := by
    rw [← hcenterRoot]
    simpa only [zc, x0, chartSel, chiL] using hsolSel.1
  have hdecode : chiL.hom zc = c := by
    have hright := chiL.restrictBall.right_inv hcTarget
    with_unfolding_all
      exact hright
  have hmapDecode :
      Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) =
        chiL.hom (Phi3 l k l z) := by
    calc
      Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) = c := hmapC
      _ = chiL.hom zc := hdecode.symm
      _ = chiL.hom (Phi3 l k l z) :=
        congrArg chiL.hom hcenterRoot
  have htarget :
      Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) ∈ chiL.hom.target := by
    rw [hmapDecode]
    exact chiL.hom.map_source (chiL.ball_subset hrootBall)
  exact ⟨hchartDiagonalInverseCoordinates, hrootBall, hmapDecode, htarget⟩

end BoundedGeometry.NormalChart.BoundedGeometryNormalChartData

theorem Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn.stage_jet_of_root
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi chart
      U C0 C1 aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rootRho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : HasStageRootCube inp P L hr phi C1 alpha e
      W PhiInf rootRho Phi3 (chart := chart))
    (hread : StageComparison.HasStageRootChartEquation inp P L hr phi hphi C0 alpha Phi3
      (chart := chart))
    (R : Real) (hRr : R < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := chart (Lphi.φ l)
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      let Fkl := fun w =>
        chiL.inv
          (StageComparison.stageComparisonMap inp P Lphi r hr k l
            (chiK.hom w) (chart := chart))
      z ∈ interior (C0 alpha) →
      chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k →
        StageComparison.stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart) ∈ chiL.restrictBall.target ∧
          ContDiffAt Real ∞ Fkl z ∧
          ∀ j ≤ p, Analysis.Calculus.MapConvergence.mapDerivNorm j Fkl id z ≤ eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  let Lphi := L.subseq hphi
  let Psi : Nat → Nat → E → E := fun k l =>
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := chart (Lphi.φ l)
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    fun w => chiL.inv
      (StageComparison.stageComparisonMap inp P Lphi r hr k l
        (chiK.hom w) (chart := chart))
  let S : Nat → E → Prop := fun k z =>
    let Yk := X.obj (Lphi.φ k)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    z ∈ interior (C0 alpha) ∧
      chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k
  dsimp only [StageComparison.HasStageRootChartEquation] at hread
  obtain ⟨Nread, hreadTail⟩ := hread
  have hEq : ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      S k z → Psi k l =ᶠ[nhds z] Phi3 l k l := by
    refine ⟨Nread, ?_⟩
    intro k hk l hl z _hz hSz
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    let : TopologicalSpace Yl.M := Yl.topology
    let : ChartedSpace H Yl.M := Yl.charted
    let : IsManifold I ∞ Yl.M := Yl.smooth
    let : T2Space Yl.M := Yl.t2
    let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := chart (Lphi.φ l)
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    change z ∈ interior (C0 alpha) ∧
      chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k at hSz
    have hzU : z ∈ U alpha :=
      hC1U (interior_subset (hC01 (interior_subset hSz.1)))
    obtain ⟨hRad, _hMaps⟩ :=
      hdata.geom_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf k alpha
    have hzBall : z ∈ Metric.ball 0 chiK.radius := hRad hzU
    have hchi : ContinuousAt chiK.hom z :=
      chiK.smooth_to.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hzBall)
    have hbigNhd : Lphi.hatSourceBall inp.decay P r k ∈
        nhds (chiK.hom z) :=
      Covering.GoodCovering.Sequence.NetLimitData.hatSource_nhds (I := I) (X := X) inp.decay P Lphi
        (n := k) (R := R) (s := r) hRr hSz.2
    have hsource : ∀ᶠ y in nhds z,
        chiK.hom y ∈ Lphi.hatSourceBall inp.decay P r k :=
      hchi.eventually hbigNhd
    have hreadKL := hreadTail k hk l hl
    change (fun w => chiL.inv
      (StageComparison.stageComparisonMap inp P Lphi r hr k l
        (chiK.hom w) (chart := chart))) =ᶠ[nhds z] Phi3 l k l
    filter_upwards [isOpen_interior.mem_nhds hSz.1, hsource] with y hy hySource
    exact (hreadKL y (interior_subset hy) hySource).1
  obtain ⟨N, hN⟩ := hroot.at_tail inp P L hr phi C1 alpha e
    W PhiInf rootRho Phi3 hC0 hC01 Psi S hEq p eps heps
  refine ⟨max N Nread, ?_⟩
  intro k hk l hl z hz
  dsimp only
  intro hzInt hxR
  have hSk : S k z := by
    dsimp only [S]
    exact ⟨hzInt, hxR⟩
  have hkRoot : N ≤ k := (Nat.le_max_left N Nread).trans hk
  have hlRoot : N ≤ l := (Nat.le_max_left N Nread).trans hl
  have hkRead : Nread ≤ k := (Nat.le_max_right N Nread).trans hk
  have hlRead : Nread ≤ l := (Nat.le_max_right N Nread).trans hl
  have hout := hN k hkRoot l hlRoot z hz hSk
  let Yk := X.obj (Lphi.φ k)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let chiK := chart (Lphi.φ k)
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let chiL := chart (Lphi.φ l)
    (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  have hxBig : chiK.hom z ∈ Lphi.hatSourceBall inp.decay P r k :=
    mem_of_mem_nhds (Covering.GoodCovering.Sequence.NetLimitData.hatSource_nhds
      (I := I) (X := X) inp.decay P Lphi
      (n := k) (R := R) (s := r) hRr hxR)
  have hreadAt := hreadTail k hkRead l hlRead z hz hxBig
  have htarget :
      StageComparison.stageComparisonMap inp P Lphi r hr k l
          (chiK.hom z) (chart := chart) ∈ chiL.restrictBall.target := by
    rw [hreadAt.2.2.1]
    exact chiL.restrictBall.map_source hreadAt.2.1
  refine ⟨htarget, ?_⟩
  simpa only [Psi] using hout

theorem Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn.stage_jet_tail
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi chart
      U C0 C1 aInf Jinf Jbarinf)
    (e : (alpha : LiveSlot L inp.pack r) →
      Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : LiveSlot L inp.pack r → Set E)
    (PhiInf : LiveSlot L inp.pack r → E → E)
    (rootRho : LiveSlot L inp.pack r → Real)
    (Phi3 : LiveSlot L inp.pack r → Nat → Nat → Nat → E → E)
    (hroot : ∀ alpha, HasStageRootCube inp P L hr phi C1 alpha
      (e alpha) (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha)
      (chart := chart))
    (hread : ∀ alpha,
      StageComparison.HasStageRootChartEquation inp P L hr phi hphi C0 alpha
        (Phi3 alpha) (chart := chart))
    (R : Real) (hRr : R < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    StageComparison.HasStageJetTail inp P L hr phi hphi C0 R p eps
      (chart := chart) := by
  classical
  dsimp only [StageComparison.HasStageJetTail]
  have hlocal := fun alpha : LiveSlot L inp.pack r =>
    hdata.stage_jet_of_root inp P L hr phi hphi chart U C0 C1
      aInf Jinf Jbarinf alpha (e alpha) (W alpha)
      (PhiInf alpha) (rootRho alpha) (Phi3 alpha) (hroot alpha)
      (hread alpha) R hRr p eps heps
  let := Fintype.ofFinite (LiveSlot L inp.pack r)
  choose N hN using hlocal
  refine ⟨Finset.univ.sup N, ?_⟩
  intro k hk l hl alpha z hz
  have hAlpha : N alpha ≤ Finset.univ.sup N :=
    Finset.le_sup (f := N) (Finset.mem_univ alpha)
  exact hN alpha k (hAlpha.trans hk) l (hAlpha.trans hl) z hz

namespace BoundedGeometry.NormalChart.BoundedGeometryNormalChartData

theorem stage_jet_tail
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj j))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : Gluing.CenterMap.LiveSlot L inp.pack r → NNReal)
    (δ : Gluing.CenterMap.LiveSlot L inp.pack r → Real)
    (hqdata : ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24)
    (hbranch : ∀ᶠ n in Filter.atTop,
      ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rho := aMin * inp.decay.mu Rgamma
        let x0 := Gluing.CenterMap.seqCenterD inp.decay P (L.subseq hphi) n
          (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).topology
        letI : ChartedSpace H (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).charted
        letI : IsManifold I ∞ (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).smooth
        letI : T2Space
            (TangentBundle I (X.obj ((L.subseq hphi).φ n)).M) :=
          (X.obj ((L.subseq hphi).φ n)).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj ((L.subseq hphi).φ n))
              (hcomplete.complete ((L.subseq hphi).φ n))
              x0 (q gamma) (δ gamma) e
              (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj ((L.subseq hphi).φ n))
              x0 (q gamma) e
                (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            ApproximatesLinearOn
              (e.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e.target
              (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                  (E × E) →L[Real] (E × E))‖₊ *
                (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))‖₊⁻¹ -
                  PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
            rho ≤ (d.chart ((L.subseq hphi).φ n) x0).radius / 4)
    (e : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Nat → OpenPartialHomeomorph (E × E) (E × E))
    (hdiag : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (δ alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (hfence : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj (Lphi.φ n))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (W : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (PhiInf : Gluing.CenterMap.LiveSlot L inp.pack r → E → E)
    (rootRho : Gluing.CenterMap.LiveSlot L inp.pack r → Real)
    (Phi3 : Gluing.CenterMap.LiveSlot L inp.pack r → Nat → Nat → Nat → E → E)
    (hroot : ∀ alpha, Gluing.CenterMap.Convergence.HasStageRootCube inp P L hr phi C1 alpha
      (e alpha) (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha)
      (chart := d.chart))
    (R : Real) (hRr : R < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    Gluing.StageComparison.HasStageJetTail inp P L hr phi hphi C0 R p eps
      (chart := d.chart) := by
  apply hdata.stage_jet_tail inp P L hr phi hphi d.chart U C0 C1
    aInf Jinf Jbarinf e W PhiInf rootRho Phi3 hroot
  · intro alpha
    exact d.stage_root_tail inp aMin haMin hphys P L hstable hr
      phi hphi U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn
      q δ hqdata hbranch alpha (e alpha) (hdiag alpha) (hfence alpha)
      (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha)
      (hroot alpha)
  · exact hRr
  · exact heps

theorem stage_base_tail
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi) :
    Gluing.StageComparison.HasStageBaseTail inp P L hr phi hphi (chart := d.chart) := by
  dsimp only [Gluing.StageComparison.HasStageBaseTail]
  exact Filter.Eventually.of_forall fun k l =>
    Gluing.StageComparison.stageCompare_base inp P (L.subseq hphi) r hr k l
      (chart := d.chart)

theorem exists_support_base
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (r : Real) (hr : 0 ≤ r)
    (hratio : 48 * aMin < d.ratio) :
    ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
        (U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
        (Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Gluing.Transition.InterSlot L inp.pack r alpha → E → E),
      Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
          U C0 C1 aInf Jinf Jbarinf ∧
        Gluing.StageComparison.HasStageBaseTail inp P L hr phi hphi
          (chart := d.chart) := by
  obtain ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, hdata⟩ :=
    d.exists_supported_center_map_convergence inp aMin hphys P L hstable hcomplete hconn
      r hr hratio
  exact ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, hdata,
    d.stage_base_tail inp P L hr phi hphi⟩

theorem exists_support_metric
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (r : Real) (hr : 0 ≤ r)
    (hratio : 48 * aMin < d.ratio) :
    ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
        (V U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
        (Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
        (gInf : Gluing.CenterMap.LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real)),
      (∀ alpha, V alpha =
        Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1))) ∧
        (∀ n (alpha : Gluing.CenterMap.LiveSlot L inp.pack r),
          inp.decay.dist ((L.subseq hphi).φ n)
            (Gluing.CenterMap.seqCenterD inp.decay P (L.subseq hphi) n
              (alpha.1 : Nat))
            (X.obj ((L.subseq hphi).φ n)).basepoint <
              L.rInf (alpha.1 : Nat) + 1) ∧
        Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
          U C0 C1 aInf Jinf Jbarinf ∧
        Gluing.StageComparison.HasStageMetricOn inp P L phi hphi d.chart V C1 gInf ∧
        Gluing.StageComparison.HasStageBaseTail inp P L hr phi hphi
          (chart := d.chart) := by
  classical
  obtain ⟨phi0, hphi0, U, C0, C1, aInf, Jinf, Jbarinf,
      hdata0, hbase0⟩ :=
    d.exists_support_base inp aMin hphys P L hstable hcomplete hconn
      r hr hratio
  let L0 := L.subseq hphi0
  obtain ⟨psi, gInf, hpsi, hcenter, hmetric⟩ :=
    d.exists_stage_metric inp P L0 r
  let phi := phi0 ∘ psi
  have hphi : StrictMono phi := hphi0.comp hpsi
  let V : Gluing.CenterMap.LiveSlot L inp.pack r → Set E := fun alpha =>
    Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1))
  have hdata : Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf :=
    hdata0.subseq inp P L r hr hphi0 d.chart
      U C0 C1 aInf Jinf Jbarinf hpsi
  have hbase : Gluing.StageComparison.HasStageBaseTail inp P L hr phi hphi
      (chart := d.chart) :=
    hbase0.subseq inp P L hr hphi0
      (chart := d.chart) (hψ := hpsi)
  have hcenter' : ∀ n (alpha : Gluing.CenterMap.LiveSlot L inp.pack r),
      inp.decay.dist ((L.subseq hphi).φ n)
        (Gluing.CenterMap.seqCenterD inp.decay P (L.subseq hphi) n (alpha.1 : Nat))
        (X.obj ((L.subseq hphi).φ n)).basepoint <
          L.rInf (alpha.1 : Nat) + 1 := by
    intro n alpha
    with_unfolding_all
      exact hcenter n alpha
  have hU8 : ∀ alpha : Gluing.CenterMap.LiveSlot L inp.pack r,
      U alpha ⊆ Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) := by
    have hcopy := hdata
    dsimp only [Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn] at hcopy
    exact hcopy.2.1
  have hstageMetric :
      Gluing.StageComparison.HasStageMetricOn inp P L phi hphi d.chart V C1 gInf := by
    intro alpha
    obtain ⟨hgInf, hconv, hequiv⟩ := hmetric alpha
    have hC1U : C1 alpha ⊆ U alpha :=
      (hdata.core_on inp P L r hr d.chart U C0 C1
        aInf Jinf Jbarinf alpha).2.2.2.2
    let Ralpha := L.rInf (alpha.1 : Nat) + 1
    have hhalf := Gluing.Source.lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (alpha.1 : Nat)
    have hmu : 0 < inp.decay.mu Ralpha := inp.decay.mu_pos Ralpha
    have hprod :
        48 * aMin * inp.decay.mu Ralpha <
          d.ratio * inp.decay.mu Ralpha :=
      mul_lt_mul_of_pos_right hratio hmu
    have hlam : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    have height :
        8 * L.lamInf (alpha.1 : Nat) <
          aMin * inp.decay.mu Ralpha := by
      dsimp only [Ralpha] at hhalf ⊢
      nlinarith
    have hfour :
        4 * (aMin * inp.decay.mu Ralpha) <
          d.ratio * inp.decay.mu Ralpha := by
      nlinarith [hprod, height, hlam]
    have hsmall :
        8 * L.lamInf (alpha.1 : Nat) < d.phaseRadius Ralpha := by
      dsimp only [BoundedGeometryNormalChartData.phaseRadius]
      nlinarith [height, hfour]
    have hC1V : C1 alpha ⊆ V alpha :=
      hC1U.trans <| (hU8 alpha).trans <|
        _root_.Metric.ball_subset_ball hsmall.le
    refine ⟨hC1V, ?_, ?_, ?_⟩
    · with_unfolding_all
        exact hgInf
    · with_unfolding_all
        exact hconv
    · with_unfolding_all
        exact hequiv
  exact ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf,
    fun _alpha => rfl, hcenter', hdata, hstageMetric, hbase⟩

theorem stage_jet_convergence_of_supported_center_maps_and_metrics
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (hratio : 48 * aMin < d.ratio)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (V U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (gInf : Gluing.CenterMap.LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hV : ∀ alpha, V alpha =
      Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1)))
    (hdata : Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (hmetric : Gluing.StageComparison.HasStageMetricOn inp P L phi hphi d.chart V C1 gInf)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hbase : Gluing.StageComparison.HasStageBaseTail inp P L hr phi hphi
      (chart := d.chart))
    (hcenter : ∀ n (alpha : Gluing.CenterMap.LiveSlot L inp.pack r),
      inp.decay.dist ((L.subseq hphi).φ n)
        (Gluing.CenterMap.seqCenterD inp.decay P (L.subseq hphi) n (alpha.1 : Nat))
        (X.obj ((L.subseq hphi).φ n)).basepoint ≤
          L.rInf (alpha.1 : Nat) + 1)
    (q : Gluing.CenterMap.LiveSlot L inp.pack r → NNReal)
    (hqdata : ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24) :
    Gluing.StageComparison.HasStageJetConvergenceOn (I := I) inp P L hr phi hphi d.chart
      V U C0 C1 aInf Jinf Jbarinf gInf := by
  classical
  obtain ⟨deltaStage, _deltaInf, e, _eInf, hpair, hstage⟩ :=
    d.exists_stage_pair inp P L phi hphi hcomplete hconn
      V C1 gInf hV hcenter hmetric q (fun alpha => by
        rcases hqdata alpha with
          ⟨hq, _hrho, _hrhoq, hqWide, hqAcc, herr, hinvErr⟩
        exact ⟨hq, hqWide, hqAcc, herr, hinvErr⟩)
  have hdiag : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (deltaStage alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))) := by
    intro alpha
    let Lphi := L.subseq hphi
    let index : Nat → Nat := fun n => Lphi.φ n
    let Xphi : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I) :=
      X.subseq index
    let dphi : BoundedGeometryNormalChartData (I := I) Xphi
        (inp.decay.subseq index) := d.subseq index
    let c : Gluing.CenterMap.LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
      fun beta n =>
        Gluing.CenterMap.seqCenterD inp.decay P Lphi n (beta.1 : Nat)
    simpa only [Lphi, index, Xphi, dphi, c,
      CheegerGromov.Pointed.PointedRiemannianSeq.subseq, BoundedGeometryNormalChartData.subseq] using
      (hpair alpha).2.2.2.2.2.1
  have hfence : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj (Lphi.φ n))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi n (alpha.1 : Nat))) := by
    intro alpha
    let Lphi := L.subseq hphi
    let index : Nat → Nat := fun n => Lphi.φ n
    let Xphi : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I) :=
      X.subseq index
    let dphi : BoundedGeometryNormalChartData (I := I) Xphi
        (inp.decay.subseq index) := d.subseq index
    let c : Gluing.CenterMap.LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
      fun beta n =>
        Gluing.CenterMap.seqCenterD inp.decay P Lphi n (beta.1 : Nat)
    dsimp only
    intro stage
    simpa only [Lphi, index, Xphi, dphi, c,
      CheegerGromov.Pointed.PointedRiemannianSeq.subseq, BoundedGeometryNormalChartData.subseq] using
      (hstage alpha stage).1
  have hinv : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, ApproximatesLinearOn
        ((e alpha n).symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        (e alpha n).target
        (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (d.phaseK (2 * q alpha)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q alpha))) := by
    intro alpha
    let Lphi := L.subseq hphi
    let index : Nat → Nat := fun n => Lphi.φ n
    let Xphi : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I) :=
      X.subseq index
    let dphi : BoundedGeometryNormalChartData (I := I) Xphi
        (inp.decay.subseq index) := d.subseq index
    let c : Gluing.CenterMap.LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
      fun beta n =>
        Gluing.CenterMap.seqCenterD inp.decay P Lphi n (beta.1 : Nat)
    dsimp only
    intro stage
    simpa only [Lphi, index, Xphi, dphi, c,
      CheegerGromov.Pointed.PointedRiemannianSeq.subseq, BoundedGeometryNormalChartData.subseq] using
      (hstage alpha stage).2
  have hqdata' : ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < deltaStage gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24 := by
    intro gamma
    rcases hqdata gamma with
      ⟨hq, hrho, hrhoq, hqWide, hqAcc, herr, hinvErr⟩
    exact ⟨hq, (hpair gamma).2.2.2.1, hrho, hrhoq,
      hqWide, hqAcc, herr, hinvErr⟩
  have hbranch : ∀ᶠ n in Filter.atTop,
      ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rho := aMin * inp.decay.mu Rgamma
        let x0 := Gluing.CenterMap.seqCenterD inp.decay P (L.subseq hphi) n
          (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).topology
        letI : ChartedSpace H (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).charted
        letI : IsManifold I ∞ (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).smooth
        letI : T2Space (TangentBundle I
            (X.obj ((L.subseq hphi).φ n)).M) :=
          (X.obj ((L.subseq hphi).φ n)).t2TangentBundle
        ∃ e0 : OpenPartialHomeomorph (E × E) (E × E),
          NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj ((L.subseq hphi).φ n))
              (hcomplete.complete ((L.subseq hphi).φ n))
              x0 (q gamma) (deltaStage gamma) e0
              (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj ((L.subseq hphi).φ n))
              x0 (q gamma) e0
              (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            ApproximatesLinearOn
              (e0.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e0.target
              (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                  (E × E) →L[Real] (E × E))‖₊ *
                (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))‖₊⁻¹ -
                  PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
            rho ≤ (d.chart ((L.subseq hphi).φ n) x0).radius / 4 := by
    apply Filter.Eventually.of_forall
    intro n gamma
    let Lphi := L.subseq hphi
    let Rgamma := L.rInf (gamma.1 : Nat) + 1
    let rho := aMin * inp.decay.mu Rgamma
    let x0 := Gluing.CenterMap.seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
    let : TopologicalSpace (X.obj (Lphi.φ n)).M :=
      (X.obj (Lphi.φ n)).topology
    let : ChartedSpace H (X.obj (Lphi.φ n)).M :=
      (X.obj (Lphi.φ n)).charted
    let : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
      (X.obj (Lphi.φ n)).smooth
    let : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
      (X.obj (Lphi.φ n)).t2TangentBundle
    have hfour : 4 * aMin < d.ratio := by nlinarith [hratio]
    have hmu : 0 < inp.decay.mu Rgamma := inp.decay.mu_pos Rgamma
    have hrhoPhase : rho < d.phaseRadius Rgamma := by
      have hmul := mul_lt_mul_of_pos_right hfour hmu
      dsimp only [rho, BoundedGeometryNormalChartData.phaseRadius]
      nlinarith
    have hphaseChart :
        d.phaseRadius Rgamma ≤
          (d.chart (Lphi.φ n) x0).radius / 4 := by
      rw [BoundedGeometryNormalChartData.phaseRadius, d.radius_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (inp.decay.mu_antitone (hcenter n gamma)) d.ratio_pos.le)
        (by norm_num)
    exact ⟨e gamma n, hdiag gamma n, hfence gamma n, hinv gamma n,
      hrhoPhase.le.trans hphaseChart⟩
  have hU8 : ∀ alpha : Gluing.CenterMap.LiveSlot L inp.pack r,
      U alpha ⊆ Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) := by
    have hcopy := hdata
    dsimp only [Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn] at hcopy
    exact hcopy.2.1
  have hC1q : ∀ alpha : Gluing.CenterMap.LiveSlot L inp.pack r,
      C1 alpha ⊆ Metric.ball 0 ((q alpha : Real) / 2) := by
    intro alpha
    have hC1U : C1 alpha ⊆ U alpha :=
      (hdata.core_on inp P L r hr d.chart U C0 C1
        aInf Jinf Jbarinf alpha).2.2.2.2
    have hlam := Gluing.Source.lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (alpha.1 : Nat)
    rcases hqdata alpha with
      ⟨_hq, _hrho, hrhoq, _hqWide, _hqAcc, _herr, _hinvErr⟩
    have hsmall :
        8 * L.lamInf (alpha.1 : Nat) < (q alpha : Real) / 2 := by
      nlinarith
    exact hC1U.trans <| (hU8 alpha).trans <|
      _root_.Metric.ball_subset_ball hsmall.le
  have hcube : ∀ alpha : Gluing.CenterMap.LiveSlot L inp.pack r,
      ∃ (W : Set E) (PhiInf : E → E) (rootRho : Real)
          (Phi3 : Nat → Nat → Nat → E → E),
        Gluing.CenterMap.Convergence.HasStageRootCube inp P L hr phi C1 alpha (e alpha)
          W PhiInf rootRho Phi3 (chart := d.chart) := by
    intro alpha
    exact hdata.exists_stage_cube inp P L hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf alpha (hpair alpha) (hC1q alpha)
  choose W PhiInf rootRho Phi3 hroot using hcube
  have hjets : ∀ R, R < r → ∀ p eps, 0 < eps →
      Gluing.StageComparison.HasStageJetTail inp P L hr phi hphi C0 R p eps
        (chart := d.chart) := by
    intro R hR p eps heps
    exact d.stage_jet_tail inp aMin haMin hphys P L hstable hr
      phi hphi U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn
      q deltaStage hqdata' hbranch e hdiag hfence
      W PhiInf rootRho Phi3 hroot R hR p eps heps
  exact ⟨hdata, hmetric, hjets, hbase⟩

noncomputable def baseScale
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) : Real :=
  Classical.choose (d.exists_center_of_mass_scale hre hcomplete hconn)

noncomputable def stageScale
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) : Real :=
  min (baseScale d hre hcomplete hconn) (d.ratio / 96)

omit [CompleteSpace E] in
theorem stageScale_pos
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    0 < d.stageScale hre hcomplete hconn := by
  apply lt_min
  · exact (Classical.choose_spec
      (d.exists_center_of_mass_scale hre hcomplete hconn)).1
  · exact div_pos d.ratio_pos (by norm_num)

omit [CompleteSpace E] in
theorem stageScale_ratio
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    48 * d.stageScale hre hcomplete hconn < d.ratio := by
  have hle :
      d.stageScale hre hcomplete hconn ≤ d.ratio / 96 := by
    exact min_le_right _ _
  calc
    48 * d.stageScale hre hcomplete hconn ≤ 48 * (d.ratio / 96) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = d.ratio / 2 := by ring
    _ < d.ratio := half_lt_self d.ratio_pos

theorem exists_stage_jet_convergence
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hphys : 8 * Real.exp inp.decay.C <
      d.stageScale inp.realizes hcomplete hconn * inp.D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    (r : Real) (hr : 0 ≤ r) :
    ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
        (V U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
          Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
        (gInf : Gluing.CenterMap.LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real)),
      Gluing.StageComparison.HasStageJetConvergenceOn (I := I) inp P L hr phi hphi d.chart
        V U C0 C1 aInf Jinf Jbarinf gInf := by
  classical
  let aBase := baseScale d inp.realizes hcomplete hconn
  have hscaleRaw := Classical.choose_spec
    (d.exists_center_of_mass_scale inp.realizes hcomplete hconn)
  have haBase : 0 < aBase := by
    simpa only [aBase, baseScale] using hscaleRaw.1
  let aMin := d.stageScale inp.realizes hcomplete hconn
  have haMin : 0 < aMin := d.stageScale_pos inp.realizes hcomplete hconn
  have haMinBase : aMin ≤ aBase := by
    dsimp only [aMin, stageScale]
    exact min_le_left _ _
  have hratio : 48 * aMin < d.ratio :=
    d.stageScale_ratio inp.realizes hcomplete hconn
  obtain ⟨q, _delta, hqraw, _hbranch⟩ :=
    hscaleRaw.2 P L inp.pack r
  have hqdata : ∀ gamma : Gluing.CenterMap.LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24 := by
    intro gamma
    have hraw := hqraw gamma
    dsimp only at hraw ⊢
    rcases hraw with
      ⟨hq, _hdelta, _hrho, hqMin, hqWide, hqAcc, herr, hinvErr⟩
    have hmu : 0 < inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) :=
      inp.decay.mu_pos _
    have hrho : 0 <
        aMin * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) :=
      mul_pos haMin hmu
    have hscaleLe :
        aMin * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) ≤
          aBase * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) :=
      mul_le_mul_of_nonneg_right haMinBase hmu.le
    refine ⟨hq, hrho, ?_, hqWide, hqAcc, herr, hinvErr⟩
    exact (mul_le_mul_of_nonneg_left hscaleLe (by norm_num)).trans_lt hqMin
  obtain ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf,
      hV, hcenter, hdata, hmetric, hbase⟩ :=
    d.exists_support_metric inp aMin hphys P L hstable hcomplete hconn
      r hr hratio
  refine ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf, ?_⟩
  exact d.stage_jet_convergence_of_supported_center_maps_and_metrics inp aMin haMin hphys hratio P L hstable hr
    phi hphi V U C0 C1 aInf Jinf Jbarinf gInf hV hdata hmetric
    hcomplete hconn hbase (fun n alpha => (hcenter n alpha).le) q hqdata

theorem exists_scale_with_stage_jet_convergence
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ aMin : Real, 0 < aMin ∧ 48 * aMin < d.ratio ∧
      ∀ (_hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
        (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
        (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
        (_hstable : ∀ a b : Nat,
          (∀ᶠ k in Filter.atTop,
            Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
          (∀ᶠ k in Filter.atTop,
            ¬ Covering.GoodCovering.Sequence.BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
        (r : Real) (hr : 0 ≤ r),
        ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
            (V U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
            (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
              Fin (inp.pack.A r) → E → Real)
            (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
              Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
            (gInf : Gluing.CenterMap.LiveSlot L inp.pack r →
              E → (E →L[Real] E →L[Real] Real)),
          Gluing.StageComparison.HasStageJetConvergenceOn (I := I) inp P L hr phi hphi d.chart
            V U C0 C1 aInf Jinf Jbarinf gInf := by
  refine ⟨d.stageScale inp.realizes hcomplete hconn,
    d.stageScale_pos inp.realizes hcomplete hconn,
    d.stageScale_ratio inp.realizes hcomplete hconn, ?_⟩
  intro hphys P L hstable r hr
  exact d.exists_stage_jet_convergence inp hcomplete hconn hphys P L hstable r hr

theorem stage_diag
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hphys : 8 * Real.exp inp.decay.C <
      d.stageScale inp.realizes hcomplete hconn * inp.D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hstable : Gluing.StageConstruction.IsStableNet inp P L0) :
    ∃ (hseed : Gluing.StageConstruction.HasStageSeedOn inp P L0 d.chart)
        (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat,
        Gluing.StageConstruction.HasRadiusTailOn inp P L0 d.chart hseed psi q := by
  have hseed : Gluing.StageConstruction.HasStageSeedOn inp P L0 d.chart := by
    refine ⟨hstable, ?_⟩
    intro L hstableL r hr
    exact d.exists_stage_jet_convergence inp hcomplete hconn hphys P L hstableL r hr
  obtain ⟨psi, hpsi, htail⟩ :=
    hseed.exists_radius_diag inp P L0 d.chart
  exact ⟨hseed, psi, hpsi, htail⟩

theorem exists_stage_diag
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ aMin : Real, 0 < aMin ∧ 48 * aMin < d.ratio ∧
      ∀ (_hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
        (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
        (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
        (_hstable : Gluing.StageConstruction.IsStableNet inp P L0),
        ∃ (hseed : Gluing.StageConstruction.HasStageSeedOn inp P L0 d.chart)
            (psi : Nat → Nat) (_hpsi : StrictMono psi),
          ∀ q : Nat,
            Gluing.StageConstruction.HasRadiusTailOn inp P L0 d.chart hseed psi q := by
  refine ⟨d.stageScale inp.realizes hcomplete hconn,
    d.stageScale_pos inp.realizes hcomplete hconn,
    d.stageScale_ratio inp.realizes hcomplete hconn, ?_⟩
  intro hphys P L0 hstable
  exact d.stage_diag inp hcomplete hconn hphys P L0 hstable

end BoundedGeometry.NormalChart.BoundedGeometryNormalChartData


end DifferentialGeometry.Geometry.Compactness.CheegerGromov

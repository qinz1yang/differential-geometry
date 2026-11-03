module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.FineCutNeckSupplyStrongLeaf
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFactory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Neck.Cutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformFineCutoffScaffoldPort
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFactory
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology (distanceScalar_toRetainedCoreEvent)

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (fineCutNecks_of_le hasCanonicalCutoffRecords_of_le exists_compact_volume_debit_of_incoming_eq)

local instance UniformScaffoldSurgeryStep.instSigmaCompactSpaceSubtypeCarrierMemOpensTerminalRegularOpen {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem exists_uniform_scaffold_surgery_step_with_radial_coordinates_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
  ∃ (fixed : StaticCapScaffold) (recenterConstant : ℝ),
  (4 ≤ recenterConstant ∧ ∃ (A : ℝ) (hA : 0 < A),
    fixed = StaticCapScaffold.ofCollarLength A hA ∧
    DifferentialGeometry.RicciFlow.StandardCap.StaticCollarAdmits.{0, 0, u} A hA) ∧
  ∀ (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric),
  ∀ (B εbar : ℝ), 0 < B → 0 < εbar →
  ∀ Ctime : ℝ≥0,
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ ε ≤ εbar ∧
  ∀ (C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (Cgrad : ℝ≥0) (κ a₀ : ℝ),
    1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < δmax → 0 < ρmax →
    0 < εcap → 0 < Dcap → 0 < κ → 0 < a₀ →
  ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
    p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
    p₀.modelAccuracy ≤ εcap ∧ Dcap ≤ p₀.modelRadius ∧ mcap ≤ p₀.modelOrder ∧
    0 < δbound ∧ δbound ≤ δmax ∧ 0 < ρbound ∧ ρbound ≤ ρmax ∧ p₀.recenterConstant ≤ recenterConstant ∧
    0 < v ∧
    ∀ (H : RetainedCoreHistory.{u}), InitialIdentification P₀ g₀ H.toHistory →
      ∀ hend : H.time (Fin.last H.eventCount) = H.horizon, H.horizon < B →
      H.hasCanonicalCutoffRecords p₀ δbound ρbound →
      (∀ (j : Fin H.eventCount) (y : (H.stage j.castSucc).Carrier) (t : ℝ),
        t ∈ Ioo (H.time j.castSucc) (H.time j.succ) →
        qcan < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (H.time j.succ)) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin (H.time j.succ)) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qcan
          (H.time j.succ)) →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B →
        ∀ hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount),
        G.SingularEndpoint →
        (∀ (y : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t y →
          |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤
            Ctime * G.flow.scalar t y ^ 2) →
        G.GradientBoundBefore Cgrad qcan s →
        (∀ (x : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t x →
          τmin ≤ G.flow.scalar t x * (t - H.time (Fin.last H.eventCount)) →
          ∃ W : CanonicalWitness G.flow ε C1 C2 x t, W.capTubeHasNeckChart ε) →
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀) →
        ∃ (Q : OrientedThreeStage.{u})
          (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
            (H.time (Fin.last H.eventCount)) s)
          (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric
            (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
          (q : CutoffParameters),
          E.incoming = G ∧
          (H.appendEvent E.incoming.lt E hinit).hasCanonicalCutoffRecords p₀ δbound ρbound ∧
          q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
          q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
          q.recenterConstant = p₀.recenterConstant ∧
          (∃ Record : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q,
            (∀ b, (Record.static b).hasLinkedCanonicalWindow) ∧
            (∀ b, (Record.static b).witness.HasRadialCoordinates) ∧
            Record.DeepNecks (5 / 4) ∧
            q.delta s ≤ δbound ∧ q.neckRadius s ≤ ρbound) ∧
          (q.modelAccuracy ≤ 1 / 2 → standardCapL + 1 ≤ q.modelRadius →
            E.toMetricCutCapEvent.HasUniformDistanceScalar Cdist) ∧
          E.transition.boundaryFrameReversing ∧
          E.toMetricCutCapEvent.poincareStandardDiscarded ∧
          ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F := by
  obtain ⟨Cdist, hCdistData⟩ :=
    exists_uniform_horn_cutoff_record_of_fineCutNecks_of_le_with_radial_coordinates_with_distance_scalars.{u}
  have hCdist := hCdistData.1
  obtain ⟨fixed, c, hcData⟩ := hCdistData.2
  have hc := hcData.1
  have hF := hcData.2
  clear hCdistData hcData
  refine ⟨Cdist, hCdist, fixed, c, hc, ?_⟩
  intro P₀ g₀
  have hpinch := pinchingThroughSurgery P₀ g₀
  have hstrong := strong_necks_of_cutoff_class P₀ g₀
  have hfine := fineCutNeckSupplyStrong_holds P₀ g₀
  refine Exists.elim hfine (fun ε₁ hfine1 => ?_)
  have hε₁ := hfine1.1
  have hfine2 := hfine1.2
  have hε₁' := hfine2.1
  have hfine3 := hfine2.2
  refine Exists.elim hfine3 (fun eta hfine4 => ?_)
  refine Exists.elim hfine4 (fun εcone hfine5 => ?_)
  have heta := hfine5.1
  have hfine6 := hfine5.2
  have hεcone := hfine6.1
  have hsupply := hfine6.2
  clear hfine hfine1 hfine2 hfine3 hfine4 hfine5 hfine6
  specialize hstrong ε₁ hε₁ hε₁'
  obtain ⟨εs, hεs, -, hstrong⟩ := hstrong
  specialize hF P₀ g₀ eta heta
  obtain ⟨εP, εF, hEpsilonData⟩ := hF
  have hεP := hEpsilonData.1
  have hεPη := hEpsilonData.2.1
  have hεF := hEpsilonData.2.2.1
  have hεF11 := hEpsilonData.2.2.2.1
  have hF := hEpsilonData.2.2.2.2
  clear hEpsilonData
  intro B εbar hB hεbar
  specialize hpinch B hB
  refine Exists.elim hpinch (fun phi hpin1 => ?_)
  refine Exists.elim hpin1 (fun δA hpin2 => ?_)
  refine Exists.elim hpin2 (fun ρA hpin3 => ?_)
  refine Exists.elim hpin3 (fun εA hpin4 => ?_)
  clear hpinch hpin1 hpin2 hpin3
  obtain ⟨hphi, hδA, hpin5⟩ := hpin4
  obtain ⟨hρA, hεA, hpinch⟩ := hpin5
  intro Ctime
  obtain ⟨ε, hε, hεbarε, hεεF, hεcone', hεs'⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ εbar ∧ ε ≤ εF ∧ ε ≤ εcone ∧ ε ≤ εs :=
    ⟨min εbar (min εF (min εcone εs)), lt_min hεbar (lt_min hεF (lt_min hεcone hεs)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ε, hε, hεεF.trans_lt hεF11, hεbarε, ?_⟩
  intro C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap Cgrad κ a₀ hC1 hC2 hC1s hC2s hqcan hτ
    hδmax hρmax hεcap hDcap hκ ha₀
  specialize hstrong B ε hB hε hεs' C1 C2 C1s C2s qcan τmin Ctime Cgrad κ phi hC1 hC2
    hC1s hC2s hqcan hτ hκ hphi
  refine Exists.elim hstrong (fun C1h hstr1 => ?_)
  refine Exists.elim hstr1 (fun C2h hstr2 => ?_)
  refine Exists.elim hstr2 (fun qh hstr3 => ?_)
  refine Exists.elim hstr3 (fun δh hstr4 => ?_)
  refine Exists.elim hstr4 (fun ρh hstr5 => ?_)
  refine Exists.elim hstr5 (fun εh hstr6 => ?_)
  refine Exists.elim hstr6 (fun Dh hstr7 => ?_)
  refine Exists.elim hstr7 (fun mh hstr8 => ?_)
  clear hstrong hstr1 hstr2 hstr3 hstr4 hstr5 hstr6 hstr7
  obtain ⟨hC1h, hC2h, hqh, hstr9⟩ := hstr8
  obtain ⟨hδh, hρh, hεh, hstr10⟩ := hstr9
  obtain ⟨_, hstrong⟩ := hstr10
  have hqh0 : 0 < qh := hqcan.trans_le hqh
  specialize hsupply κ C1h C2h qh a₀ Ctime Cgrad ε hκ hC1h hC2h hqh0 ha₀ hε hεcone'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, StandardCap.transitionEnd + (1 / 1000 : ℝ)⁻¹ + 1 < r :=
    ⟨_, lt_add_one _⟩
  obtain ⟨Dtrace, hDtrace⟩ : ∃ Dtrace : ℝ, 64 * (r + (1 / 1000 : ℝ)⁻¹) < Dtrace :=
    ⟨_, lt_add_one _⟩
  obtain ⟨Dbig, hDbigT, hDbigcap, hDbigh⟩ :
      ∃ Dbig : ℝ, Dtrace + 1 ≤ Dbig ∧ Dcap ≤ Dbig ∧ Dh ≤ Dbig :=
    ⟨max (max Dcap (Dtrace + 1)) Dh, (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_left _ _), le_max_right _ _⟩
  specialize hF Dtrace Dbig r (1 / 1000) Ctime hDbigT (by norm_num) le_rfl hr hDtrace
  obtain ⟨εold, δold, hOldData⟩ := hF
  have hεold := hOldData.1
  have hδold := hOldData.2.1
  have hF := hOldData.2.2
  clear hOldData
  obtain ⟨acc, hacc, haccold, hacccap, hacch, haccA⟩ :
      ∃ acc : ℝ, 0 < acc ∧ acc ≤ εold ∧ acc ≤ εcap ∧ acc ≤ εh ∧ acc ≤ εA :=
    ⟨min (min εold εcap) (min εh εA), lt_min (lt_min hεold hεcap) (lt_min hεh hεA),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hc0 : 0 < c := (by norm_num : (0 : ℝ) < 4).trans_le hc.1
  obtain ⟨δb, hδb, hδbold, hδbmax, hδbh, hδbA, hδbc⟩ :
      ∃ δb : ℝ, 0 < δb ∧ δb ≤ δold ∧ δb ≤ δmax ∧ δb ≤ δh ∧ δb ≤ δA ∧ δb ≤ (2 * c)⁻¹ :=
    ⟨min (min δold δmax) (min δh (min δA (2 * c)⁻¹)),
      lt_min (lt_min hδold hδmax)
        (lt_min hδh (lt_min hδA (inv_pos.mpr (mul_pos (by norm_num) hc0)))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨mord, hmcap, hmtol, hmh⟩ :
      ∃ m : ℕ, mcap ≤ m ∧ ⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2 ≤ m ∧ mh ≤ m :=
    ⟨max (max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)) mh, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  specialize hF mord acc hacc δb hδb
  obtain ⟨δ, εcut, hCutData⟩ := hF
  have hδη := hCutData.2.2.1
  have hεcut := hCutData.2.2.2.1
  have hF := hCutData.2.2.2.2.2
  clear hCutData
  have hεc : 0 < min εcut (1 / 4) := lt_min hεcut (by norm_num)
  specialize hsupply (min εcut (1 / 4)) hεc ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨Kfine, hK, hsupply⟩ := hsupply
  specialize hF C1s C2s hC2s
  obtain ⟨C, Λ, hScaleData⟩ := hF
  have hF := hScaleData.2.2
  clear hScaleData
  obtain ⟨ρb, hρb, hρbmax, hρbh, hρbA⟩ :
      ∃ ρb : ℝ, 0 < ρb ∧ ρb ≤ ρmax ∧ ρb ≤ ρh ∧ ρb ≤ ρA :=
    ⟨min ρmax (min ρh ρA), lt_min hρmax (lt_min hρh hρA), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  specialize hF qh (1 / 2 * ρb) 1 Kfine hqh0 (mul_pos (by norm_num) hρb) one_pos
    (zero_le_one.trans hK)
  obtain ⟨Q, v, hDebitData⟩ := hF
  have hv := hDebitData.2.1
  have hF := hDebitData.2.2.2
  clear hDebitData
  obtain ⟨p₀, hpf, hpD, hpm, hpa, hpc, hpδ, hpρ, hpp⟩ : ∃ p₀ : CutoffParameters,
      p₀.fixed = fixed ∧ p₀.modelRadius = Dbig ∧ p₀.modelOrder = mord ∧
      p₀.modelAccuracy = acc ∧ p₀.recenterConstant = c ∧
      p₀.delta = (fun _ => 1 / 2) ∧ p₀.neckRadius = (fun _ => ρb) ∧
      p₀.protectedRadius = (fun _ => 1) :=
    ⟨{ delta := fun _ => 1 / 2
       neckRadius := fun _ => ρb
       protectedRadius := fun _ => 1
       delta_pos := fun _ _ => by norm_num
       delta_lt_one := fun _ _ => by norm_num
       neckRadius_pos := fun _ _ => hρb
       protectedRadius_pos := fun _ _ => one_pos
       fixed := fixed
       modelRadius := Dbig
       modelRadius_pos := hDcap.trans_le hDbigcap
       modelOrder := mord
       modelAccuracy := acc
       modelAccuracy_pos := hacc
       recenterConstant := c
       recenterConstant_ge_four := hc.1 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨p₀, δb, ρb, v, hpf, hpc, hpa ▸ hacccap, hpD ▸ hDbigcap, hpm ▸ hmcap, hδb, hδbmax, hρb, hρbmax,
    hpc.le, hv, ?_⟩
  intro H initial hend hhor hclass hderH hgradH hcanH hspatH hHI hncH s G hs hG hsing hderG
    hgradG hcanG hspatG hncG
  obtain ⟨L⟩ := G.nonempty_terminalLimitMetric
  have hH : H.InCutoffClass g₀ B p₀ δb ρb := ⟨⟨initial⟩, hend, hhor, hclass,
    CutoffParameters.recenterConstant_mul_le_half hc0 hpc.le hδbc⟩
  have hpinchH := hpinch p₀ δb ρb (hpa ▸ haccA) hδbA hρbA H hH
  obtain ⟨hstrongEv, hstrongT⟩ :=
    hstrong p₀ δb ρb (hpa ▸ hacch) (hpD ▸ hDbigh) (hpm ▸ hmh) hδbh hρbh H hH
      (fun j => hpinchH j.castSucc (H.time j.succ) (H.toHistory.event j).incoming
        (H.isContinuationSlab_event hhor j))
      (fun j _ => hcanH j) (fun j _ => hderH j) (fun j _ => hgradH j) (fun j _ => hspatH j) hncH
  have hstrongG := hstrongT s G ⟨hs, hG⟩ (hpinchH (Fin.last H.eventCount) s G ⟨hs, hG⟩) hcanG
    hderG hgradG hspatG hncG
  have hclassF : H.hasCanonicalCutoffRecords p₀ δold ρb :=
    hasCanonicalCutoffRecords_of_le hδbold le_rfl hclass
  have hspatF : G.SpatiallyCanonicalBefore εF C1s C2s qh s := fun y t ht hR =>
    G.spatiallyCanonicalBefore_mono_eps hεεF hεF11 hspatG y t ht (hqh.trans_lt hR)
  have hs0 : 0 ≤ s := (H.toHistory.time_nonneg _).trans G.lt.le
  specialize hF p₀ hpD (hpm ▸ hmtol) (hpa ▸ haccold) H initial hend ρb hclassF s G L hsing p₀ hG
      (fun j y t ht hy => hderH j y t ht (hqh.trans_lt hy))
      (fun y t ht hy => hderG y t ht (hqh.trans_lt hy))
      (by change _ ≤ p₀.delta s * p₀.neckRadius s; rw [hpδ, hpρ])
      (by change _ ≤ p₀.protectedRadius s; rw [hpp]) hspatF
      (fun ρ' hρ' P' hKQ => fineCutNecks_of_le hεc (min_le_left _ _)
        (hsupply p₀ δb ρb H initial hend hclass hHI
          (fun j _ y t ht hy => hderH j y t ht (hqh.trans_lt hy))
          (fun j y t ht hy => hgradH j y t ht (hqh.trans_lt hy)) hstrongEv hncH G L hsing
          (p₀.withNeckRadius ρ' hρ') hG (fun y t ht hy => hderG y t ht (hqh.trans_lt hy))
          (fun y t ht hy => hgradG y t ht (hqh.trans_lt hy)) hstrongG hncG P' hεPη Q hKQ))
  clear * - hF hpf hpD hpm hpa hpc hclass hδη hpρ hs0
  obtain ⟨ρ, hρ, hρdata⟩ := hF
  have hρle := hρdata.1
  obtain ⟨P, hPdata⟩ := hρdata.2.2.2.2.2
  refine Exists.elim hPdata.2.2.2.2.2 (fun Qout hfac1 => ?_)
  refine Exists.elim hfac1 (fun E hfac2 => ?_)
  refine Exists.elim hfac2 (fun hOld hfac3 => ?_)
  refine Exists.elim hfac3 (fun K' hfac4 => ?_)
  refine Exists.elim hfac4 (fun initialK hfac5 => ?_)
  refine Exists.elim hfac5 (fun i hfac6 => ?_)
  refine Exists.elim hfac6 (fun parameters hfac7 => ?_)
  refine Exists.elim hfac7 (fun n hfac8 => ?_)
  refine Exists.elim hfac8 (fun δO hfac9 => ?_)
  refine Exists.elim hfac9 (fun kO hfac10 => ?_)
  refine Exists.elim hfac10 (fun NO hfac11 => ?_)
  refine Exists.elim hfac11 (fun hδO hfac12 => ?_)
  refine Exists.elim hfac12 (fun rot hfac13 => ?_)
  refine Exists.elim hfac13 (fun hmark hfac14 => ?_)
  refine Exists.elim hfac14 (fun side hfac15 => ?_)
  refine Exists.elim hfac15 (fun hord hfac16 => ?_)
  refine Exists.elim hfac16 (fun hδ1 hfac17 => ?_)
  refine Exists.elim hfac17 (fun Nrec hfac18 => ?_)
  refine Exists.elim hfac18 (fun eO hEventData => ?_)
  clear hfac1 hfac2 hfac3 hfac4 hfac5 hfac6 hfac7 hfac8 hfac9 hfac10 hfac11 hfac12
    hfac13 hfac14 hfac15 hfac16 hfac17 hfac18
  have hEG := hEventData.2.1
  have hEL := hEventData.2.2.1
  have hbfr := hEventData.2.2.2.1
  have hIndexData := hEventData.2.2.2.2.2.2.2.2.2.2
  have hi := hIndexData.1
  have hParameterData := hIndexData.2.2.2.2.2.2
  have happend := hParameterData.1
  have hpδ' := hParameterData.2.1
  have hpρ' := hParameterData.2.2.2.1
  have hpf' := hParameterData.2.2.2.2.1
  have hpc' := hParameterData.2.2.2.2.2.1
  have hpm' := hParameterData.2.2.2.2.2.2.1
  have hpD' := hParameterData.2.2.2.2.2.2.2.1
  have hpa' := hParameterData.2.2.2.2.2.2.2.2.1
  have hRecordData := hParameterData.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Record, hRecordProperties⟩ := hRecordData.1
  have hwin := hRecordProperties.2.2.2.2.1
  have hcoordinates := hRecordProperties.2.2.2.2.2.1
  have hdeep := hRecordProperties.2.2.2.2.2.2.1
  have hstdE := hRecordProperties.2.2.2.2.2.2.2.1
  have hvol := hRecordData.2.1
  have hDistance := hRecordData.2.2.2
  obtain ⟨Eappend, hOldAppend, hInitial, hHEq, hK⟩ := happend
  have hDistanceE : parameters.modelAccuracy ≤ 1 / 2 →
      standardCapL + 1 ≤ parameters.modelRadius → E.HasUniformDistanceScalar Cdist :=
    fun hacc hD => (hDistance hacc hD).1
  clear * - hpf hpD hpm hpa hpc hclass hδη hpρ hs0 hρle hpδ' hpρ' hpf' hpc' hpm'
    hpD' hpa' hvol hDistanceE hEG hEL hbfr hi hwin hcoordinates hdeep hstdE hHEq hK
    hInitial hOldAppend
  have hEE := eq_of_heq hHEq
  subst hEE
  subst hK
  have hi' : i = Fin.last H.eventCount := Fin.ext hi
  subst hi'
  refine ⟨Qout, Eappend.toRetainedCoreEvent hOldAppend, hInitial, parameters, hEG, ?_,
    hpf'.trans hpf.symm, hpD'.trans hpD.symm, hpm'.trans hpm.symm, hpa'.trans hpa.symm,
    hpc'.trans hpc.symm,
    ⟨Record, hwin, hcoordinates, hdeep, (congrFun hpδ' s).le.trans hδη,
      (congrFun hpρ' s).le.trans ((hρle s hs0).trans (congrFun hpρ s).le)⟩,
    ?_, hbfr, hstdE, ?_⟩
  · exact H.hasCanonicalCutoffRecords_appendEvent _ (Eappend.toRetainedCoreEvent hOldAppend)
      hInitial hclass Record (hpf'.trans hpf.symm) (hpD'.trans hpD.symm) (hpm'.trans hpm.symm)
      (hpa'.trans hpa.symm) (hpc'.trans hpc.symm) (fun b => (hwin b).hasCanonicalWindow)
      ((congrFun hpδ' s).le.trans hδη)
      ((congrFun hpρ' s).le.trans ((hρle s hs0).trans (congrFun hpρ s).le))
  · intro hacc hD
    exact distanceScalar_toRetainedCoreEvent Eappend hOldAppend (hDistanceE hacc hD)
  · exact exists_compact_volume_debit_of_incoming_eq Eappend G L hEG hEL _ hvol

theorem exists_uniform_scaffold_surgery_step_with_radial_coordinates :
  ∃ (fixed : StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
  ∀ (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric),
  ∀ (B εbar : ℝ), 0 < B → 0 < εbar →
  ∀ Ctime : ℝ≥0,
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ ε ≤ εbar ∧
  ∀ (C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (Cgrad : ℝ≥0) (κ a₀ : ℝ),
    1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < δmax → 0 < ρmax →
    0 < εcap → 0 < Dcap → 0 < κ → 0 < a₀ →
  ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
    p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
    p₀.modelAccuracy ≤ εcap ∧ Dcap ≤ p₀.modelRadius ∧ mcap ≤ p₀.modelOrder ∧
    0 < δbound ∧ δbound ≤ δmax ∧ 0 < ρbound ∧ ρbound ≤ ρmax ∧ p₀.recenterConstant ≤ recenterConstant ∧
    0 < v ∧
    ∀ (H : RetainedCoreHistory.{u}), InitialIdentification P₀ g₀ H.toHistory →
      ∀ hend : H.time (Fin.last H.eventCount) = H.horizon, H.horizon < B →
      H.hasCanonicalCutoffRecords p₀ δbound ρbound →
      (∀ (j : Fin H.eventCount) (y : (H.stage j.castSucc).Carrier) (t : ℝ),
        t ∈ Ioo (H.time j.castSucc) (H.time j.succ) →
        qcan < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (H.time j.succ)) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin (H.time j.succ)) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qcan
          (H.time j.succ)) →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B →
        ∀ hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount),
        G.SingularEndpoint →
        (∀ (y : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t y →
          |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤
            Ctime * G.flow.scalar t y ^ 2) →
        G.GradientBoundBefore Cgrad qcan s →
        (∀ (x : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t x →
          τmin ≤ G.flow.scalar t x * (t - H.time (Fin.last H.eventCount)) →
          ∃ W : CanonicalWitness G.flow ε C1 C2 x t, W.capTubeHasNeckChart ε) →
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀) →
        ∃ (Q : OrientedThreeStage.{u})
          (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
            (H.time (Fin.last H.eventCount)) s)
          (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric
            (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
          (q : CutoffParameters),
          E.incoming = G ∧
          (H.appendEvent E.incoming.lt E hinit).hasCanonicalCutoffRecords p₀ δbound ρbound ∧
          q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
          q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
          q.recenterConstant = p₀.recenterConstant ∧
          (∃ Record : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q,
            (∀ b, (Record.static b).hasLinkedCanonicalWindow) ∧
            (∀ b, (Record.static b).witness.HasRadialCoordinates) ∧
            Record.DeepNecks (5 / 4) ∧
            q.delta s ≤ δbound ∧ q.neckRadius s ≤ ρbound) ∧
          E.transition.boundaryFrameReversing ∧
          E.toMetricCutCapEvent.poincareStandardDiscarded ∧
          ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F := by
  obtain ⟨_, _, fixed, hsplit21⟩ :=
    exists_uniform_scaffold_surgery_step_with_radial_coordinates_with_distance_scalars.{u}
  obtain ⟨recenterConstant, distanceProjectionfield2, distanceProjectionh3⟩ := hsplit21
  refine ⟨fixed, recenterConstant, distanceProjectionfield2.1, ?_⟩
  intro P₀ g₀ B εbar distanceProjectionx4 distanceProjectionx5 Ctime
  obtain ⟨ε, distanceProjectionfield8, distanceProjectionfield9, hsplit22⟩ :=
    @distanceProjectionh3 P₀ g₀ B εbar distanceProjectionx4 distanceProjectionx5 Ctime
  obtain ⟨distanceProjectionfield10, distanceProjectionh11⟩ := hsplit22
  refine ⟨ε, distanceProjectionfield8, distanceProjectionfield9, distanceProjectionfield10, ?_⟩
  intro C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap Cgrad κ a₀ distanceProjectionx12
    distanceProjectionx13 distanceProjectionx14 distanceProjectionx15 distanceProjectionx16
    distanceProjectionx17 distanceProjectionx18 distanceProjectionx19 distanceProjectionx20
    distanceProjectionx21 distanceProjectionx22 distanceProjectionx23
  refine Exists.elim
    (@distanceProjectionh11 C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap
      mcap Cgrad κ a₀ distanceProjectionx12 distanceProjectionx13 distanceProjectionx14
      distanceProjectionx15 distanceProjectionx16 distanceProjectionx17 distanceProjectionx18
      distanceProjectionx19 distanceProjectionx20 distanceProjectionx21 distanceProjectionx22
      distanceProjectionx23) (fun p₀ hpar1 => ?_)
  refine Exists.elim hpar1 (fun δbound hpar2 => ?_)
  refine Exists.elim hpar2 (fun ρbound hpar3 => ?_)
  refine Exists.elim hpar3 (fun v hpar4 => ?_)
  clear hpar1 hpar2 hpar3
  obtain ⟨distanceProjectionfield26, distanceProjectionfield27, distanceProjectionfield28, hpar5⟩ := hpar4
  obtain ⟨distanceProjectionfield29, distanceProjectionfield30, distanceProjectionfield31, hpar6⟩ := hpar5
  obtain ⟨distanceProjectionfield32, distanceProjectionfield33, distanceProjectionfield34, hpar7⟩ := hpar6
  obtain ⟨distanceProjectionfield35, distanceProjectionfield36, distanceProjectionh37⟩ := hpar7
  refine ⟨p₀, δbound, ρbound, v, distanceProjectionfield26, distanceProjectionfield27, distanceProjectionfield28,
    distanceProjectionfield29, distanceProjectionfield30, distanceProjectionfield31,
    distanceProjectionfield32, distanceProjectionfield33, distanceProjectionfield34,
    distanceProjectionfield35, distanceProjectionfield36, ?_⟩
  intro H distanceProjectionx38 hend distanceProjectionx39 distanceProjectionx40
    distanceProjectionx41 distanceProjectionx42 distanceProjectionx43 distanceProjectionx44
    distanceProjectionx45 distanceProjectionx46 s G distanceProjectionx47 hG distanceProjectionx48
    distanceProjectionx49 distanceProjectionx50 distanceProjectionx51 distanceProjectionx52
    distanceProjectionx53
  refine Exists.elim
    (@distanceProjectionh37 H distanceProjectionx38 hend
      distanceProjectionx39 distanceProjectionx40 distanceProjectionx41 distanceProjectionx42
      distanceProjectionx43 distanceProjectionx44 distanceProjectionx45 distanceProjectionx46 s G
      distanceProjectionx47 hG distanceProjectionx48 distanceProjectionx49 distanceProjectionx50
      distanceProjectionx51 distanceProjectionx52 distanceProjectionx53) (fun Q hev1 => ?_)
  refine Exists.elim hev1 (fun E hev2 => ?_)
  refine Exists.elim hev2 (fun hinit hev3 => ?_)
  refine Exists.elim hev3 (fun q hev4 => ?_)
  clear hev1 hev2 hev3
  obtain ⟨distanceProjectionfield56, distanceProjectionfield57, distanceProjectionfield58, hev5⟩ := hev4
  obtain ⟨distanceProjectionfield59, distanceProjectionfield60, distanceProjectionfield61, hev6⟩ := hev5
  obtain ⟨distanceProjectionfield62, distanceProjectionfield63, distanceProjectionh64⟩ := hev6
  refine ⟨Q, E, hinit, q, distanceProjectionfield56, distanceProjectionfield57, distanceProjectionfield58,
    distanceProjectionfield59, distanceProjectionfield60, distanceProjectionfield61,
    distanceProjectionfield62, distanceProjectionfield63, ?_⟩
  exact distanceProjectionh64.2

theorem exists_uniform_scaffold_surgery_step :
  ∃ (fixed : StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
  ∀ (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric),
  ∀ (B εbar : ℝ), 0 < B → 0 < εbar →
  ∀ Ctime : ℝ≥0,
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ ε ≤ εbar ∧
  ∀ (C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (Cgrad : ℝ≥0) (κ a₀ : ℝ),
    1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < δmax → 0 < ρmax →
    0 < εcap → 0 < Dcap → 0 < κ → 0 < a₀ →
  ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
    p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
    p₀.modelAccuracy ≤ εcap ∧ Dcap ≤ p₀.modelRadius ∧ mcap ≤ p₀.modelOrder ∧
    0 < δbound ∧ δbound ≤ δmax ∧ 0 < ρbound ∧ ρbound ≤ ρmax ∧ p₀.recenterConstant ≤ recenterConstant ∧
    0 < v ∧
    ∀ (H : RetainedCoreHistory.{u}), InitialIdentification P₀ g₀ H.toHistory →
      ∀ hend : H.time (Fin.last H.eventCount) = H.horizon, H.horizon < B →
      H.hasCanonicalCutoffRecords p₀ δbound ρbound →
      (∀ (j : Fin H.eventCount) (y : (H.stage j.castSucc).Carrier) (t : ℝ),
        t ∈ Ioo (H.time j.castSucc) (H.time j.succ) →
        qcan < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (H.time j.succ)) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin (H.time j.succ)) →
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qcan
          (H.time j.succ)) →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B →
        ∀ hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount),
        G.SingularEndpoint →
        (∀ (y : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t y →
          |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤
            Ctime * G.flow.scalar t y ^ 2) →
        G.GradientBoundBefore Cgrad qcan s →
        (∀ (x : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t x →
          τmin ≤ G.flow.scalar t x * (t - H.time (Fin.last H.eventCount)) →
          ∃ W : CanonicalWitness G.flow ε C1 C2 x t, W.capTubeHasNeckChart ε) →
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀) →
        ∃ (Q : OrientedThreeStage.{u})
          (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
            (H.time (Fin.last H.eventCount)) s)
          (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric
            (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
          (q : CutoffParameters),
          E.incoming = G ∧
          (H.appendEvent E.incoming.lt E hinit).hasCanonicalCutoffRecords p₀ δbound ρbound ∧
          q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
          q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
          q.recenterConstant = p₀.recenterConstant ∧
          Nonempty (GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
            (Fin.last H.eventCount) q) ∧
          E.transition.boundaryFrameReversing ∧
          E.toMetricCutCapEvent.poincareStandardDiscarded ∧
          ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F := by
  obtain ⟨fixed, recenterConstant, radialProjectionfield2, radialProjectionh3⟩ :=
    exists_uniform_scaffold_surgery_step_with_radial_coordinates.{u}
  refine ⟨fixed, recenterConstant, radialProjectionfield2, ?_⟩
  intro P₀ g₀ B εbar radialProjectionx4 radialProjectionx5 Ctime
  obtain ⟨ε, radialProjectionfield8, radialProjectionfield9, hsplit35⟩ :=
    @radialProjectionh3 P₀ g₀ B εbar radialProjectionx4 radialProjectionx5 Ctime
  obtain ⟨radialProjectionfield10, radialProjectionh11⟩ := hsplit35
  refine ⟨ε, radialProjectionfield8, radialProjectionfield9, radialProjectionfield10, ?_⟩
  intro C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap Cgrad κ a₀ radialProjectionx12
    radialProjectionx13 radialProjectionx14 radialProjectionx15 radialProjectionx16
    radialProjectionx17 radialProjectionx18 radialProjectionx19 radialProjectionx20
    radialProjectionx21 radialProjectionx22 radialProjectionx23
  refine Exists.elim
    (@radialProjectionh11 C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap
      Cgrad κ a₀ radialProjectionx12 radialProjectionx13 radialProjectionx14 radialProjectionx15
      radialProjectionx16 radialProjectionx17 radialProjectionx18 radialProjectionx19
      radialProjectionx20 radialProjectionx21 radialProjectionx22 radialProjectionx23) (fun p₀ hrp1 => ?_)
  refine Exists.elim hrp1 (fun δbound hrp2 => ?_)
  refine Exists.elim hrp2 (fun ρbound hrp3 => ?_)
  refine Exists.elim hrp3 (fun v hrp4 => ?_)
  clear hrp1 hrp2 hrp3
  obtain ⟨radialProjectionfield26, radialProjectionfield27, radialProjectionfield28, hrp5⟩ := hrp4
  obtain ⟨radialProjectionfield29, radialProjectionfield30, radialProjectionfield31, hrp6⟩ := hrp5
  obtain ⟨radialProjectionfield32, radialProjectionfield33, radialProjectionfield34, hrp7⟩ := hrp6
  obtain ⟨radialProjectionfield35, radialProjectionfield36, radialProjectionh37⟩ := hrp7
  refine ⟨p₀, δbound, ρbound, v, radialProjectionfield26, radialProjectionfield27, radialProjectionfield28,
    radialProjectionfield29, radialProjectionfield30, radialProjectionfield31,
    radialProjectionfield32, radialProjectionfield33, radialProjectionfield34,
    radialProjectionfield35, radialProjectionfield36, ?_⟩
  intro H radialProjectionx38 hend radialProjectionx39 radialProjectionx40 radialProjectionx41
    radialProjectionx42 radialProjectionx43 radialProjectionx44 radialProjectionx45
    radialProjectionx46 s G radialProjectionx47 hG radialProjectionx48 radialProjectionx49
    radialProjectionx50 radialProjectionx51 radialProjectionx52 radialProjectionx53
  refine Exists.elim
    (@radialProjectionh37 H radialProjectionx38 hend radialProjectionx39
      radialProjectionx40 radialProjectionx41 radialProjectionx42 radialProjectionx43
      radialProjectionx44 radialProjectionx45 radialProjectionx46 s G radialProjectionx47 hG
      radialProjectionx48 radialProjectionx49 radialProjectionx50 radialProjectionx51
      radialProjectionx52 radialProjectionx53) (fun Q hrv1 => ?_)
  refine Exists.elim hrv1 (fun E hrv2 => ?_)
  refine Exists.elim hrv2 (fun hinit hrv3 => ?_)
  refine Exists.elim hrv3 (fun q hrv4 => ?_)
  clear hrv1 hrv2 hrv3
  obtain ⟨radialProjectionfield56, radialProjectionfield57, radialProjectionfield58, hrv5⟩ := hrv4
  obtain ⟨radialProjectionfield59, radialProjectionfield60, radialProjectionfield61, hrv6⟩ := hrv5
  obtain ⟨radialProjectionfield62, radialProjectionh63⟩ := hrv6
  refine ⟨Q, E, hinit, q, radialProjectionfield56, radialProjectionfield57, radialProjectionfield58,
    radialProjectionfield59, radialProjectionfield60, radialProjectionfield61,
    radialProjectionfield62, ?_⟩
  refine ⟨?_, radialProjectionh63.2⟩
  obtain ⟨radialProjectionx65, _⟩ := radialProjectionh63.1
  exact ⟨radialProjectionx65⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

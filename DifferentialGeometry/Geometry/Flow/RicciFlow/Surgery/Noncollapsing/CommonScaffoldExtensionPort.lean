module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.AffineJoinNoncollapsePort
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.FineCutNeckSupplyStrongLeaf
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFineCutNeckSupplyStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformFineCutoffScaffoldPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.RegularObservationNoncollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Topology.MetricSpace.TruncatedDistanceLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRadialCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.FiniteObservationContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordSplicingPort
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFineCutNeckSupplyStrong
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar

public section

section

open DifferentialGeometry.RicciFlow.Surgery.Topology (distanceScalar_toRetainedCoreEvent)

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Noncollapsing
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Contract (fineCutNecks_of_le hasCanonicalCutoffRecords_of_le exists_compact_volume_debit_of_incoming_eq)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_uniform_scaffold_surgery_step_with_radial_coordinates_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
  ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenterConstant : ℝ),
  (4 ≤ recenterConstant ∧ ∃ (A : ℝ) (hA : 0 < A),
    fixed = DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength A hA ∧
    DifferentialGeometry.RicciFlow.Surgery.StandardCap.StaticCollarAdmits.{0, 0, u} A hA) ∧
  ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric),
  ∀ (B εbar : ℝ), 0 < B → 0 < εbar →
  ∀ Ctime : ℝ≥0,
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ ε ≤ εbar ∧
  ∀ (C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (Cgrad : ℝ≥0) (κ a₀ : ℝ),
    1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < δmax → 0 < ρmax →
    0 < εcap → 0 < Dcap → 0 < κ → 0 < a₀ →
  ∃ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound v : ℝ),
    p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
    p₀.modelAccuracy ≤ εcap ∧ Dcap ≤ p₀.modelRadius ∧ mcap ≤ p₀.modelOrder ∧
    0 < δbound ∧ δbound ≤ δmax ∧ 0 < ρbound ∧ ρbound ≤ ρmax ∧ p₀.recenterConstant ≤ recenterConstant ∧
    0 < v ∧
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}), Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory →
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
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B →
        ∀ hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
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
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε) →
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀) →
        ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
          (E : Surgery.Topology.RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
            (H.time (Fin.last H.eventCount)) s)
          (hinit : E.toMetricCutCapEvent.incoming.flow.metric
            (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
          (q : Surgery.Topology.CutoffParameters),
          E.incoming = G ∧
          (H.appendEvent E.incoming.lt E hinit).hasCanonicalCutoffRecords p₀ δbound ρbound ∧
          q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
          q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
          q.recenterConstant = p₀.recenterConstant ∧
          (∃ Record : Surgery.Topology.GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q,
            (∀ b, (Record.static b).hasLinkedCanonicalWindow) ∧
            (∀ b, (Record.static b).witness.HasRadialCoordinates) ∧
            Record.DeepNecks (5 / 4) ∧
            q.delta s ≤ δbound ∧ q.neckRadius s ≤ ρbound) ∧
          (q.modelAccuracy ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ q.modelRadius →
            E.toMetricCutCapEvent.HasUniformDistanceScalar Cdist) ∧
          E.transition.boundaryFrameReversing ∧
          E.toMetricCutCapEvent.poincareStandardDiscarded ∧
          ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F := by
  obtain ⟨Cdist, hCdistData⟩ :=
    Surgery.Topology.exists_uniform_horn_cutoff_record_of_fineCutNecks_of_le_with_radial_coordinates_with_distance_scalars.{u}
  have hCdist := hCdistData.1
  obtain ⟨fixed, c, hcData⟩ := hCdistData.2
  have hc := hcData.1
  have hF := hcData.2
  clear hCdistData hcData
  refine ⟨Cdist, hCdist, fixed, c, hc, ?_⟩
  intro P₀ g₀
  have hpinch := Pinching.pinchingThroughSurgery P₀ g₀
  have hstrong := Contract.strong_necks_of_cutoff_class P₀ g₀
  have hfine := Contract.fineCutNeckSupplyStrong_holds P₀ g₀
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
  obtain ⟨r, hr⟩ : ∃ r : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd + (1 / 1000 : ℝ)⁻¹ + 1 < r :=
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
  obtain ⟨p₀, hpf, hpD, hpm, hpa, hpc, hpδ, hpρ, hpp⟩ : ∃ p₀ : Surgery.Topology.CutoffParameters,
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
    Surgery.Topology.CutoffParameters.recenterConstant_mul_le_half hc0 hpc.le hδbc⟩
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
      DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ parameters.modelRadius → E.HasUniformDistanceScalar Cdist :=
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
  ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
  ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric),
  ∀ (B εbar : ℝ), 0 < B → 0 < εbar →
  ∀ Ctime : ℝ≥0,
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ ε ≤ εbar ∧
  ∀ (C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (Cgrad : ℝ≥0) (κ a₀ : ℝ),
    1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < δmax → 0 < ρmax →
    0 < εcap → 0 < Dcap → 0 < κ → 0 < a₀ →
  ∃ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound v : ℝ),
    p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
    p₀.modelAccuracy ≤ εcap ∧ Dcap ≤ p₀.modelRadius ∧ mcap ≤ p₀.modelOrder ∧
    0 < δbound ∧ δbound ≤ δmax ∧ 0 < ρbound ∧ ρbound ≤ ρmax ∧ p₀.recenterConstant ≤ recenterConstant ∧
    0 < v ∧
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}), Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory →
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
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B →
        ∀ hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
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
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε) →
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀) →
        ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
          (E : Surgery.Topology.RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
            (H.time (Fin.last H.eventCount)) s)
          (hinit : E.toMetricCutCapEvent.incoming.flow.metric
            (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
          (q : Surgery.Topology.CutoffParameters),
          E.incoming = G ∧
          (H.appendEvent E.incoming.lt E hinit).hasCanonicalCutoffRecords p₀ δbound ρbound ∧
          q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
          q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
          q.recenterConstant = p₀.recenterConstant ∧
          (∃ Record : Surgery.Topology.GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q,
            (∀ b, (Record.static b).hasLinkedCanonicalWindow) ∧
            (∀ b, (Record.static b).witness.HasRadialCoordinates) ∧
            Record.DeepNecks (5 / 4) ∧
            q.delta s ≤ δbound ∧ q.neckRadius s ≤ ρbound) ∧
          E.transition.boundaryFrameReversing ∧
          E.toMetricCutCapEvent.poincareStandardDiscarded ∧
          ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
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
  ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
  ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric),
  ∀ (B εbar : ℝ), 0 < B → 0 < εbar →
  ∀ Ctime : ℝ≥0,
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ ε ≤ εbar ∧
  ∀ (C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (Cgrad : ℝ≥0) (κ a₀ : ℝ),
    1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < δmax → 0 < ρmax →
    0 < εcap → 0 < Dcap → 0 < κ → 0 < a₀ →
  ∃ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound v : ℝ),
    p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
    p₀.modelAccuracy ≤ εcap ∧ Dcap ≤ p₀.modelRadius ∧ mcap ≤ p₀.modelOrder ∧
    0 < δbound ∧ δbound ≤ δmax ∧ 0 < ρbound ∧ ρbound ≤ ρmax ∧ p₀.recenterConstant ≤ recenterConstant ∧
    0 < v ∧
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}), Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory →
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
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B →
        ∀ hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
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
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε) →
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀) →
        ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
          (E : Surgery.Topology.RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
            (H.time (Fin.last H.eventCount)) s)
          (hinit : E.toMetricCutCapEvent.incoming.flow.metric
            (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
          (q : Surgery.Topology.CutoffParameters),
          E.incoming = G ∧
          (H.appendEvent E.incoming.lt E hinit).hasCanonicalCutoffRecords p₀ δbound ρbound ∧
          q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
          q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
          q.recenterConstant = p₀.recenterConstant ∧
          Nonempty (Surgery.Topology.GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
            (Fin.last H.eventCount) q) ∧
          E.transition.boundaryFrameReversing ∧
          E.toMetricCutCapEvent.poincareStandardDiscarded ∧
          ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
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

end DifferentialGeometry.RicciFlow.Surgery.Noncollapsing

end

end

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set _root_.MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal NNReal

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem common_scaffold_distance_scalars_append
    (H : RetainedCoreHistory.{u}) {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hi : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (Cdist : ℝ≥0)
    (hDistanceOld : ∀ i : Fin H.eventCount,
      (H.toHistory.event i).HasUniformDistanceScalar Cdist)
    (hDistanceE : E.toMetricCutCapEvent.HasUniformDistanceScalar Cdist) :
    ∀ i : Fin (H.appendEvent E.incoming.lt E hi).eventCount,
      EventData.MetricCutCapEvent.HasUniformDistanceScalar
        ((H.appendEvent E.incoming.lt E hi).toHistory.event i) Cdist := by
  classical
  intro i
  cases i using Fin.lastCases with
  | last =>
    change EventData.MetricCutCapEvent.HasUniformDistanceScalar
      (H.extendCoreEventFamily E (Fin.last H.eventCount)).toMetricCutCapEvent Cdist
    rw [H.extendCoreEventFamily_toMetricCutCapEvent,
      EventData.ObservedHistory.extendEventFamily_last, EventData.ObservedHistory.extendEventFamilyLast]
    exact (EventData.MetricCutCapEvent.transport_samePresentation _ _ _ _
      E.toMetricCutCapEvent).symm.hasUniformDistanceScalar hDistanceE
  | cast i =>
    change EventData.MetricCutCapEvent.HasUniformDistanceScalar
      (H.extendCoreEventFamily E i.castSucc).toMetricCutCapEvent Cdist
    rw [H.extendCoreEventFamily_toMetricCutCapEvent,
      EventData.ObservedHistory.extendEventFamily_castSucc, EventData.ObservedHistory.extendEventFamilyCast]
    exact (EventData.MetricCutCapEvent.transport_samePresentation _ _ _ _
      (H.toHistory.event i)).symm.hasUniformDistanceScalar (hDistanceOld i)

theorem exists_common_scaffold_noncollapsed_geometric_observation_before_quality_with_radial_coordinates_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenterConstant : ℝ),
    (4 ≤ recenterConstant ∧ ∃ (A : ℝ) (hA : 0 < A),
      fixed = DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength A hA ∧
      DifferentialGeometry.RicciFlow.Surgery.StandardCap.StaticCollarAdmits.{0, 0, u} A hA) ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
      p₀.modelAccuracy ≤ εcut ∧ Dcut ≤ p₀.modelRadius ∧ mcut ≤ p₀.modelOrder ∧
      δbound ≤ δcut ∧ ρbound ≤ ρcut ∧ p₀.recenterConstant * δbound ≤ 1 / 2 ∧
      0 < δbound ∧ 0 < ρbound ∧ 0 < v ∧
      ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
        K.horizon = B ∧ (InitialIdentification.atZero P g).IsPrefixOf A ∧
        (∀ i : Fin K.eventCount, (K.toHistory.event i).HasUniformDistanceScalar Cdist) ∧
        HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
        (∀ i b, ((records i).static b).witness.HasRadialCoordinates ∧
          ((records i).static b).hasLinkedCanonicalWindow) ∧
        RecordHypFar (5 / 4) K records ∧
        K.NoncollapsedBefore κ ε B ∧
        ∀ i : Fin K.eventCount,
          ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                (K.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F := by
  classical
  obtain ⟨Cdist, hCdist, fixed, Λ, hΛfour, hstep⟩ :=
    Noncollapsing.exists_uniform_scaffold_surgery_step_with_radial_coordinates_with_distance_scalars.{u}
  refine ⟨Cdist, hCdist, fixed, Λ, hΛfour, ?_⟩
  intro P g B hB
  obtain ⟨εcanbar, hεcanbar, hcn⟩ := general_strong_canonical P g
  obtain ⟨εregbar, hεregbar, hregular⟩ := DifferentialGeometry.RicciFlow.Surgery.exists_regular_observation_noncollapsed P g
  let εbar : ℝ := min εcanbar εregbar
  have hεbar : 0 < εbar := lt_min hεcanbar hεregbar
  have hΛ : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛfour.1
  have hstepB := hstep P g B εbar hB hεbar
  obtain ⟨_, _, _, _, q₀, _, δ₀, ρ₀, ε₀, D₀, m₀, Ctime, _, _, _, -, -, -, -, hq₀, -, hδ₀, hρ₀,
    hε₀, _, -, -, hcl₀⟩ := hcn B (min (1 / 22) εbar) Λ hB (lt_min (by norm_num) hεbar)
      ((min_le_left _ _).trans_lt (by norm_num))
      ((min_le_right _ _).trans (min_le_left _ _)) hΛ
  obtain ⟨ε, hε, hε', hεbarε, hstepε⟩ := hstepB Ctime
  obtain ⟨C1, C2, C1s, C2s, q₁, τmin, δ₁, ρ₁, ε₁, D₁, m₁, _, Cgrad, κ, a₀, hC1, hC2, hC1s, hC2s,
    -, hτ, hδ₁, hρ₁, hε₁, -, hκ, ha₀, hcl₁⟩ := hcn B ε Λ hB hε hε'
      (hεbarε.trans (min_le_left _ _)) hΛ
  obtain ⟨δR, ρR, εR, DR, mR, κR, hδR, hρR, hεR, _, hκR, hNCR⟩ :=
    hregular (B + 1) ε Λ (hB.trans (lt_add_one B)) hε hε'
      (hεbarε.trans (min_le_right _ _)) hΛ
  refine ⟨ε, κR, hε, hε', hκR, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨p₀, δbound, ρbound, v, hpf, hpc, hacc, hD, hm, hδbound, hδle, hρbound, hρle, hΛle, hv, hnext⟩ :=
    hstepε C1 C2 C1s C2s (max q₀ q₁) τmin
      (min (min (min δ₀ δ₁) δR) (min δcut (2 * Λ)⁻¹))
      (min (min (min ρ₀ ρ₁) ρR) ρcut) (min (min (min ε₀ ε₁) εR) (min εcut (1 / 2)))
      (max (max (max D₀ D₁) DR) (max Dcut (DifferentialGeometry.Geometry.Neck.standardCapL + 1))) (max (max (max m₀ m₁) mR) mcut) Cgrad κ a₀
      hC1 hC2 hC1s hC2s (lt_max_of_lt_left hq₀) hτ
      (lt_min (lt_min (lt_min hδ₀ hδ₁) hδR) (lt_min hδcut (by positivity)))
      (lt_min (lt_min (lt_min hρ₀ hρ₁) hρR) hρcut)
      (lt_min (lt_min (lt_min hε₀ hε₁) hεR) (lt_min hεcut (by norm_num)))
      (lt_max_of_lt_right (hDcut.trans_le (le_max_left _ _))) hκ ha₀
  obtain ⟨hacc, haccRequest⟩ := le_min_iff.mp hacc
  obtain ⟨haccRequest, haccHalf⟩ := le_min_iff.mp haccRequest
  obtain ⟨hD, hDRequest⟩ := max_le_iff.mp hD
  obtain ⟨hDRequest, hDClosed⟩ := max_le_iff.mp hDRequest
  obtain ⟨hm, hmRequest⟩ := max_le_iff.mp hm
  obtain ⟨hδle, hδRequest⟩ := le_min_iff.mp hδle
  obtain ⟨hρle, hρRequest⟩ := le_min_iff.mp hρle
  obtain ⟨hδRequest, hδΛ⟩ := le_min_iff.mp hδRequest
  have hrec : p₀.recenterConstant * δbound ≤ 1 / 2 := by
    have hprod : δbound * (2 * Λ) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * Λ)).mp (by simpa only [one_div] using hδΛ)
    have hle := mul_le_mul_of_nonneg_right hΛle hδbound.le
    nlinarith only [hprod, hle]
  obtain ⟨hacc, haccR⟩ := le_min_iff.mp hacc
  obtain ⟨hD, hDR⟩ := max_le_iff.mp hD
  obtain ⟨hm, hmR⟩ := max_le_iff.mp hm
  obtain ⟨hδle, hδRle⟩ := le_min_iff.mp hδle
  obtain ⟨hρle, hρRle⟩ := le_min_iff.mp hρle
  rw [le_min_iff] at hacc hδle hρle
  rw [max_le_iff] at hD hm
  have hnoncollapse : ∀ (H : RetainedCoreHistory.{u})
      (A : InitialIdentification P g H.toHistory) (p : CutoffParameters)
      (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon ≤ B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      H.NoncollapsedBefore κR ε H.horizon := by
    intro H A p records hHB hfamily
    exact hNCR p₀ δbound ρbound haccR hDR hmR hδRle hρRle hΛle
      H A p records (hHB.trans_lt (lt_add_one B)) hfamily
  have step : ∀ (H : RetainedCoreHistory.{u})
        (A : InitialIdentification P g H.toHistory) (p : CutoffParameters)
        (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound old →
        (∀ i b, ((old i).static b).witness.HasRadialCoordinates ∧
          ((old i).static b).hasLinkedCanonicalWindow) →
        RecordHypFar (5 / 4) H old →
        ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s), s ≤ B →
          G.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount) → G.SingularEndpoint →
          ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
            (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
              (H.time (Fin.last H.eventCount)) s)
            (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
              H.initialMetric (Fin.last H.eventCount))
            (A' : InitialIdentification P g (H.appendEvent E.incoming.lt E hinit).toHistory)
            (q : CutoffParameters)
            (new : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q)
            (records : ∀ i : Fin (H.appendEvent E.incoming.lt E hinit).eventCount,
              GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory i
                (p.spliceAfter q H.horizon)),
            E.incoming = G ∧ H.horizon < s ∧ A.IsPrefixOf A' ∧
            (q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
              q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
              q.recenterConstant = p₀.recenterConstant) ∧
            q.delta s ≤ δbound ∧ q.neckRadius s ≤ ρbound ∧
            (∀ b, (new.static b).hasCanonicalWindow) ∧
            (H.appendEvent E.incoming.lt E hinit).IsCanonicalCutoffRecordFamily
              p₀ δbound ρbound records ∧
            (∀ i b, ((records i).static b).witness.HasRadialCoordinates ∧
          ((records i).static b).hasLinkedCanonicalWindow) ∧
            RecordHypFar (5 / 4) (H.appendEvent E.incoming.lt E hinit) records ∧
            (∀ i : Fin H.eventCount,
              HEq (records i.castSucc).nominalRadius (old i).nominalRadius ∧
              HEq (records i.castSucc).delta (old i).delta ∧
              HEq (records i.castSucc).order (old i).order ∧
              HEq (records i.castSucc).neck (old i).neck ∧
              HEq (records i.castSucc).static (old i).static) ∧
            HEq (records (Fin.last H.eventCount)).nominalRadius new.nominalRadius ∧
            HEq (records (Fin.last H.eventCount)).delta new.delta ∧
            HEq (records (Fin.last H.eventCount)).order new.order ∧
            HEq (records (Fin.last H.eventCount)).neck new.neck ∧
            HEq (records (Fin.last H.eventCount)).static new.static ∧
            E.toMetricCutCapEvent.HasUniformDistanceScalar Cdist ∧
            E.transition.boundaryFrameReversing ∧
            E.toMetricCutCapEvent.poincareStandardDiscarded ∧
            ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F := by
    intro H A p old hhor hold hcoordinatesOld hdeepOld s G hs hinit hsing
    let J := H.prefixAt (Fin.last H.eventCount)
    let initial : InitialIdentification P g J.toHistory := A.ofStageZero rfl HEq.rfl
    have hJhor : J.horizon < B := H.time_le_horizon.trans_lt hhor
    have hInv : J.hasCanonicalCutoffRecords p₀ δbound ρbound :=
      (J.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mpr
        ⟨p, H.prefixRecords (Fin.last H.eventCount) old,
          H.isCanonicalCutoffRecordFamily_prefixAt (Fin.last H.eventCount) hold⟩
    obtain ⟨hderiv, -, -, -, -, -, hslab₀⟩ :=
      hcl₀ p₀ δbound ρbound hacc.1 hD.1 hm.1 hδle.1 hρle.1 hΛle J initial rfl hJhor hInv
    obtain ⟨-, hgrad, hcan, hspat, hpinch, hnc, hslab₁⟩ :=
      hcl₁ p₀ δbound ρbound hacc.2 hD.2 hm.2 hδle.2 hρle.2 hΛle J initial rfl hJhor hInv
    obtain ⟨hderivG, -⟩ := hslab₀ s G hs hinit hsing
    obtain ⟨-, hgradG, hcanG, hspatG, hncG⟩ := hslab₁ s G hs hinit hsing
    obtain ⟨Q, E, hinitE, q, hEG, _, hqf, hqD, hqm, hqε, hqc, hrecord,
      hDistance, hbfr, hctrl, hdebit⟩ :=
      hnext J initial rfl hJhor hInv
        (fun j y t ht hR => hderiv j y t ht ((le_max_left _ _).trans_lt hR))
        (fun j => (J.toHistory.event j).incoming.gradientBoundBefore_of_threshold_le
          (le_max_right _ _) (hgrad j))
        (fun j => (J.toHistory.event j).incoming.canonicalBefore_of_threshold_le
          (le_max_right _ _) (hcan j))
        (fun j => (J.toHistory.event j).incoming.spatiallyCanonicalBefore_of_threshold_le
          (le_max_right _ _) (hspat j))
        hpinch hnc s G hs hinit hsing
        (fun y t ht hR => hderivG y t ht ((le_max_left _ _).trans_lt hR))
        (G.gradientBoundBefore_of_threshold_le (le_max_right _ _) hgradG)
        (fun y t ht hR hτ => hcanG y t ht ((le_max_right _ _).trans_lt hR) hτ)
        (G.spatiallyCanonicalBefore_of_threshold_le (le_max_right _ _) hspatG) hncG
    let E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
        (H.time (Fin.last H.eventCount)) s := E
    have hinitE : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount) := hinitE
    obtain ⟨new, hwinNew, hcoordinatesNew, hdeepNew, hδnew, hρnew⟩ := hrecord
    let new : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinitE).toHistory
        (Fin.last H.eventCount) q := new
    have hsingE : E.incoming.SingularEndpoint := hEG.symm ▸ hsing
    have hfuture : H.horizon < s := singular_event_after_horizon H E hinitE hsingE
    obtain ⟨A', hA⟩ := marked_singular_event_extension H A E hinitE hsingE
    obtain ⟨records, hfamily, hOld, hNewNominal, hNewDelta, hNewOrder, hNewNeck, hNewStatic⟩ :=
      H.exists_isCanonicalCutoffRecordFamily_appendEvent_spliceAfter E.incoming.lt E hinitE
        hfuture old hold new ⟨hqf, hqD, hqm, hqε, hqc⟩
        (fun b => (hwinNew b).hasCanonicalWindow) hδnew hρnew
    have hE (i : Fin H.eventCount) : HEq ((H.appendEvent E.incoming.lt E hinitE).toHistory.event i.castSucc)
        (H.toHistory.event i) := by
      change HEq ((H.extendCoreEventFamily E i.castSucc).toMetricCutCapEvent)
        (H.toHistory.event i)
      exact (heq_of_eq (H.extendCoreEventFamily_toMetricCutCapEvent E i.castSucc)).trans
        (H.toHistory.appendEvent_event_castSucc_heq
          E.incoming.lt E.toMetricCutCapEvent hinitE i)
    have hcoordinates : ∀ i b, ((records i).static b).witness.HasRadialCoordinates ∧
        ((records i).static b).hasLinkedCanonicalWindow := by
      intro i
      cases i using Fin.lastCases with
      | last =>
        intro b
        constructor
        · exact EventData.MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
            rfl rfl rfl rfl HEq.rfl
            (hold.1.trans hqf.symm) (hold.2.1.trans hqD.symm)
            (hold.2.2.1.trans hqm.symm) (hold.2.2.2.1.trans hqε.symm)
            new.static (records (Fin.last H.eventCount)).static hNewStatic hcoordinatesNew b
        · exact EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_family_heq
            rfl rfl rfl rfl HEq.rfl
            (hold.1.trans hqf.symm) (hold.2.1.trans hqD.symm)
            (hold.2.2.1.trans hqm.symm) (hold.2.2.2.1.trans hqε.symm)
            new.static (records (Fin.last H.eventCount)).static hNewStatic hwinNew b
      | cast i =>
        have hstage₀ := H.appendEvent_stage_castSucc E.incoming.lt E hinitE i.castSucc
        have hstage₁ := H.appendEvent_stage_castSucc E.incoming.lt E hinitE i.succ
        have htime₀ := H.appendEvent_time_castSucc E.incoming.lt E hinitE i.castSucc
        have htime₁ := H.appendEvent_time_castSucc E.incoming.lt E hinitE i.succ
        intro b
        constructor
        · exact EventData.MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
            hstage₀
            hstage₁
            htime₀
            htime₁ (hE i)
            rfl rfl rfl rfl (old i).static (records i.castSucc).static
            (hOld i).2.2.2.2 (fun b => (hcoordinatesOld i b).1) b
        · exact EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_family_heq
            hstage₀
            hstage₁
            htime₀
            htime₁ (hE i)
            rfl rfl rfl rfl (old i).static (records i.castSucc).static
            (hOld i).2.2.2.2 (fun b => (hcoordinatesOld i b).2) b
    have hradial : ∀ i b, ((records i).static b).witness.HasRadialCoordinates :=
      fun i b => (hcoordinates i b).1
    have hdeep : RecordHypFar (5 / 4) (H.appendEvent E.incoming.lt E hinitE) records :=
      RecordHypFar.appendEvent_family H E.incoming.lt E hinitE old new records hOld
        hNewNominal hNewDelta hNewOrder hNewNeck hdeepOld.1 hdeepNew hradial
    exact ⟨Q, E, hinitE, A', q, new, records, hEG, hfuture, hA, ⟨hqf, hqD, hqm, hqε, hqc⟩,
      hδnew, hρnew, (fun b => (hwinNew b).hasCanonicalWindow), hfamily, hcoordinates, hdeep,
      hOld, hNewNominal, hNewDelta, hNewOrder,
      hNewNeck, hNewStatic,
      hDistance (hqε.trans_le haccHalf) (hDClosed.trans hqD.symm.le), hbfr, hctrl, hdebit⟩
  obtain ⟨a, ha, hfixed, hlower⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound g
  refine ⟨p₀, δbound, ρbound, v, hpf, hpc, haccRequest, hDRequest, hmRequest,
    hδRequest, hρRequest, hrec, hδbound, hρbound, hv, ?_⟩
  let H₀ := RetainedCoreHistory.atZero P g
  let A₀ := InitialIdentification.atZero P g
  let S : Set (RetainedCoreHistory.{u}) := {K | K.horizon ≤ B ∧
    ∃ (A : InitialIdentification P g K.toHistory), A₀.IsPrefixOf A ∧
    ∃ (p : CutoffParameters)
      (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
      (∀ i : Fin K.eventCount, (K.toHistory.event i).HasUniformDistanceScalar Cdist) ∧
      HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
      (∀ i b, ((records i).static b).witness.HasRadialCoordinates ∧
          ((records i).static b).hasLinkedCanonicalWindow) ∧
      RecordHypFar (5 / 4) K records ∧
      ∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F}
  have hzero : H₀ ∈ S := by
    refine ⟨hB.le, A₀, InitialIdentification.IsPrefixOf.refl A₀, p₀,
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_,
      (fun i => Fin.elim0 i), ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      (fun i => Fin.elim0 i)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hprefix : ∀ K ∈ S, H₀.toHistory.IsPrefixOf K.toHistory := by
    rintro K ⟨_, A, hA, _⟩
    exact hA.1
  let budget : ℝ := Nat.card (ConnectedComponents (H₀.stage 0).Carrier) +
    2 * (Real.exp ((3 / a) * B) *
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H₀.stage 0).Carrier
        (H₀.initialMetric 0) univ).toReal / v)
  have hcount : ∀ K ∈ S, K.eventCount ≤ ⌈budget⌉₊ := by
    intro K hK
    obtain ⟨hKB, A, hA, p, records, _, _, _, _, _, hdebit⟩ := hK
    obtain ⟨hfixedK, hlowerK⟩ := A.fixedHamiltonIveyRegion_and_scalar_lower_bound hfixed hlower
    have hb := K.toHistory.eventCount_le_card_initial_add_volume_bound_of_fixedHamiltonIveyRegion
      records ha hfixedK hlowerK hv hKB hdebit
    rw [DifferentialGeometry.RicciFlow.Surgery.Topology.initial_card_add_volume_eq_of_isPrefixOf hA.1 v (3 / a) B] at hb
    exact (Nat.cast_le (α := ℝ)).mp (hb.trans (Nat.le_ceil budget))
  have hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s), s ≤ B →
        G.flow.metric (K.time (Fin.last K.eventCount)) =
          K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
        ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
          (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
            (K.time (Fin.last K.eventCount)) s)
          (hi : E.incoming.flow.metric (K.time (Fin.last K.eventCount)) =
            K.initialMetric (Fin.last K.eventCount)),
          E.incoming = G ∧ K.appendEvent E.incoming.lt E hi ∈ S := by
    intro K hK hKB s G hs hG hsing
    obtain ⟨_, A, hA, p, records, hDistanceOld, hcontrol, hclass, hcoordinates, hdeep, hdebit⟩ := hK
    obtain ⟨Q, E, hi, A', q, _, records', hEG, _, hAA', _, _, _, _, hclass', hcoordinates',
      hdeep', _, _, _, _, _, _, hDistanceE, hbfr, hdiscard, hdebitE⟩ :=
      step K A p records hKB hclass hcoordinates hdeep s G hs hG hsing
    have hDistanceAppend :=
      common_scaffold_distance_scalars_append K E hi Cdist hDistanceOld hDistanceE
    have hcontrolE : SurgeryEventControl E := ⟨hEG.symm ▸ hsing, hbfr, hdiscard⟩
    refine ⟨Q, E, hi, hEG, hs, A', hA.trans hAA', p.spliceAfter q K.horizon, records',
      hDistanceAppend, history_control_append K hcontrol E hi hcontrolE, hclass', hcoordinates',
      hdeep', ?_⟩
    exact K.appendEvent_compact_volume_debit E.incoming.lt E hi v hdebit hdebitE
  obtain ⟨J, hJ, heq | hclosed⟩ :=
    H₀.exists_closedSlab_extension_of_eventCount_bounded S hzero hprefix
      (fun K hK => hK.1) hcount hproduce
  · obtain ⟨hJB, A, hA, p, records, hDistance, hcontrol, hclass, hcoordinates, hdeep, hdebit⟩ := hJ
    have hncJ := hnoncollapse J A p records hJB hclass
    rw [heq] at hncJ
    exact ⟨J, A, p, records, heq, hA, hDistance, hcontrol, hclass, hcoordinates, hdeep, hncJ,
      hdebit⟩
  · obtain ⟨hJB, G, hG, _⟩ := hclosed
    obtain ⟨_, A, hA, p, records, hDistance, hcontrol, hclass, hcoordinates, hdeep, hdebit⟩ := hJ
    obtain ⟨A', hAA'⟩ := marked_closed_extension J A hJB G hG
    let K := J.extendHorizon B hJB G hG
    let records' : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p :=
      fun i => GeometricCutoffRecord.extendHorizon B hJB G hG (records i)
    have hclass' : K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records' := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hclass
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨K, A', p, records', rfl, hA.trans hAA', hDistance,
      history_control_extend J hcontrol hJB G hG, hclass', hcoordinates,
      RecordHypFar.extendHorizon B hJB G hG hdeep,
      hnoncollapse K A' p records' le_rfl hclass', hdebit⟩

theorem exists_common_scaffold_noncollapsed_geometric_observation_before_quality_with_radial_coordinates :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
      p₀.modelAccuracy ≤ εcut ∧ Dcut ≤ p₀.modelRadius ∧ mcut ≤ p₀.modelOrder ∧
      δbound ≤ δcut ∧ ρbound ≤ ρcut ∧ p₀.recenterConstant * δbound ≤ 1 / 2 ∧
      0 < δbound ∧ 0 < ρbound ∧ 0 < v ∧
      ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
        K.horizon = B ∧ (InitialIdentification.atZero P g).IsPrefixOf A ∧
        HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
        (∀ i b, ((records i).static b).witness.HasRadialCoordinates ∧
          ((records i).static b).hasLinkedCanonicalWindow) ∧
        RecordHypFar (5 / 4) K records ∧
        K.NoncollapsedBefore κ ε B ∧
        ∀ i : Fin K.eventCount,
          ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                (K.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F := by
  obtain ⟨_, _, distanceProjectionSource⟩ :=
    exists_common_scaffold_noncollapsed_geometric_observation_before_quality_with_radial_coordinates_with_distance_scalars.{u}
  obtain ⟨fixed, recenterConstant, distanceProjectionh1⟩ := distanceProjectionSource
  refine ⟨fixed, recenterConstant, ?_⟩
  obtain ⟨distanceProjectionfield2, distanceProjectionh3⟩ := distanceProjectionh1
  refine ⟨distanceProjectionfield2.1, ?_⟩
  intro P g B distanceProjectionx4
  have distanceProjectionh5 := @distanceProjectionh3 P g B distanceProjectionx4
  obtain ⟨ε, κ, distanceProjectionh6⟩ := distanceProjectionh5
  refine ⟨ε, κ, ?_⟩
  obtain ⟨distanceProjectionfield7, distanceProjectionfield8, distanceProjectionfield9,
    distanceProjectionh10⟩ := distanceProjectionh6
  refine ⟨distanceProjectionfield7, distanceProjectionfield8, distanceProjectionfield9, ?_⟩
  intro δcut ρcut εcut Dcut mcut distanceProjectionx11 distanceProjectionx12 distanceProjectionx13
    distanceProjectionx14
  have distanceProjectionh15 := @distanceProjectionh10 δcut ρcut εcut Dcut mcut
    distanceProjectionx11 distanceProjectionx12 distanceProjectionx13 distanceProjectionx14
  obtain ⟨p₀, δbound, ρbound, v, distanceProjectionh16⟩ := distanceProjectionh15
  refine ⟨p₀, δbound, ρbound, v, ?_⟩
  obtain ⟨distanceProjectionfield17, distanceProjectionfield18, distanceProjectionfield19,
    distanceProjectionfield20, distanceProjectionfield21, distanceProjectionfield22,
    distanceProjectionfield23, distanceProjectionfield24, distanceProjectionfield25,
    distanceProjectionfield26, distanceProjectionfield27, distanceProjectionh28⟩ :=
    distanceProjectionh16
  refine ⟨distanceProjectionfield17, distanceProjectionfield18, distanceProjectionfield19,
    distanceProjectionfield20, distanceProjectionfield21, distanceProjectionfield22,
    distanceProjectionfield23, distanceProjectionfield24, distanceProjectionfield25,
    distanceProjectionfield26, distanceProjectionfield27, ?_⟩
  obtain ⟨K, A, p, records, distanceProjectionh29⟩ := distanceProjectionh28
  refine ⟨K, A, p, records, ?_⟩
  obtain ⟨distanceProjectionfield30, distanceProjectionfield31, distanceProjectionh32⟩ :=
    distanceProjectionh29
  refine ⟨distanceProjectionfield30, distanceProjectionfield31, ?_⟩
  exact distanceProjectionh32.2

theorem exists_common_scaffold_noncollapsed_geometric_observation_before_quality :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
      p₀.modelAccuracy ≤ εcut ∧ Dcut ≤ p₀.modelRadius ∧ mcut ≤ p₀.modelOrder ∧
      δbound ≤ δcut ∧ ρbound ≤ ρcut ∧ p₀.recenterConstant * δbound ≤ 1 / 2 ∧
      0 < δbound ∧ 0 < ρbound ∧ 0 < v ∧
      ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
        K.horizon = B ∧ (InitialIdentification.atZero P g).IsPrefixOf A ∧
        HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
        K.NoncollapsedBefore κ ε B ∧
        ∀ i : Fin K.eventCount,
          ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                (K.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F := by
  have radialProjectionSource :=
    exists_common_scaffold_noncollapsed_geometric_observation_before_quality_with_radial_coordinates.{u}
  obtain ⟨fixed, recenterConstant, radialProjectionh1⟩ := radialProjectionSource
  refine ⟨fixed, recenterConstant, ?_⟩
  obtain ⟨radialProjectionfield2, radialProjectionh3⟩ := radialProjectionh1
  refine ⟨radialProjectionfield2, ?_⟩
  intro P g B radialProjectionx4
  have radialProjectionh5 := @radialProjectionh3 P g B radialProjectionx4
  obtain ⟨ε, κ, radialProjectionh6⟩ := radialProjectionh5
  refine ⟨ε, κ, ?_⟩
  obtain ⟨radialProjectionfield7, radialProjectionfield8, radialProjectionfield9,
    radialProjectionh10⟩ := radialProjectionh6
  refine ⟨radialProjectionfield7, radialProjectionfield8, radialProjectionfield9, ?_⟩
  intro δcut ρcut εcut Dcut mcut radialProjectionx11 radialProjectionx12 radialProjectionx13
    radialProjectionx14
  have radialProjectionh15 := @radialProjectionh10 δcut ρcut εcut Dcut mcut radialProjectionx11
    radialProjectionx12 radialProjectionx13 radialProjectionx14
  obtain ⟨p₀, δbound, ρbound, v, radialProjectionh16⟩ := radialProjectionh15
  refine ⟨p₀, δbound, ρbound, v, ?_⟩
  obtain ⟨radialProjectionfield17, radialProjectionfield18, radialProjectionfield19,
    radialProjectionfield20, radialProjectionfield21, radialProjectionfield22,
    radialProjectionfield23, radialProjectionfield24, radialProjectionfield25,
    radialProjectionfield26, radialProjectionfield27, radialProjectionh28⟩ := radialProjectionh16
  refine ⟨radialProjectionfield17, radialProjectionfield18, radialProjectionfield19,
    radialProjectionfield20, radialProjectionfield21, radialProjectionfield22,
    radialProjectionfield23, radialProjectionfield24, radialProjectionfield25,
    radialProjectionfield26, radialProjectionfield27, ?_⟩
  obtain ⟨K, A, p, records, radialProjectionh29⟩ := radialProjectionh28
  refine ⟨K, A, p, records, ?_⟩
  obtain ⟨radialProjectionfield30, radialProjectionfield31, radialProjectionfield32,
    radialProjectionfield33, radialProjectionh34⟩ := radialProjectionh29
  refine ⟨radialProjectionfield30, radialProjectionfield31, radialProjectionfield32,
    radialProjectionfield33, ?_⟩
  exact radialProjectionh34.2.2

theorem exists_common_scaffold_noncollapsed_geometric_observation :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (p₀ : CutoffParameters) (δbound ρbound ε κ v : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenterConstant ∧
      p₀.modelAccuracy ≤ εcut ∧ Dcut ≤ p₀.modelRadius ∧ mcut ≤ p₀.modelOrder ∧
      δbound ≤ δcut ∧ ρbound ≤ ρcut ∧ p₀.recenterConstant * δbound ≤ 1 / 2 ∧
      0 < δbound ∧ 0 < ρbound ∧ 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧ 0 < v ∧
      ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
        K.horizon = B ∧ (InitialIdentification.atZero P g).IsPrefixOf A ∧
        HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
        K.NoncollapsedBefore κ ε B ∧
        ∀ i : Fin K.eventCount,
          ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                (K.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F := by
  obtain ⟨fixed, c, hc, make⟩ :=
    exists_common_scaffold_noncollapsed_geometric_observation_before_quality.{u}
  refine ⟨fixed, c, hc, ?_⟩
  intro P g B hB δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨ε, κ, hε, hε11, hκ, make⟩ := make P g B hB
  obtain ⟨p₀, δbound, ρbound, v, hpf, hpc, hacc, hD, hm, hδcut', hρcut', hrec,
    hδ, hρ, hv, hK⟩ := make δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  exact ⟨p₀, δbound, ρbound, ε, κ, v, hpf, hpc, hacc, hD, hm,
    hδcut', hρcut', hrec, hδ, hρ, hε, hε11, hκ, hv, hK⟩

end DifferentialGeometry.RicciFlow.Surgery

end
end

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_common_scaffold_extension_with_raw_prefix_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ),
    (4 ≤ recenter ∧ ∃ (A : ℝ) (hA : 0 < A),
      fixed = DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength A hA ∧
      DifferentialGeometry.RicciFlow.Surgery.StandardCap.StaticCollarAdmits.{0, 0, u} A hA) ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
      (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (pH : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH),
      pH.fixed = fixed → pH.recenterConstant = recenter →
      DifferentialGeometry.Geometry.Neck.transitionEnd < pH.modelRadius + 1 →
      HistoryEventControl H → (∀ i b, ((old i).static b).hasCanonicalWindow) →
    ∀ (εH κH : ℝ), 0 < εH → 0 < κH →
      H.NoncollapsedBefore κH εH H.horizon →
    ∀ T : ℝ, H.horizon < T →
    ∃ εK κK κJ : ℝ, 0 < εK ∧ εK < 1 / 11 ∧ 0 < κK ∧ 0 < κJ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (K : RetainedCoreHistory.{u})
      (IK : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) K.toHistory)
      (p₀ pF : CutoffParameters) (δbound ρbound v : ℝ)
      (fine : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pF),
      K.horizon = T - H.time (Fin.last H.eventCount) ∧
      (InitialIdentification.atZero (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount))).IsPrefixOf IK ∧
      (∀ i : Fin K.eventCount, (K.toHistory.event i).HasUniformDistanceScalar Cdist) ∧
        HistoryEventControl K ∧ K.NoncollapsedBefore κK εK K.horizon ∧
      pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      0 < δbound ∧ δbound ≤ δcut ∧ 0 < ρbound ∧ ρbound ≤ ρcut ∧
      p₀.recenterConstant * δbound ≤ 1 / 2 ∧ 0 < v ∧
      K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound fine ∧
      (∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F) ∧
      ∃ (hwin : ∀ i b, ((fine i).static b).hasLinkedCanonicalWindow)
        (_hrecK : RecordHypFar (5 / 4) K fine)
        (hD : pH.modelRadius ≤ pF.modelRadius)
        (hm : pH.modelOrder ≤ pF.modelOrder)
        (hacc : pF.modelAccuracy ≤ pH.modelAccuracy),
        let c := H.time (Fin.last H.eventCount)
        let pC := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
          pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le hacc)
        let coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC :=
          fun i => (fine i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hD hm hacc
        let q := pH.spliceAfter (translateCutoffParameters pC c) H.horizon
        ∃ (J : RetainedCoreHistory.{u})
          (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
          (_I : RawInitialPrefix H J)
          (hn : H.eventCount ≤ J.eventCount)
          (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q)
          (_hp : H.toHistory.IsPrefixOf J.toHistory)
          (IJ : InitialIdentification P g J.toHistory),
          IH.IsPrefixOf IJ ∧ J.horizon = T ∧ HistoryEventControl J ∧
          J.NoncollapsedBefore κJ εH T ∧
          (q.fixed = pH.fixed ∧ q.modelRadius = pH.modelRadius ∧
            q.modelOrder = pH.modelOrder ∧ q.modelAccuracy = pH.modelAccuracy ∧
            q.recenterConstant = pH.recenterConstant) ∧
          (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
            (K.toHistory.stageMetric (Fin.last K.eventCount) t)) ∧
          (∀ t : ℝ, t ≤ H.horizon → q.delta t = pH.delta t ∧
            q.neckRadius t = pH.neckRadius t ∧ q.protectedRadius t = pH.protectedRadius t) ∧
          (∀ i b, ((records i).static b).hasCanonicalWindow) ∧
          (∀ i : Fin H.eventCount,
            HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
            HEq (records (i.castLE hn)).delta (old i).delta ∧
            HEq (records (i.castLE hn)).order (old i).order ∧
            HEq (records (i.castLE hn)).neck (old i).neck ∧
            HEq (records (i.castLE hn)).static (old i).static) ∧
          ∀ i : Fin K.eventCount,
            HEq (records (A.eventIndex i)).nominalRadius (fine i).nominalRadius ∧
            HEq (records (A.eventIndex i)).delta (fine i).delta ∧
            HEq (records (A.eventIndex i)).order (fine i).order ∧
            HEq (records (A.eventIndex i)).neck (fine i).neck ∧
            HEq (records (A.eventIndex i)).static
              (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b)) := by
  obtain ⟨Cdist, hCdist, fixed, recenter, hrecenter, make⟩ :=
    exists_common_scaffold_noncollapsed_geometric_observation_before_quality_with_radial_coordinates_with_distance_scalars.{u}
  refine ⟨Cdist, hCdist, fixed, recenter, hrecenter, ?_⟩
  intro P g H IH pH old hpfH hpcH hcap hcontrolH hwinH εH κH hεH hκH hncH T hT
  let c := H.time (Fin.last H.eventCount)
  have hlocal : 0 < T - c := sub_pos.mpr (H.time_le_horizon.trans_lt hT)
  obtain ⟨εK, κK, hεK, hεK11, hκK, make⟩ :=
    make (H.stage (Fin.last H.eventCount)) (H.initialMetric (Fin.last H.eventCount))
      (T - c) hlocal
  obtain ⟨κJ, hκJ, hjoin⟩ := exists_noncollapsed_affine_join
    (H.stage (Fin.last H.eventCount)) (H.initialMetric (Fin.last H.eventCount))
    hεH hεK hκH hκK
  refine ⟨εK, κK, κJ, hεK, hεK11, hκK, hκJ, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨p₀, δbound, ρbound, v, hfixedK, hrcK, haccK, hDK, hmK,
    hδK, hρK, hrec, hδbound, hρbound, hv, K, IK, pF, fine,
    hKB, hIK, hDistanceK, hcontrolK, hfamilyK, hradK, hrecK, hncK, hdebitK⟩ :=
    make δcut ρcut (min pH.modelAccuracy εcut)
      (max pH.modelRadius Dcut) (max pH.modelOrder mcut)
      hδcut hρcut (lt_min pH.modelAccuracy_pos hεcut)
      (lt_max_of_lt_right hDcut)
  rw [← hKB] at hncK
  have hpfK : pF.fixed = fixed := hfamilyK.1.trans hfixedK
  have hpcK : pF.recenterConstant = recenter := hfamilyK.2.2.2.2.1.trans hrcK
  have haccPair := le_min_iff.mp (hfamilyK.2.2.2.1.le.trans haccK)
  have hDPair := max_le_iff.mp (hDK.trans hfamilyK.2.1.symm.le)
  have hmPair := max_le_iff.mp (hmK.trans hfamilyK.2.2.1.symm.le)
  have hwinK := hfamilyK.2.2.2.2.2.1
  refine ⟨K, IK, p₀, pF, δbound, ρbound, v, fine, hKB, hIK, hDistanceK, hcontrolK, hncK,
    hpfK, hpcK, haccPair.2, hDPair.2, hmPair.2, hδbound, hδK, hρbound, hρK,
    hrec, hv, hfamilyK, hdebitK, (fun i b => (hradK i b).2), hrecK, hDPair.1, hmPair.1, haccPair.1, ?_⟩
  let pC := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
    pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccPair.1)
  let coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC :=
    fun i => (fine i).restrictModelWindow (hwinK i) pH.modelRadius_pos
      hDPair.1 hmPair.1 haccPair.1
  have hs : K.stage 0 = H.stage (Fin.last H.eventCount) := by
    simpa only [Fin.cast_zero, EventData.ObservedHistory.restrict_stage_zero]
      using hIK.1.presentation.stage_eq 0
  have hmetric : HEq (K.initialMetric 0) (H.initialMetric (Fin.last H.eventCount)) := by
    simpa only [Fin.cast_zero, EventData.ObservedHistory.restrict_initialMetric_zero,
      EventData.ObservedHistory.restrict_stage_zero] using hIK.1.presentation.initialMetric_heq 0
  have hsum : K.horizon + c = T := by rw [hKB]; ring
  have hreach : H.horizon ≤ K.horizon + c := hT.le.trans_eq hsum.symm
  have hstatic : pC.fixed = pH.fixed ∧ pC.modelRadius = pH.modelRadius ∧
      pC.modelOrder = pH.modelOrder ∧ pC.modelAccuracy = pH.modelAccuracy ∧
      pC.recenterConstant = pH.recenterConstant :=
    ⟨hpfK.trans hpfH.symm, rfl, rfl, rfl, hpcK.trans hpcH.symm⟩
  have hcoarse : ∀ i b, ((coarse i).static b).hasCanonicalWindow := by
    intro i b
    exact (fine i).hasCanonicalWindow_restrictModelWindow (hwinK i)
      pH.modelRadius_pos hDPair.1 hmPair.1 haccPair.1 hcap b
  obtain ⟨J, A, I, hn, records, hp, hJB, hcontrolJ, hfinal, hpast, hwinJ, hOld, hTail⟩ :=
    finite_history_concatenation_with_cutoff_records_and_raw_prefix H K hcontrolH hcontrolK
      hs hmetric hreach old coarse hstatic hwinH hcoarse
  obtain ⟨IJ, hIJ⟩ := marking_of_prefix IH hp
  have hJT : J.horizon = T := hJB.trans hsum
  have hncJ := hjoin H K J IK c H.eventCount A (fun i => (hcontrolK i).1)
    hp H.time_le_horizon hJB hfinal hncH hncK
  rw [hJT] at hncJ
  refine ⟨J, A, I, hn, records, hp, IJ, hIJ, hJT, hcontrolJ, hncJ,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, hfinal, hpast, hwinJ, hOld, ?_⟩
  intro i
  exact hTail i

theorem exists_common_scaffold_extension_with_raw_prefix :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ), 4 ≤ recenter ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
      (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (pH : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH),
      pH.fixed = fixed → pH.recenterConstant = recenter →
      DifferentialGeometry.Geometry.Neck.transitionEnd < pH.modelRadius + 1 →
      HistoryEventControl H → (∀ i b, ((old i).static b).hasCanonicalWindow) →
    ∀ (εH κH : ℝ), 0 < εH → 0 < κH →
      H.NoncollapsedBefore κH εH H.horizon →
    ∀ T : ℝ, H.horizon < T →
    ∃ εK κK κJ : ℝ, 0 < εK ∧ εK < 1 / 11 ∧ 0 < κK ∧ 0 < κJ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (K : RetainedCoreHistory.{u})
      (IK : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) K.toHistory)
      (p₀ pF : CutoffParameters) (δbound ρbound v : ℝ)
      (fine : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pF),
      K.horizon = T - H.time (Fin.last H.eventCount) ∧
      (InitialIdentification.atZero (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount))).IsPrefixOf IK ∧
      HistoryEventControl K ∧ K.NoncollapsedBefore κK εK K.horizon ∧
      pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      0 < δbound ∧ δbound ≤ δcut ∧ 0 < ρbound ∧ ρbound ≤ ρcut ∧
      p₀.recenterConstant * δbound ≤ 1 / 2 ∧ 0 < v ∧
      K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound fine ∧
      (∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F) ∧
      ∃ (hwin : ∀ i b, ((fine i).static b).hasLinkedCanonicalWindow)
        (_hrecK : RecordHypFar (5 / 4) K fine)
        (hD : pH.modelRadius ≤ pF.modelRadius)
        (hm : pH.modelOrder ≤ pF.modelOrder)
        (hacc : pF.modelAccuracy ≤ pH.modelAccuracy),
        let c := H.time (Fin.last H.eventCount)
        let pC := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
          pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le hacc)
        let coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC :=
          fun i => (fine i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hD hm hacc
        let q := pH.spliceAfter (translateCutoffParameters pC c) H.horizon
        ∃ (J : RetainedCoreHistory.{u})
          (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
          (_I : RawInitialPrefix H J)
          (hn : H.eventCount ≤ J.eventCount)
          (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q)
          (_hp : H.toHistory.IsPrefixOf J.toHistory)
          (IJ : InitialIdentification P g J.toHistory),
          IH.IsPrefixOf IJ ∧ J.horizon = T ∧ HistoryEventControl J ∧
          J.NoncollapsedBefore κJ εH T ∧
          (q.fixed = pH.fixed ∧ q.modelRadius = pH.modelRadius ∧
            q.modelOrder = pH.modelOrder ∧ q.modelAccuracy = pH.modelAccuracy ∧
            q.recenterConstant = pH.recenterConstant) ∧
          (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
            (K.toHistory.stageMetric (Fin.last K.eventCount) t)) ∧
          (∀ t : ℝ, t ≤ H.horizon → q.delta t = pH.delta t ∧
            q.neckRadius t = pH.neckRadius t ∧ q.protectedRadius t = pH.protectedRadius t) ∧
          (∀ i b, ((records i).static b).hasCanonicalWindow) ∧
          (∀ i : Fin H.eventCount,
            HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
            HEq (records (i.castLE hn)).delta (old i).delta ∧
            HEq (records (i.castLE hn)).order (old i).order ∧
            HEq (records (i.castLE hn)).neck (old i).neck ∧
            HEq (records (i.castLE hn)).static (old i).static) ∧
          ∀ i : Fin K.eventCount,
            HEq (records (A.eventIndex i)).nominalRadius (fine i).nominalRadius ∧
            HEq (records (A.eventIndex i)).delta (fine i).delta ∧
            HEq (records (A.eventIndex i)).order (fine i).order ∧
            HEq (records (A.eventIndex i)).neck (fine i).neck ∧
            HEq (records (A.eventIndex i)).static
              (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b)) := by
  obtain ⟨_, _, nativeResult⟩ :=
    exists_common_scaffold_extension_with_raw_prefix_with_distance_scalars.{u}
  obtain ⟨fixed, recenter, nativeProjectionh1⟩ := nativeResult
  refine ⟨fixed, recenter, ?_⟩
  obtain ⟨nativeProjectionfield2, nativeProjectionh3⟩ := nativeProjectionh1
  refine ⟨nativeProjectionfield2.1, ?_⟩
  intro P g H IH pH old nativeProjectionx4 nativeProjectionx5 nativeProjectionx6 nativeProjectionx7
    nativeProjectionx8 εH κH nativeProjectionx9 nativeProjectionx10 nativeProjectionx11 T
    nativeProjectionx12
  have nativeProjectionh13 := @nativeProjectionh3 P g H IH pH old nativeProjectionx4
    nativeProjectionx5 nativeProjectionx6 nativeProjectionx7 nativeProjectionx8 εH κH
    nativeProjectionx9 nativeProjectionx10 nativeProjectionx11 T nativeProjectionx12
  obtain ⟨εK, κK, κJ, nativeProjectionh14⟩ := nativeProjectionh13
  refine ⟨εK, κK, κJ, ?_⟩
  obtain ⟨nativeProjectionfield15, nativeProjectionfield16, nativeProjectionfield17,
    nativeProjectionfield18, nativeProjectionh19⟩ := nativeProjectionh14
  refine ⟨nativeProjectionfield15, nativeProjectionfield16, nativeProjectionfield17,
    nativeProjectionfield18, ?_⟩
  intro δcut ρcut εcut Dcut mcut nativeProjectionx20 nativeProjectionx21 nativeProjectionx22
    nativeProjectionx23
  have nativeProjectionh24 := @nativeProjectionh19 δcut ρcut εcut Dcut mcut nativeProjectionx20
    nativeProjectionx21 nativeProjectionx22 nativeProjectionx23
  obtain ⟨K, IK, p₀, pF, δbound, ρbound, v, fine, nativeProjectionh25⟩ := nativeProjectionh24
  refine ⟨K, IK, p₀, pF, δbound, ρbound, v, fine, ?_⟩
  obtain ⟨nativeProjectionfield26, nativeProjectionfield27, nativeProjectionh28⟩ :=
    nativeProjectionh25
  refine ⟨nativeProjectionfield26, nativeProjectionfield27, ?_⟩
  exact nativeProjectionh28.2

theorem exists_common_scaffold_extension :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ), 4 ≤ recenter ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
      (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (pH : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH),
      pH.fixed = fixed → pH.recenterConstant = recenter →
      DifferentialGeometry.Geometry.Neck.transitionEnd < pH.modelRadius + 1 →
      HistoryEventControl H → (∀ i b, ((old i).static b).hasCanonicalWindow) →
    ∀ (εH κH : ℝ), 0 < εH → 0 < κH →
      H.NoncollapsedBefore κH εH H.horizon →
    ∀ T : ℝ, H.horizon < T →
    ∃ εK κK κJ : ℝ, 0 < εK ∧ εK < 1 / 11 ∧ 0 < κK ∧ 0 < κJ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (K : RetainedCoreHistory.{u})
      (IK : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) K.toHistory)
      (p₀ pF : CutoffParameters) (δbound ρbound v : ℝ)
      (fine : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pF),
      K.horizon = T - H.time (Fin.last H.eventCount) ∧
      (InitialIdentification.atZero (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount))).IsPrefixOf IK ∧
      HistoryEventControl K ∧ K.NoncollapsedBefore κK εK K.horizon ∧
      pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      0 < δbound ∧ δbound ≤ δcut ∧ 0 < ρbound ∧ ρbound ≤ ρcut ∧
      p₀.recenterConstant * δbound ≤ 1 / 2 ∧ 0 < v ∧
      K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound fine ∧
      (∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F) ∧
      ∃ (hwin : ∀ i b, ((fine i).static b).hasLinkedCanonicalWindow)
        (_hrecK : RecordHypFar (5 / 4) K fine)
        (hD : pH.modelRadius ≤ pF.modelRadius)
        (hm : pH.modelOrder ≤ pF.modelOrder)
        (hacc : pF.modelAccuracy ≤ pH.modelAccuracy),
        let c := H.time (Fin.last H.eventCount)
        let pC := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
          pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le hacc)
        let coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC :=
          fun i => (fine i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hD hm hacc
        let q := pH.spliceAfter (translateCutoffParameters pC c) H.horizon
        ∃ (J : RetainedCoreHistory.{u})
          (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
          (hn : H.eventCount ≤ J.eventCount)
          (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q)
          (_hp : H.toHistory.IsPrefixOf J.toHistory)
          (IJ : InitialIdentification P g J.toHistory),
          IH.IsPrefixOf IJ ∧ J.horizon = T ∧ HistoryEventControl J ∧
          J.NoncollapsedBefore κJ εH T ∧
          (q.fixed = pH.fixed ∧ q.modelRadius = pH.modelRadius ∧
            q.modelOrder = pH.modelOrder ∧ q.modelAccuracy = pH.modelAccuracy ∧
            q.recenterConstant = pH.recenterConstant) ∧
          (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
            (K.toHistory.stageMetric (Fin.last K.eventCount) t)) ∧
          (∀ t : ℝ, t ≤ H.horizon → q.delta t = pH.delta t ∧
            q.neckRadius t = pH.neckRadius t ∧ q.protectedRadius t = pH.protectedRadius t) ∧
          (∀ i b, ((records i).static b).hasCanonicalWindow) ∧
          (∀ i : Fin H.eventCount,
            HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
            HEq (records (i.castLE hn)).delta (old i).delta ∧
            HEq (records (i.castLE hn)).order (old i).order ∧
            HEq (records (i.castLE hn)).neck (old i).neck ∧
            HEq (records (i.castLE hn)).static (old i).static) ∧
          ∀ i : Fin K.eventCount,
            HEq (records (A.eventIndex i)).nominalRadius (fine i).nominalRadius ∧
            HEq (records (A.eventIndex i)).delta (fine i).delta ∧
            HEq (records (A.eventIndex i)).order (fine i).order ∧
            HEq (records (A.eventIndex i)).neck (fine i).neck ∧
            HEq (records (A.eventIndex i)).static
              (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b)) := by
  obtain ⟨fixed, recenter, hrecenter, extend⟩ :=
    exists_common_scaffold_extension_with_raw_prefix.{u}
  refine ⟨fixed, recenter, hrecenter, ?_⟩
  intro P g H IH pH old hpfH hpcH hcap hcontrolH hwinH εH κH hεH hκH hncH T hT
  obtain ⟨εK, κK, κJ, hεK, hεK11, hκK, hκJ, make⟩ :=
    extend P g H IH pH old hpfH hpcH hcap hcontrolH hwinH εH κH hεH hκH hncH T hT
  refine ⟨εK, κK, κJ, hεK, hεK11, hκK, hκJ, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨K, IK, p₀, pF, δbound, ρbound, v, fine, hKB, hIK, hcontrolK, hncK,
    hpfK, hpcK, hacc, hD, hm, hδbound, hδ, hρbound, hρ, hrec, hv, hfamily, hdebit,
    hwin, hrecK, hDold, hmold, haccold, hjoined⟩ :=
    make δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  refine ⟨K, IK, p₀, pF, δbound, ρbound, v, fine, hKB, hIK, hcontrolK, hncK,
    hpfK, hpcK, hacc, hD, hm, hδbound, hδ, hρbound, hρ, hrec, hv, hfamily, hdebit,
    hwin, hrecK, hDold, hmold, haccold, ?_⟩
  obtain ⟨J, A, _, hn, records, hp, IJ, hresult⟩ := hjoined
  exact ⟨J, A, hn, records, hp, IJ, hresult⟩

end DifferentialGeometry.RicciFlow.Surgery

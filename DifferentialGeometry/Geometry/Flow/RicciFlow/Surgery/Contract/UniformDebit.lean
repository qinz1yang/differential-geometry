module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.FineCutNeckSupplyStrongLeaf
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFineCutNeckSupplyStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowCapWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialCrossingContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongSpatialCrossingContinuationLeaf
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFineCutNeckSupplyStrong

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem strong_necks_of_cutoff_class (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    Pinching.StrongNecksOfCutoffClass P₀ g₀ :=
  Pinching.strongNecksOfCutoffClass_of_strongSpatialCrossing P₀ g₀
    (Surgery.Topology.strongSpatialCrossingContinuation_holds P₀ g₀)

theorem uniform_debit_surgery_step (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    CanonicalNeighborhood.UniformDebitSurgeryStepStrong P₀ g₀ :=
  uniformDebitSurgeryStepStrong_of_strongNecks_of_fineCutNeckSupplyStrong P₀ g₀
    (Pinching.pinchingThroughSurgery P₀ g₀) (strong_necks_of_cutoff_class P₀ g₀)
    (fineCutNeckSupplyStrong_holds P₀ g₀)

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

open DifferentialGeometry.RicciFlow.Surgery.Contract (exists_horn_cutoff_record_of_fineCutNecks_of_le fineCutNecks_of_le hasCanonicalCutoffRecords_of_le exists_compact_volume_debit_of_incoming_eq)

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def FineCutNeckSupply (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) : Prop :=
  ∃ eta εcone : ℝ, 0 < eta ∧ 0 < εcone ∧
  ∀ (κ C1s C2s qcan a₀ : ℝ) (Ctime Cgrad : ℝ≥0) (ε : ℝ),
    0 < κ → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < a₀ → 0 < ε → ε ≤ εcone →
  ∃ (Rrad ζ₀ δ₀ ρ₀ : ℝ) (m₀ : ℕ), 0 < ζ₀ ∧ 0 < δ₀ ∧ 0 < ρ₀ ∧
  ∀ εc : ℝ, 0 < εc → εc < 1 / 2 →
  ∃ Kfine : ℝ, 1 ≤ Kfine ∧
  ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
    Rrad ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    δbound ≤ δ₀ → ρbound ≤ ρ₀ →
  ∀ H : Surgery.Topology.RetainedCoreHistory.{u}, Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory →
  ∀ hend : H.time (Fin.last H.eventCount) = H.horizon,
    H.hasCanonicalCutoffRecords p₀ δbound ρbound →
    (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) →
    (∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (H.time j.succ)) →
    (∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qcan (H.time j.succ)) →
    H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
  ∀ {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint) (parameters : Surgery.Topology.CutoffParameters)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)),
    G.DerivativeBoundBefore Ctime qcan s → G.GradientBoundBefore Cgrad qcan s →
    G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
    (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
      H.TerminalNoncollapsedBefore hend G hG κ ε t₀) →
  ∀ {εP Λ : ℝ} (P : TerminalCorePresentation
      { stage := H.stage (Fin.last H.eventCount)
        startTime := H.time (Fin.last H.eventCount)
        endTime := s
        startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
        startTime_lt_endTime := G.lt
        slab := G
        terminal := L
        singular := hsing
        parameters := parameters } εP Λ), εP ≤ eta →
  ∀ Qc : ℝ, Kfine * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Qc →
    P.FineCutNecks εc Qc

theorem uniformDebitSurgeryStepStrong_of_fineCutNeckSupply
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (hfine : FineCutNeckSupply P₀ g₀) :
    CanonicalNeighborhood.UniformDebitSurgeryStepStrong P₀ g₀ := by
  cases hfine
  rename_i eta h1
  cases h1
  rename_i εcone h2
  cases h2
  rename_i heta h3
  cases h3
  rename_i hεcone hsupply
  have hhorn := exists_horn_cutoff_record_of_fineCutNecks_of_le P₀ g₀ eta heta
  cases hhorn
  rename_i fixed h1
  cases h1
  rename_i c h2
  cases h2
  rename_i hc h3
  cases h3
  rename_i εP h4
  cases h4
  rename_i εF h5
  cases h5
  rename_i hεP h6
  cases h6
  rename_i hεPη h7
  cases h7
  rename_i hεF h8
  cases h8
  rename_i hεF11 hF
  intro B εbar hB hεbar
  refine ⟨c, by linarith only [hc], ?_⟩
  intro Ctime
  have hε : 0 < min εbar (min εF εcone) := lt_min hεbar (lt_min hεF hεcone)
  have hεεF : min εbar (min εF εcone) ≤ εF := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨min εbar (min εF εcone), hε, hεεF.trans_lt hεF11, min_le_left _ _, ?_⟩
  intro C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap Cgrad κ a₀ _ _ hC1s hC2s hqcan _
    hδmax hρmax hεcap hDcap hκ ha₀
  have hsupply0 := hsupply κ C1s C2s qcan a₀ Ctime Cgrad (min εbar (min εF εcone)) hκ hC1s hC2s
    hqcan ha₀ hε ((min_le_right _ _).trans (min_le_right _ _))
  cases hsupply0
  rename_i Rrad h1
  cases h1
  rename_i ζ₀ h2
  cases h2
  rename_i δ₀ h3
  cases h3
  rename_i ρ₀ h4
  cases h4
  rename_i m₀ h5
  cases h5
  rename_i hζ₀ h6
  cases h6
  rename_i hδ₀ h7
  cases h7
  rename_i hρ₀ hsupply
  have hr0 : ∃ r : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd + (1 / 1000 : ℝ)⁻¹ + 1 < r :=
    ⟨_, lt_add_one _⟩
  cases hr0
  rename_i r hr
  have hDtrace0 : ∃ Dtrace : ℝ, 64 * (r + (1 / 1000 : ℝ)⁻¹) < Dtrace :=
    ⟨_, lt_add_one _⟩
  cases hDtrace0
  rename_i Dtrace hDtrace
  have hF0 := hF Dtrace (max (max Dcap (Dtrace + 1)) Rrad) r (1 / 1000) Ctime
    ((le_max_right _ _).trans (le_max_left _ _)) (by norm_num) le_rfl hr hDtrace
  cases hF0
  rename_i εold h1
  cases h1
  rename_i δold h2
  cases h2
  rename_i hεold h3
  cases h3
  rename_i hδold hF
  have hacc : 0 < min (min εold εcap) ζ₀ := lt_min (lt_min hεold hεcap) hζ₀
  have hδb : 0 < min (min δold δmax) δ₀ := lt_min (lt_min hδold hδmax) hδ₀
  have hF1 := hF (max (max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)) m₀) (min (min εold εcap) ζ₀) hacc
    (min (min δold δmax) δ₀) hδb
  cases hF1
  rename_i δ h1
  cases h1
  rename_i εcut h2
  cases h2
  rename_i _hδpos h3
  cases h3
  rename_i _hδlt1 h4
  cases h4
  rename_i hδη h5
  cases h5
  rename_i hεcut h6
  cases h6
  rename_i _hεcutle hF
  have hεc : 0 < min εcut (1 / 4) := lt_min hεcut (by norm_num)
  have hsupply1 := hsupply (min εcut (1 / 4)) hεc ((min_le_right _ _).trans_lt (by norm_num))
  cases hsupply1
  rename_i Kfine h1
  cases h1
  rename_i hK hsupply
  have hF2 := hF C1s C2s hC2s
  cases hF2
  rename_i C h1
  cases h1
  rename_i Λ h2
  cases h2
  rename_i _hC1 h3
  cases h3
  rename_i _hΛ1 hF
  have hρb : 0 < min (min ρmax 1) ρ₀ := lt_min (lt_min hρmax one_pos) hρ₀
  have hF3 := hF qcan (1 / 2 * min (min ρmax 1) ρ₀) 1 Kfine hqcan (by positivity) one_pos
    (zero_le_one.trans hK)
  cases hF3
  rename_i Q h1
  cases h1
  rename_i v h2
  cases h2
  rename_i _hQpos h3
  cases h3
  rename_i hv h4
  cases h4
  rename_i _hvQ hF
  have hp0 : ∃ p₀ : Surgery.Topology.CutoffParameters,
      p₀.fixed = fixed ∧ p₀.modelRadius = max (max Dcap (Dtrace + 1)) Rrad ∧
      p₀.modelOrder = max (max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)) m₀ ∧
      p₀.modelAccuracy = min (min εold εcap) ζ₀ ∧ p₀.recenterConstant = c ∧
      p₀.delta = (fun _ => 1 / 2) ∧ p₀.neckRadius = (fun _ => min (min ρmax 1) ρ₀) ∧
      p₀.protectedRadius = (fun _ => 1) :=
    ⟨{ delta := fun _ => 1 / 2
       neckRadius := fun _ => min (min ρmax 1) ρ₀
       protectedRadius := fun _ => 1
       delta_pos := fun _ _ => by norm_num
       delta_lt_one := fun _ _ => by norm_num
       neckRadius_pos := fun _ _ => hρb
       protectedRadius_pos := fun _ _ => one_pos
       fixed := fixed
       modelRadius := max (max Dcap (Dtrace + 1)) Rrad
       modelRadius_pos := lt_max_of_lt_left (lt_max_of_lt_left hDcap)
       modelOrder := max (max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)) m₀
       modelAccuracy := min (min εold εcap) ζ₀
       modelAccuracy_pos := hacc
       recenterConstant := c
       recenterConstant_ge_four := hc }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hp0
  rename_i p₀ h1
  cases h1
  rename_i hpf h2
  cases h2
  rename_i hpD h3
  cases h3
  rename_i hpm h4
  cases h4
  rename_i hpa h5
  cases h5
  rename_i hpc h6
  cases h6
  rename_i hpδ h7
  cases h7
  rename_i hpρ hpp
  refine ⟨p₀, min (min δold δmax) δ₀, min (min ρmax 1) ρ₀, v,
    hpa ▸ (min_le_left _ _).trans (min_le_right _ _),
    hpD ▸ (le_max_left _ _).trans (le_max_left _ _),
    hpm ▸ (le_max_left _ _).trans (le_max_left _ _), hδb,
    (min_le_left _ _).trans (min_le_right _ _), hρb,
    (min_le_left _ _).trans (min_le_left _ _), hpc.le, hv, ?_⟩
  intro H initial hend hhor hclass hderH hgradH _ hspatH hHI hncH s G hs hG hsing hderG hgradG _
    hspatG hncG
  have hL0 := G.nonempty_terminalLimitMetric
  cases hL0
  rename_i L
  have hclassF : H.hasCanonicalCutoffRecords p₀ δold (min (min ρmax 1) ρ₀) :=
    hasCanonicalCutoffRecords_of_le ((min_le_left _ _).trans (min_le_left _ _)) le_rfl hclass
  have hspatF : G.SpatiallyCanonicalBefore εF C1s C2s qcan s :=
    G.spatiallyCanonicalBefore_mono_eps hεεF hεF11 hspatG
  have hderEv : H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) :=
    fun j _ y t ht hy => hderH j y t ht hy
  have hs0 : 0 ≤ s := (H.toHistory.time_nonneg _).trans G.lt.le
  obtain ⟨ρ, hρ, hρdata⟩ :=
    hF p₀ hpD (by rw [hpm]; exact (le_max_right _ _).trans (le_max_left _ _))
      (by rw [hpa]; exact (min_le_left _ _).trans (min_le_left _ _)) H
      initial hend (min (min ρmax 1) ρ₀) hclassF s G L hsing p₀ hG hderH hderG
      (by change _ ≤ p₀.delta s * p₀.neckRadius s; rw [hpδ, hpρ])
      (by change _ ≤ p₀.protectedRadius s; rw [hpp]) hspatF
      (fun ρ' hρ' P' hKQ => fineCutNecks_of_le hεc (min_le_left _ _)
        (hsupply p₀ (min (min δold δmax) δ₀) (min (min ρmax 1) ρ₀)
          (by rw [hpD]; exact le_max_right _ _) (by rw [hpm]; exact le_max_right _ _)
          (by rw [hpa]; exact min_le_right _ _) (min_le_right _ _) (min_le_right _ _) H initial
          hend hclass hHI hderEv hgradH hspatH hncH G L hsing (p₀.withNeckRadius ρ' hρ') hG
          (fun y t ht hy => hderG y t ht hy) hgradG hspatG hncG P' hεPη Q hKQ))
  have hρle := hρdata.1
  obtain ⟨P, hPdata⟩ := hρdata.2.2.2.2.2
  have hQ0 := hPdata.2.2.2.2.2
  cases hQ0
  rename_i Qout h1
  cases h1
  rename_i E h2
  cases h2
  rename_i hOld h3
  cases h3
  rename_i K' h4
  cases h4
  rename_i initialK h5
  cases h5
  rename_i i h6
  cases h6
  rename_i parameters h7
  cases h7
  rename_i n h8
  cases h8
  rename_i δO h9
  cases h9
  rename_i kO h10
  cases h10
  rename_i NO h11
  cases h11
  rename_i hδO h12
  cases h12
  rename_i rot h13
  cases h13
  rename_i hmark h14
  cases h14
  rename_i side h15
  cases h15
  rename_i hord h16
  cases h16
  rename_i hδ1 h17
  cases h17
  rename_i Nrec h18
  cases h18
  rename_i eO hStepData
  have hEG := hStepData.2.1
  have hEL := hStepData.2.2.1
  have hbfr := hStepData.2.2.2.1
  have hTail := hStepData.2.2.2.2.2.2.2.2.2.2
  have hi := hTail.1
  have happend := hTail.2.2.2.2.2.2.1
  have hT0 := hTail.2.2.2.2.2.2.2
  cases hT0
  rename_i hpδ' h1
  cases h1
  rename_i _hprot h2
  cases h2
  rename_i hpρ' h3
  cases h3
  rename_i hpf' h4
  cases h4
  rename_i hpc' h5
  cases h5
  rename_i hpm' h6
  cases h6
  rename_i hpD' h7
  cases h7
  rename_i hpa' hRest
  have hrecord := hRest.2.2.2.2.2.2.1
  have hvol := hRest.2.2.2.2.2.2.2.1
  clear hρdata hPdata hStepData hTail hRest
  cases hrecord
  rename_i Record h1
  cases h1
  rename_i _hdA h2
  cases h2
  rename_i _hdB h3
  cases h3
  rename_i _hdC h4
  cases h4
  rename_i _hdD h5
  cases h5
  rename_i hwin h6
  cases h6
  rename_i hstdE h7
  cases h7
  rename_i _hdG _hdH
  cases happend
  rename_i Eappend h1
  cases h1
  rename_i hOldAppend h2
  cases h2
  rename_i hInitial h3
  cases h3
  rename_i hHEq hK
  clear _hprot _hdA _hdB _hdC _hdD _hdG _hdH _hδpos _hδlt1 _hεcutle _hC1 _hΛ1 _hQpos _hvQ
  clear hδO hmark hord hδ1 eO Nrec NO rot side δO kO n initialK hOld P
  have hEE := eq_of_heq hHEq
  subst hEE
  subst hK
  have hi' : i = Fin.last H.eventCount := Fin.ext hi
  subst hi'
  refine ⟨Qout, Eappend.toRetainedCoreEvent hOldAppend, hInitial, parameters, hEG, ?_,
    hpf'.trans hpf.symm, hpD'.trans hpD.symm, hpm'.trans hpm.symm, hpa'.trans hpa.symm,
    hpc'.trans hpc.symm, ⟨Record⟩, hbfr, hstdE, ?_⟩
  · exact H.hasCanonicalCutoffRecords_appendEvent _ (Eappend.toRetainedCoreEvent hOldAppend)
      hInitial hclass Record (hpf'.trans hpf.symm) (hpD'.trans hpD.symm) (hpm'.trans hpm.symm)
      (hpa'.trans hpa.symm) (hpc'.trans hpc.symm) hwin ((congrFun hpδ' s).le.trans hδη)
      ((congrFun hpρ' s).le.trans ((hρle s hs0).trans (congrFun hpρ s).le))
  · exact exists_compact_volume_debit_of_incoming_eq Eappend G L hEG hEL _ hvol

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

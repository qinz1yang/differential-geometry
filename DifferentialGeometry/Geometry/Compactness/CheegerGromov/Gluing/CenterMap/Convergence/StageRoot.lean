module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Convergence.InverseVelocity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.DistanceComparison
public import DifferentialGeometry.Topology.UniformConvergence

@[expose] public section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace Gluing.CenterMap.Convergence

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem HasSupportedCenterMapConvergenceOn.exists_compactRootTube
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
    {Y : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : CheegerGromov.Pointed.SeqMetricComplete (I := I) Y}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chartPair : NormalCoordinates.NormalChartFamily (I := I) Y}
    (hpair : NormalCoordinates.DiagonalInverse.HasDiagPairConvergence (I := I) hcompletePair c
      qStage qInf deltaStage deltaInf e eInf (chart := chartPair))
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    let i0 := AtomWeights.baseIndex inp.decay inp.realizes inp.pack hr
    let mu : E → Fin (inp.pack.A r) → Real := fun z gamma =>
      CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
    let swap : E × E → E × E := fun q => (q.2, q.1)
    ∃ (V V0 : Set (E × E)) (W0 : Set E) (PhiInf : E → E),
      IsOpen V ∧ IsCompact (closure V) ∧
      closure V ⊆ eInf.target ∧
      eInf.symm '' closure V ⊆ Metric.ball (0 : E × E) qInf ∧
      Filter.Eventually
        (fun n : Nat ↦ closure V ⊆ (e n).target ∧
          Set.MapsTo (e n).symm (closure V)
            (Metric.ball (0 : E × E) qInf)) Filter.atTop ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
        (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm ∧
      IsOpen V0 ∧ IsCompact (closure V0) ∧
      (fun z : E ↦ (z, z)) '' C1 alpha ⊆ V0 ∧
      closure V0 ⊆ V ∧ closure V0 ⊆ U alpha ×ˢ U alpha ∧
      Set.EqOn PhiInf id (C1 alpha) ∧
      Nonempty
        (Analysis.CompactRootTube
          ((U alpha ×ˢ Set.univ) ∩ swap ⁻¹' V0)
          W0 (C1 alpha)
          (fun q => CenterOfMass.NormalCoordinates.invVelocitySum eInf (mu q.1)
            (fun _ : Fin (inp.pack.A r) => q.1) q.2)
          PhiInf) := by
  classical
  dsimp only
  obtain ⟨hU, _hC0, hC1, _hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hmuC, hmu⟩ :=
    hdata.weight_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨V, hV, hVcpt, _hdiagV, hVtarget, hVsource, hVstage, hVconv⟩ :=
    hpair.exists_diag_inv hC1 hC1q
  let diag : E → E × E := fun z ↦ (z, z)
  let Kdiag : Set (E × E) := diag '' C1 alpha
  let G : Set (E × E) := V ∩ (U alpha ×ˢ U alpha)
  have hKdiag : IsCompact Kdiag :=
    hC1.image_of_continuousOn
      (continuous_id.prodMk continuous_id).continuousOn
  have hG : IsOpen G := hV.inter (hU.prod hU)
  have hKdiagG : Kdiag ⊆ G := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_hdiagV ⟨z, hz, rfl⟩, hC1U hz, hC1U hz⟩
  obtain ⟨V0, hV0, hdiagV0, hV0G, hV0compact⟩ :=
    exists_open_between_and_isCompact_closure hKdiag hG hKdiagG
  have hV0target : V0 ⊆ eInf.target := by
    intro w hw
    exact hVtarget (subset_closure (hV0G (subset_closure hw)).1)
  obtain ⟨W0, PhiInf, hPhiInf, hroot⟩ :=
    hpair.exists_invVelocity_on hU hC1 hV0 hmuC hmu hC1U hC1q
      hV0target (by simpa only [diag, Kdiag] using hdiagV0)
  refine ⟨V, V0, W0, PhiInf, hV, hVcpt, hVtarget, hVsource,
    hVstage, hVconv, hV0, hV0compact, ?_, ?_, ?_, hPhiInf, ?_⟩
  · simpa only [diag, Kdiag] using hdiagV0
  · exact fun w hw => (hV0G hw).1
  · exact fun w hw => (hV0G hw).2
  · simpa only using hroot

theorem HasSupportedCenterMapConvergence.exists_compactRootTube
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : CheegerGromov.Pointed.SeqMetricComplete (I := I) Y}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hpair : NormalCoordinates.DiagonalInverse.HasDiagPairConvergence (I := I) hcompletePair c
      qStage qInf deltaStage deltaInf e eInf)
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    let i0 := AtomWeights.baseIndex inp.decay inp.realizes inp.pack hr
    let mu : E → Fin (inp.pack.A r) → Real := fun z gamma =>
      CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
    let swap : E × E → E × E := fun q => (q.2, q.1)
    ∃ (V V0 : Set (E × E)) (W0 : Set E) (PhiInf : E → E),
      IsOpen V ∧ IsCompact (closure V) ∧
      closure V ⊆ eInf.target ∧
      eInf.symm '' closure V ⊆ Metric.ball (0 : E × E) qInf ∧
      Filter.Eventually
        (fun n : Nat ↦ closure V ⊆ (e n).target ∧
          Set.MapsTo (e n).symm (closure V)
            (Metric.ball (0 : E × E) qInf)) Filter.atTop ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
        (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm ∧
      IsOpen V0 ∧ IsCompact (closure V0) ∧
      (fun z : E ↦ (z, z)) '' C1 alpha ⊆ V0 ∧
      closure V0 ⊆ V ∧ closure V0 ⊆ U alpha ×ˢ U alpha ∧
      Set.EqOn PhiInf id (C1 alpha) ∧
       Nonempty
         (Analysis.CompactRootTube
          ((U alpha ×ˢ Set.univ) ∩ swap ⁻¹' V0)
          W0 (C1 alpha)
          (fun q => CenterOfMass.NormalCoordinates.invVelocitySum eInf
            (mu q.1)
            (fun _ : Fin (inp.pack.A r) => q.1) q.2)
          PhiInf) := by
  exact
    (hdata.to_on_c2_radius_normal_chart_family inp P L r hr U C0 C1 aInf Jinf Jbarinf).exists_compactRootTube
      inp P L hr phi hphi (NormalCoordinates.c2RadiusNormalChartFamily (I := I) X)
      U C0 C1 aInf Jinf Jbarinf alpha hpair hC1q

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem configuration_pairs_tail
    {ι : Type} [Fintype ι] {S : Set E}
    {points : Nat → E → ι → E}
    (hpts : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts S points (fun z _ => z))
    {K : Set (E × E)} (hK : IsCompact K)
    (hfst : Set.MapsTo (fun q : E × E => q.1) K S)
    {V : Set (E × E)} (hV : IsOpen V)
    (hlim : Set.MapsTo (fun q : E × E => (q.2, q.1)) K V) :
    ∀ᶠ m in atTop, ∀ q ∈ K, ∀ gamma : ι,
      (q.2, points m q.1 gamma) ∈ V := by
  have htu := Analysis.Calculus.MapConvergence.tendstoUniformlyOn_of_cPConvergence
    (hpts (Prod.fst '' K) (hK.image_of_continuousOn continuous_fst.continuousOn)
      (image_subset_iff.mpr hfst) 0)
  exact TendstoUniformlyOn.eventually_graph_mem_of_isCompact htu hK
    (fun q hq => mem_image_of_mem Prod.fst hq) hV hlim

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem configuration_snd_convergence
    {ι : Type} [Fintype ι] {S : Set E} (hS : IsOpen S)
    {configuration : Nat → E → (ι → Real) × (ι → E)}
    {configurationInf : E → (ι → Real) × (ι → E)}
    (hcfgC : ∀ m, ContDiffOn Real (∞ : WithTop ℕ∞) (configuration m) S)
    (hcfgInfC : ContDiffOn Real (∞ : WithTop ℕ∞) configurationInf S)
    (hcfg : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts S configuration configurationInf) :
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts S (fun m z => (configuration m z).2)
      (fun z => (configurationInf z).2) :=
  Analysis.Calculus.MapConvergence.mapCInfConvergence_clm hS
    (ContinuousLinearMap.snd Real (ι → Real) (ι → E))
    hcfg hcfgC hcfgInfC

noncomputable def stageInvVelocitySub
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (n k l : Nat) (q : E × E)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X :=
      NormalCoordinates.c2RadiusNormalChartFamily (I := I) X) : E :=
  CenterOfMass.NormalCoordinates.invVelocitySum (e n)
    (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha k l q.1
      (chart := chart)).1
    (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha k l q.1
      (chart := chart)).2 q.2

noncomputable def stageRootSub
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (PhiInf : E → E) (rho : Real) (n k l : Nat) (z : E)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X :=
      NormalCoordinates.c2RadiusNormalChartFamily (I := I) X) : E := by
  classical
  exact if h : ∃ x : E, dist x (PhiInf z) < rho ∧
        stageInvVelocitySub inp P L hr phi alpha e n k l (z, x)
          (chart := chart) = 0
    then Classical.choose h
    else PhiInf z

theorem stageRootSub_eq
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (PhiInf : E → E) (rho : Real) (n k l : Nat) (z x : E)
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    (hx : dist x (PhiInf z) < rho)
    (hroot : stageInvVelocitySub inp P L hr phi alpha e n k l
      (z, x) (chart := chart) = 0)
    (huniq : ∀ y, dist y (PhiInf z) < rho →
      (stageInvVelocitySub inp P L hr phi alpha e n k l (z, y)
        (chart := chart) = 0 ↔
        y = x)) :
    stageRootSub inp P L hr phi alpha e PhiInf rho n k l z
      (chart := chart) = x := by
  rw [stageRootSub]
  split
  next h =>
    exact (huniq (Classical.choose h) (Classical.choose_spec h).1).mp
      (Classical.choose_spec h).2
  next h => exact False.elim (h ⟨x, hx, hroot⟩)

def HasStageRootCube
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat)
    (C1 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X :=
      NormalCoordinates.c2RadiusNormalChartFamily (I := I) X) : Prop :=
  IsOpen W ∧ IsCompact (closure W) ∧ C1 alpha ⊆ W ∧
  0 < rho ∧ Set.EqOn PhiInf id (C1 alpha) ∧
  (∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
    Tendsto kn atTop atTop → Tendsto ln atTop atTop →
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts W
      (fun m => Phi3 (nn m) (kn m) (ln m)) PhiInf) ∧
  ∃ N : Nat, ∀ n ≥ N, ∀ k ≥ N, ∀ l ≥ N,
    ContDiffOn Real ∞ (Phi3 n k l) W ∧ ∀ z ∈ closure W,
    dist (Phi3 n k l z) (PhiInf z) < rho / 2 ∧
    stageInvVelocitySub inp P L hr phi alpha e n k l
      (z, Phi3 n k l z) (chart := chart) = 0 ∧
    (Analysis.partialFDeriv₂
      (stageInvVelocitySub inp P L hr phi alpha e n k l
        (chart := chart))
      z (Phi3 n k l z)).IsInvertible ∧
    (∀ gamma : Fin (inp.pack.A r),
      (Phi3 n k l z,
        (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha k l z
          (chart := chart)).2 gamma) ∈
          (e n).target) ∧
    ∀ x, dist x (PhiInf z) < rho →
      (stageInvVelocitySub inp P L hr phi alpha e n k l (z, x)
        (chart := chart) = 0 ↔
        x = Phi3 n k l z)

theorem HasSupportedCenterMapConvergenceOn.exists_stage_root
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
    {Y : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : CheegerGromov.Pointed.SeqMetricComplete (I := I) Y}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chartPair : NormalCoordinates.NormalChartFamily (I := I) Y}
    (hpair : NormalCoordinates.DiagonalInverse.HasDiagPairConvergence (I := I) hcompletePair c
      qStage qInf deltaStage deltaInf e eInf (chart := chartPair))
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real),
      IsOpen W ∧ IsCompact (closure W) ∧ C1 alpha ⊆ W ∧
      0 < rho ∧ Set.EqOn PhiInf id (C1 alpha) ∧
      ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
        Tendsto kn atTop atTop → Tendsto ln atTop atTop →
        let F : Nat → E × E → E := fun m q =>
          stageInvVelocitySub inp P L hr phi alpha e
            (nn m) (kn m) (ln m) q (chart := chart)
        ∃ N : Nat, ∃ Phi : Nat → E → E,
          Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts W Phi PhiInf ∧
          (∀ m, ContDiffOn Real ∞ (Phi m) W) ∧
          (∀ m ≥ N, ∀ z ∈ closure W,
            dist (Phi m z) (PhiInf z) < rho / 2 ∧
             F m (z, Phi m z) = 0 ∧
             (Analysis.partialFDeriv₂ (F m) z (Phi m z)).IsInvertible ∧
             ∀ gamma : Fin (inp.pack.A r),
               (Phi m z,
                 (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha
                   (kn m) (ln m) z (chart := chart)).2 gamma) ∈
                     (e (nn m)).target) ∧
          ∀ m ≥ N, ∀ z ∈ closure W, ∀ x,
            dist x (PhiInf z) < rho →
              (F m (z, x) = 0 ↔ x = Phi m z) := by
  classical
  let i0 := AtomWeights.baseIndex inp.decay inp.realizes inp.pack hr
  let mu : E → Fin (inp.pack.A r) → Real := fun z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
  obtain ⟨V, V0, W0, PhiInf, hV, _hVcpt, hVtarget, _hVsource,
      hVstage, hVconv, _hV0, _hV0compact, _hdiagV0, hV0V, _hV0UU,
      hPhiInf, hT⟩ :=
    hdata.exists_compactRootTube inp P L hr phi hphi chart U C0 C1 aInf
      Jinf Jbarinf alpha hpair hC1q
  let swap : E × E → E × E := fun q => (q.2, q.1)
  let D0 : Set (E × E) :=
    ((U alpha ×ˢ Set.univ) ∩ swap ⁻¹' V0)
  let FInf : E × E → E := fun q =>
    CenterOfMass.NormalCoordinates.invVelocitySum eInf (mu q.1)
      (fun _ : Fin (inp.pack.A r) => q.1) q.2
  obtain ⟨T⟩ : Nonempty
      (Analysis.CompactRootTube D0 W0 (C1 alpha) FInf PhiInf) := by
    simpa only [D0, swap, FInf, mu, i0] using hT
  obtain ⟨D, T', hDcpt, hDD0, _hTW, _hTrho⟩ :=
    T.exists_domain_buffer
  refine ⟨T'.parameterDomain, PhiInf, T'.rho, T'.isOpen_parameterDomain,
    T'.isCompact_closure_parameterDomain, T'.K_subset_parameterDomain, T'.rho_pos, hPhiInf, ?_⟩
  intro nn kn ln hnn hkn hln
  obtain ⟨hU, _hC0, _hC1, _hC01, _hC1U⟩ :=
    hdata.core_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  have hcfgData := hdata.configurationSub_contDiffOn_and_converges inp P L hr phi hphi chart U C0 C1
    aInf Jinf Jbarinf kn ln hkn hln alpha
  dsimp only at hcfgData
  obtain ⟨hcfgC, hcfgInfC, hcfg⟩ := hcfgData
  have hpts : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts (U alpha)
      (fun m z => (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha
        (kn m) (ln m) z (chart := chart)).2)
      (fun z => fun _ : Fin (inp.pack.A r) => z) := by
    simpa only using configuration_snd_convergence hU hcfgC hcfgInfC hcfg
  have hDfstC : Set.MapsTo (fun q : E × E => q.1) (closure D) (U alpha) := by
    intro q hq
    exact (hDD0 hq).1.1
  have hlimPairs : Set.MapsTo (fun q : E × E => (q.2, q.1))
      (closure D) V := by
    intro q hq
    exact hV0V (subset_closure (hDD0 hq).2)
  have hmapC := configuration_pairs_tail hpts hDcpt hDfstC hV hlimPairs
  have hmap : ∀ᶠ m in atTop, ∀ q, q ∈ D →
      ∀ gamma : Fin (inp.pack.A r),
        (q.2, (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha
          (kn m) (ln m) q.1 (chart := chart)).2 gamma) ∈ V := by
    filter_upwards [hmapC] with m hm
    intro q hq gamma
    exact hm q (subset_closure hq) gamma
  have hDfst : Set.MapsTo (fun q : E × E => q.1) D (U alpha) :=
    fun q hq => hDfstC (subset_closure hq)
  have hmapInf : ∀ q, q ∈ D → (q.2, q.1) ∈ V :=
    fun q hq => hlimPairs (subset_closure hq)
  have hVstageN := hnn.eventually hVstage
  have hnormal : ∀ n, NormalCoordinates.Phase.IsNormalDiag (I := I) (Y.obj n)
      (hcompletePair.complete n) (c n)
        qStage deltaStage (e n) (c := chartPair n (c n)) := by
    exact hpair.2.2.2.2.2.1
  have heC : ∀ᶠ m in atTop, ContDiffOn Real ∞
      ((e (nn m)).symm : E × E → E × E) V := by
    filter_upwards [hVstageN] with m hm
    exact (hnormal (nn m)).2.2.2.2.1.mono fun z hz =>
      hm.1 (subset_closure hz)
  have heInfC : ContDiffOn Real ∞
      (eInf.symm : E × E → E × E) V :=
    (hpair.2.2.2.2.2.2.2.2.2.2.1).mono fun z hz =>
      hVtarget (subset_closure hz)
  have hFconv : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts D
      (fun m => stageInvVelocitySub inp P L hr phi alpha e
        (nn m) (kn m) (ln m) (chart := chart)) FInf := by
    simpa only [stageInvVelocitySub, FInf] using
      invVelocitySub_convergence_on inp P L hr phi alpha kn ln
        (chart := chart)
        hU mu hcfgC hcfgInfC hcfg (fun m => e (nn m)) eInf hV heC
        heInfC (hVconv.comp_tendsto_atTop hnn) T'.isOpen_domain
        hDfst hmap hmapInf
  have hFcd : ∀ᶠ m in atTop, ContDiffOn Real ∞
      (stageInvVelocitySub inp P L hr phi alpha e
        (nn m) (kn m) (ln m) (chart := chart)) D := by
    filter_upwards [heC, hmap] with m hem hmm
    have hcfgD : ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun q : E × E => CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha
          (kn m) (ln m) q.1 (chart := chart)) D :=
      (hcfgC m).comp contDiff_fst.contDiffOn hDfst
    simpa only [stageInvVelocitySub] using
      CenterOfMass.NormalCoordinates.invVelocitySum_contDiff hem hcfgD.fst hcfgD.snd
        contDiff_snd.contDiffOn hmm
  obtain ⟨Nroot, Phi, hPhi, hPhiC, hspec, huniq⟩ :=
    T'.exists_cInf_tail hFcd hFconv
  obtain ⟨Nmap, hNmap⟩ := eventually_atTop.mp hmap
  obtain ⟨Nstage, hNstage⟩ := eventually_atTop.mp hVstageN
  let N := max Nroot (max Nmap Nstage)
  refine ⟨N, Phi, hPhi, hPhiC, ?_, ?_⟩
  · intro m hm z hz
    have hmRoot : Nroot ≤ m :=
      (Nat.le_max_left Nroot (max Nmap Nstage)).trans hm
    have hmMap : Nmap ≤ m :=
      (Nat.le_max_left Nmap Nstage).trans
        ((Nat.le_max_right Nroot (max Nmap Nstage)).trans hm)
    have hmStage : Nstage ≤ m :=
      (Nat.le_max_right Nmap Nstage).trans
        ((Nat.le_max_right Nroot (max Nmap Nstage)).trans hm)
    have hs := hspec m hmRoot z hz
    refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
    intro gamma
    have hrootD : (z, Phi m z) ∈ D := by
      apply T'.tube_subset z hz
      rw [Metric.mem_closedBall]
      exact hs.1.le.trans (by linarith [T'.rho_pos])
    have hpairV := hNmap m hmMap (z, Phi m z) hrootD gamma
    exact (hNstage m hmStage).1 (subset_closure hpairV)
  · intro m hm z hz x hx
    have hmRoot : Nroot ≤ m :=
      (Nat.le_max_left Nroot (max Nmap Nstage)).trans hm
    exact huniq m hmRoot z hz x hx

theorem HasSupportedCenterMapConvergence.exists_stage_root
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : CheegerGromov.Pointed.SeqMetricComplete (I := I) Y}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hpair : NormalCoordinates.DiagonalInverse.HasDiagPairConvergence (I := I) hcompletePair c
      qStage qInf deltaStage deltaInf e eInf)
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real),
      IsOpen W ∧ IsCompact (closure W) ∧ C1 alpha ⊆ W ∧
      0 < rho ∧ Set.EqOn PhiInf id (C1 alpha) ∧
      ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
        Tendsto kn atTop atTop → Tendsto ln atTop atTop →
        let F : Nat → E × E → E := fun m q =>
          stageInvVelocitySub inp P L hr phi alpha e
            (nn m) (kn m) (ln m) q
        ∃ N : Nat, ∃ Phi : Nat → E → E,
          Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts W Phi PhiInf ∧
          (∀ m, ContDiffOn Real ∞ (Phi m) W) ∧
          (∀ m ≥ N, ∀ z ∈ closure W,
            dist (Phi m z) (PhiInf z) < rho / 2 ∧
             F m (z, Phi m z) = 0 ∧
             (Analysis.partialFDeriv₂ (F m) z (Phi m z)).IsInvertible ∧
             ∀ gamma : Fin (inp.pack.A r),
               (Phi m z,
                 (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha
                   (kn m) (ln m) z).2 gamma) ∈ (e (nn m)).target) ∧
          ∀ m ≥ N, ∀ z ∈ closure W, ∀ x,
            dist x (PhiInf z) < rho →
              (F m (z, x) = 0 ↔ x = Phi m z) := by
  exact
    (hdata.to_on_c2_radius_normal_chart_family inp P L r hr U C0 C1 aInf Jinf Jbarinf).exists_stage_root
      inp P L hr phi hphi (NormalCoordinates.c2RadiusNormalChartFamily (I := I) X)
      U C0 C1 aInf Jinf Jbarinf alpha hpair hC1q

theorem HasSupportedCenterMapConvergenceOn.exists_stage_cube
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
    {Y : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : CheegerGromov.Pointed.SeqMetricComplete (I := I) Y}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chartPair : NormalCoordinates.NormalChartFamily (I := I) Y}
    (hpair : NormalCoordinates.DiagonalInverse.HasDiagPairConvergence (I := I) hcompletePair c
      qStage qInf deltaStage deltaInf e eInf (chart := chartPair))
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real)
        (Phi3 : Nat → Nat → Nat → E → E),
      HasStageRootCube inp P L hr phi C1 alpha e
        W PhiInf rho Phi3 (chart := chart) := by
  classical
  obtain ⟨W, PhiInf, rho, hW, hWcpt, hC1W, hrho, hPhiInf, hseq⟩ :=
    hdata.exists_stage_root inp P L hr phi hphi chart U C0 C1 aInf
      Jinf Jbarinf alpha hpair hC1q
  let Phi3 : Nat → Nat → Nat → E → E := fun n k l =>
    stageRootSub inp P L hr phi alpha e PhiInf rho n k l
      (chart := chart)
  have htriple : ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
      Tendsto kn atTop atTop → Tendsto ln atTop atTop →
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts W
        (fun m => Phi3 (nn m) (kn m) (ln m)) PhiInf := by
    intro nn kn ln hnn hkn hln
    obtain ⟨N, Phi, hPhi, _hPhiC, hspec, huniq⟩ :=
      hseq nn kn ln hnn hkn hln
    apply hPhi.congr_eventually hW
    · filter_upwards [eventually_ge_atTop N] with m hm
      intro z hz
      have hs := hspec m hm z (subset_closure hz)
      dsimp only [Phi3]
      exact stageRootSub_eq inp P L hr phi alpha e PhiInf rho
        (nn m) (kn m) (ln m) z (Phi m z)
        (by linarith [hs.1, hrho]) hs.2.1
        (huniq m hm z (subset_closure hz)) (chart := chart)
    · intro z hz
      rfl
  let Q : Nat → Nat → Nat → Prop := fun n k l =>
    ContDiffOn Real ∞ (Phi3 n k l) W ∧ ∀ z ∈ closure W,
      dist (Phi3 n k l z) (PhiInf z) < rho / 2 ∧
      stageInvVelocitySub inp P L hr phi alpha e n k l
        (z, Phi3 n k l z) (chart := chart) = 0 ∧
      (Analysis.partialFDeriv₂
        (stageInvVelocitySub inp P L hr phi alpha e n k l
          (chart := chart))
        z (Phi3 n k l z)).IsInvertible ∧
      (∀ gamma : Fin (inp.pack.A r),
        (Phi3 n k l z,
          (CenterMap.Construction.stageConfigurationSub inp P L hr phi alpha k l z
            (chart := chart)).2 gamma) ∈
            (e n).target) ∧
      ∀ x, dist x (PhiInf z) < rho →
        (stageInvVelocitySub inp P L hr phi alpha e n k l (z, x)
            (chart := chart) = 0 ↔
          x = Phi3 n k l z)
  have hQ : ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
      Tendsto kn atTop atTop → Tendsto ln atTop atTop →
      ∀ᶠ m in atTop, Q (nn m) (kn m) (ln m) := by
    intro nn kn ln hnn hkn hln
    obtain ⟨N, Phi, _hPhi, hPhiC, hspec, huniq⟩ :=
      hseq nn kn ln hnn hkn hln
    filter_upwards [eventually_ge_atTop N] with m hm
    have heq : Set.EqOn (Phi3 (nn m) (kn m) (ln m)) (Phi m)
        (closure W) := by
      intro z hz
      have hs := hspec m hm z hz
      dsimp only [Phi3]
      exact stageRootSub_eq inp P L hr phi alpha e PhiInf rho
        (nn m) (kn m) (ln m) z (Phi m z)
        (by linarith [hs.1, hrho]) hs.2.1
        (huniq m hm z hz) (chart := chart)
    refine ⟨ContDiffOn.congr (hPhiC m) (heq.mono subset_closure), ?_⟩
    intro z hz
    have hs := hspec m hm z hz
    have heqz : Phi3 (nn m) (kn m) (ln m) z = Phi m z :=
      heq hz
    rw [heqz]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, huniq m hm z hz⟩
  obtain ⟨N, hN⟩ := Analysis.Calculus.MapConvergence.exists_three_tail hQ
  refine ⟨W, PhiInf, rho, Phi3, ?_⟩
  exact ⟨hW, hWcpt, hC1W, hrho, hPhiInf, htriple, N, hN⟩

theorem HasSupportedCenterMapConvergence.exists_stage_cube
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : CheegerGromov.Pointed.SeqMetricComplete (I := I) Y}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hpair : NormalCoordinates.DiagonalInverse.HasDiagPairConvergence (I := I) hcompletePair c
      qStage qInf deltaStage deltaInf e eInf)
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real)
        (Phi3 : Nat → Nat → Nat → E → E),
      HasStageRootCube inp P L hr phi C1 alpha e
        W PhiInf rho Phi3 := by
  exact
    (hdata.to_on_c2_radius_normal_chart_family inp P L r hr U C0 C1 aInf Jinf Jbarinf).exists_stage_cube
      inp P L hr phi hphi (NormalCoordinates.c2RadiusNormalChartFamily (I := I) X)
      U C0 C1 aInf Jinf Jbarinf alpha hpair hC1q

theorem HasStageRootCube.map_tail
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat)
    (C1 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    (hroot : HasStageRootCube inp P L hr phi C1 alpha e
      W PhiInf rho Phi3 (chart := chart))
    {K : Set E} (hK : IsCompact K) (hKC1 : K ⊆ interior (C1 alpha))
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ n ≥ N, ∀ k ≥ N, ∀ l ≥ N,
      ∀ j ≤ p, ∀ z ∈ K,
        Analysis.Calculus.MapConvergence.mapDerivNorm j (Phi3 n k l) id z ≤ eps := by
  rcases hroot with
    ⟨hW, _hWcpt, hC1W, _hrho, hPhiInf, htriple, _hrootTail⟩
  have hconvId : ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
      Tendsto kn atTop atTop → Tendsto ln atTop atTop →
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts (interior (C1 alpha))
        (fun m => Phi3 (nn m) (kn m) (ln m)) id := by
    intro nn kn ln hnn hkn hln
    have hconvW := htriple nn kn ln hnn hkn hln
    have hconvC1 : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts (interior (C1 alpha))
        (fun m => Phi3 (nn m) (kn m) (ln m)) PhiInf :=
      fun K' hK' hK'C1 q =>
        hconvW K' hK'
          (hK'C1.trans (interior_subset.trans hC1W)) q
    apply hconvC1.congr isOpen_interior
    · intro m z hz
      rfl
    · exact (hPhiInf.mono interior_subset).symm
  exact Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts.three_tail hconvId hK hKC1 p eps heps

theorem HasStageRootCube.at_tail
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat)
    (C1 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    (hroot : HasStageRootCube inp P L hr phi C1 alpha e
      W PhiInf rho Phi3 (chart := chart))
    {K : Set E} (hK : IsCompact K) (hKC1 : K ⊆ interior (C1 alpha))
    (Psi : Nat → Nat → E → E) (S : Nat → E → Prop)
    (hEq : ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ K, S k z →
      Psi k l =ᶠ[nhds z] Phi3 l k l)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ K, S k z →
      ContDiffAt Real ∞ (Psi k l) z ∧
      ∀ j ≤ p, Analysis.Calculus.MapConvergence.mapDerivNorm j (Psi k l) id z ≤ eps := by
  obtain ⟨Nmap, hmap⟩ := hroot.map_tail inp P L hr phi C1 alpha e
    W PhiInf rho Phi3 hK hKC1 p eps heps
  obtain ⟨Neq, hEqTail⟩ := hEq
  rcases hroot with
    ⟨hW, _hWcpt, hC1W, _hrho, _hPhiInf, _htriple, Nroot, hrootTail⟩
  refine ⟨max Neq (max Nmap Nroot), ?_⟩
  intro k hk l hl z hz hSz
  have hkEq : Neq ≤ k := by omega
  have hlEq : Neq ≤ l := by omega
  have hkMap : Nmap ≤ k := by omega
  have hlMap : Nmap ≤ l := by omega
  have hkRoot : Nroot ≤ k := by omega
  have hlRoot : Nroot ≤ l := by omega
  have hzW : z ∈ W :=
    hC1W (interior_subset (hKC1 hz))
  have hPhiAt : ContDiffAt Real ∞ (Phi3 l k l) z :=
    ((hrootTail l hlRoot k hkRoot l hlRoot).1).contDiffAt
      (hW.mem_nhds hzW)
  have hlocal := hEqTail k hkEq l hlEq z hz hSz
  refine ⟨hPhiAt.congr_of_eventuallyEq hlocal, ?_⟩
  intro j hj
  have hsub : (fun y => Psi k l y - id y) =ᶠ[nhds z]
      (fun y => Phi3 l k l y - id y) := by
    filter_upwards [hlocal] with y hy
    rw [hy]
  calc
    Analysis.Calculus.MapConvergence.mapDerivNorm j (Psi k l) id z =
        Analysis.Calculus.MapConvergence.mapDerivNorm j (Phi3 l k l) id z := by
      simp only [Analysis.Calculus.MapConvergence.mapDerivNorm]
      rw [(Filter.EventuallyEq.iteratedFDeriv Real hsub j).eq_of_nhds]
    _ ≤ eps := hmap l hlMap k hkMap l hlMap j hj z hz

theorem HasStageRootCube.symm_dist_tail
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : HasStageRootCube inp P L hr phi C1 alpha e
      W PhiInf rho Phi3)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ n ≥ N, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      let Lphi := L.subseq hphi
      let Y := X.obj (Lphi.φ n)
      let c := seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : MetricSpace Y.M := (P (Lphi.φ n)).ms
      dist
          ((DifferentialGeometry.Geometry.Comparison.NormalCoordinates.normalChartAt
            (I := I) Y.metric c).symm (Phi3 n k l z))
          ((DifferentialGeometry.Geometry.Comparison.NormalCoordinates.normalChartAt
            (I := I) Y.metric c).symm z) < eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨eta, heta, hetaSub⟩ :=
    hC0.exists_cthickening_subset_open isOpen_interior hC01
  let delta : Real := min eta (eps / 4)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min heta (by positivity)
  obtain ⟨N, hN⟩ := hroot.map_tail inp P L hr phi C1 alpha e
    W PhiInf rho Phi3 hC0 hC01 0 delta hdelta
  refine ⟨N, ?_⟩
  intro n hn k hk l hl z hz
  dsimp only
  let Lphi := L.subseq hphi
  let Y := X.obj (Lphi.φ n)
  let c := seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (Lphi.φ n)).ms
  have hcoord : dist (Phi3 n k l z) z ≤ delta := by
    simpa only [Analysis.Calculus.MapConvergence.mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm] using
      hN n hn k hk l hl 0 le_rfl z hz
  have hdeltaEta : delta ≤ eta := min_le_left _ _
  have hdeltaEps : delta ≤ eps / 4 := min_le_right _ _
  have hseg : segment Real (Phi3 n k l z) z ⊆ U alpha := by
    refine (segment_subset_closedBall_right _ _).trans ?_
    refine (_root_.Metric.closedBall_subset_closedBall (hcoord.trans hdeltaEta)).trans ?_
    exact (Metric.closedBall_subset_cthickening hz eta).trans
      (hetaSub.trans (interior_subset.trans hC1U))
  obtain ⟨hRad, hExp, _hMaps⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf n alpha
  have hEquiv : NormalCoordinates.Metric.NormalCoordMetricEquivOn (I := I) Y c (U alpha) := by
    intro w hw v
    exact inp.normalBounds.metric_equiv (Lphi.φ n) c w (hRad hw) v
  have hUtgt : U alpha ⊆
      (DifferentialGeometry.Geometry.Comparison.NormalCoordinates.normalChartAt
        (I := I) Y.metric c).target := by
    intro w hw
    have hwBall := hExp hw
    have hwBall' : w ∈ Metric.ball (0 : E)
        (Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric c) := by
      with_unfolding_all
        exact hwBall
    have hwNorm : ‖w‖ < Exponential.GaussLemma.expMapC2Radius
        (I := I) Y.metric c := by
      simpa only [Metric.mem_ball, dist_zero_right] using hwBall'
    exact Exponential.GaussLemma.ball_subset_normalChartAt_target
      (I := I) Y.metric c hwNorm
  have hman := NormalCoordinates.Metric.NormalCoordMetricEquivOn.symm_dist_le
    (I := I) Y (P (Lphi.φ n)) hEquiv hUtgt hseg
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hscaled : Real.sqrt 2 * dist (Phi3 n k l z) z < eps := by
    calc
      Real.sqrt 2 * dist (Phi3 n k l z) z
          ≤ Real.sqrt 2 * delta :=
        mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg 2)
      _ ≤ 2 * delta := mul_le_mul_of_nonneg_right hsqrt hdelta.le
      _ ≤ 2 * (eps / 4) := mul_le_mul_of_nonneg_left hdeltaEps (by norm_num)
      _ < eps := by linarith
  exact hman.trans_lt hscaled

theorem HasSupportedCenterMapConvergence.points_dist_tail
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      ∀ gamma : Fin (inp.pack.A r),
        let Lphi := L.subseq hphi
        let Y := X.obj (Lphi.φ l)
        let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space Y.M := Y.t2
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (Lphi.φ l)).ms
        dist
            ((DifferentialGeometry.Geometry.Comparison.NormalCoordinates.normalChartAt
              (I := I) Y.metric c).symm z)
            ((DifferentialGeometry.Geometry.Comparison.NormalCoordinates.normalChartAt
              (I := I) Y.metric c).symm
                (CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma)) < eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨eta, heta, hetaSub⟩ :=
    hC0.exists_cthickening_subset_open isOpen_interior hC01
  let delta : Real := min eta (eps / 4)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min heta (by positivity)
  let PhiPoints : Nat → Nat → Nat → E → (Fin (inp.pack.A r) → E) :=
    fun _ k l z => CenterMap.Construction.stagePointsSub inp P L phi alpha k l z
  have hconv3 : ∀ an kn ln : Nat → Nat,
      Tendsto an atTop atTop → Tendsto kn atTop atTop →
        Tendsto ln atTop atTop →
          Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts (U alpha)
            (fun m => PhiPoints (an m) (kn m) (ln m))
            (fun z _ => z) := by
    intro _an kn ln _han hkn hln
    exact hdata.pointsSub_convergence inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
      kn ln hkn hln alpha
  obtain ⟨N, hN⟩ := Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts.three_tail hconv3 hC0
    (hC01.trans (interior_subset.trans hC1U)) 0 delta hdelta
  refine ⟨N, ?_⟩
  intro k hk l hl z hz gamma
  dsimp only
  let Lphi := L.subseq hphi
  let Y := X.obj (Lphi.φ l)
  let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (Lphi.φ l)).ms
  have htuple := hN N le_rfl k hk l hl 0 le_rfl z hz
  simp only [PhiPoints, Analysis.Calculus.MapConvergence.mapDerivNorm, norm_iteratedFDeriv_zero] at htuple
  let gamma' : Fin (inp.toSeedWithDivisor.pack.A r) := by
    with_unfolding_all
      exact gamma
  let diff : Fin (inp.toSeedWithDivisor.pack.A r) → E := fun gamma =>
    CenterMap.Construction.stagePointsSub inp.toSeedWithDivisor P L phi alpha k l z gamma - z
  have hdiff : diff =
      (fun gamma : Fin (inp.toSeedWithDivisor.pack.A r) =>
        CenterMap.Construction.stagePointsSub inp.toSeedWithDivisor P L phi alpha k l z gamma) -
        fun _ => z := by
    funext i
    rfl
  have htupleDiff : ‖diff‖ ≤ delta := by
    rw [hdiff]
    exact htuple
  have hcomp' : ‖diff gamma'‖ ≤ delta :=
    (norm_le_pi_norm diff gamma').trans htupleDiff
  have hcomp :
      ‖CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma - z‖ ≤ delta := by
    with_unfolding_all
      simpa only [diff, gamma'] using hcomp'
  have hcoord :
      dist z (CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma) ≤ delta := by
    simpa only [dist_eq_norm, norm_sub_rev] using hcomp
  have hdeltaEta : delta ≤ eta := min_le_left _ _
  have hdeltaEps : delta ≤ eps / 4 := min_le_right _ _
  have hseg : segment Real z
      (CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma) ⊆ U alpha := by
    refine (segment_subset_closedBall_left _ _).trans ?_
    refine (_root_.Metric.closedBall_subset_closedBall (hcoord.trans hdeltaEta)).trans ?_
    exact (Metric.closedBall_subset_cthickening hz eta).trans
      (hetaSub.trans (interior_subset.trans hC1U))
  obtain ⟨hRad, hExp, _hMaps⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf l alpha
  have hEquiv : NormalCoordinates.Metric.NormalCoordMetricEquivOn (I := I) Y c (U alpha) := by
    intro w hw v
    exact inp.normalBounds.metric_equiv (Lphi.φ l) c w (hRad hw) v
  have hUtgt : U alpha ⊆
      (DifferentialGeometry.Geometry.Comparison.NormalCoordinates.normalChartAt
        (I := I) Y.metric c).target := by
    intro w hw
    have hwBall := hExp hw
    have hwBall' : w ∈ Metric.ball (0 : E)
        (Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric c) := by
      with_unfolding_all
        exact hwBall
    have hwNorm : ‖w‖ < Exponential.GaussLemma.expMapC2Radius
        (I := I) Y.metric c := by
      simpa only [Metric.mem_ball, dist_zero_right] using hwBall'
    exact Exponential.GaussLemma.ball_subset_normalChartAt_target
      (I := I) Y.metric c hwNorm
  have hman := NormalCoordinates.Metric.NormalCoordMetricEquivOn.symm_dist_le
    (I := I) Y (P (Lphi.φ l)) hEquiv hUtgt hseg
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hscaled : Real.sqrt 2 *
      dist z (CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma) < eps := by
    calc
      Real.sqrt 2 * dist z
          (CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma)
          ≤ Real.sqrt 2 * delta :=
        mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg 2)
      _ ≤ 2 * delta := mul_le_mul_of_nonneg_right hsqrt hdelta.le
      _ ≤ 2 * (eps / 4) := mul_le_mul_of_nonneg_left hdeltaEps (by norm_num)
      _ < eps := by linarith
  exact hman.trans_lt hscaled
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData.points_dist_tail
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      ∀ gamma : Fin (inp.pack.A r),
        let Lphi := L.subseq hphi
        let Y := X.obj (Lphi.φ l)
        let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (Lphi.φ l)).ms
        dist ((d.chart (Lphi.φ l) c).hom z)
          ((d.chart (Lphi.φ l) c).hom
            (CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma
              (chart := d.chart))) < eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨eta, heta, hetaSub⟩ :=
    hC0.exists_cthickening_subset_open isOpen_interior hC01
  let delta : Real := min eta (eps / 2)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min heta (by positivity)
  obtain ⟨N, hpts⟩ := hdata.points_coord_tail inp P L hr phi hphi d.chart
    U C0 C1 aInf Jinf Jbarinf alpha delta hdelta
  refine ⟨N, ?_⟩
  intro k hk l hl z hz gamma
  dsimp only
  let Lphi := L.subseq hphi
  let Y := X.obj (Lphi.φ l)
  let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (Lphi.φ l)).ms
  let target :=
    CenterMap.Construction.stagePointsSub inp P L phi alpha k l z gamma (chart := d.chart)
  have hcoord : dist z target < delta := by
    simpa only [target] using hpts k hk l hl z hz gamma
  have hdeltaEta : delta ≤ eta := min_le_left _ _
  have hseg : segment Real z target ⊆ U alpha := by
    refine (segment_subset_closedBall_left _ _).trans ?_
    refine (_root_.Metric.closedBall_subset_closedBall
      (hcoord.le.trans hdeltaEta)).trans ?_
    exact (Metric.closedBall_subset_cthickening hz eta).trans
      (hetaSub.trans (interior_subset.trans hC1U))
  obtain ⟨hRad, _hMaps⟩ :=
    hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf l alpha
  have hEquiv :=
    d.metric_equiv (Lphi.φ l) c
  have hEquivU : (d.chart (Lphi.φ l) c).MetricEquivOn Y.metric (U alpha) := by
    intro w hw
    exact hEquiv w (hRad hw)
  have hUsrc : U alpha ⊆ (d.chart (Lphi.φ l) c).hom.source := by
    intro w hw
    exact (d.chart (Lphi.φ l) c).ball_subset (hRad hw)
  have hman :=
    CheegerGromov.NormalCoordinates.hom_dist_le
      (J := I) Y (P (Lphi.φ l)) (d.chart (Lphi.φ l) c)
        hEquivU hUsrc hseg
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hscaled : Real.sqrt 2 * dist z target < eps := by
    calc
      Real.sqrt 2 * dist z target ≤ 2 * dist z target :=
        mul_le_mul_of_nonneg_right hsqrt dist_nonneg
      _ < 2 * delta := mul_lt_mul_of_pos_left hcoord (by norm_num)
      _ ≤ 2 * (eps / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right eta (eps / 2)) (by norm_num)
      _ = eps := by ring
  simpa only [target] using hman.trans_lt hscaled

end Gluing.CenterMap.Convergence
end DifferentialGeometry.Geometry.Compactness.CheegerGromov

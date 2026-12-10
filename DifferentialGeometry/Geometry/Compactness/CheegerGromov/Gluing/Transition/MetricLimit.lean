module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.Convergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition.Overlap

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Transition


open Filter _root_.Topology
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem exists_joint_normal_metric_transition_limit
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X)
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (pb : hd.PackingBound D) (r rho : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hovlJ : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalCoordinates.Transition.NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta k)
        (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) U)
    (hUmetric : ∀ᶠ k in Filter.atTop,
      U ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (beta k)))
    (hUexp : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k)))
    (hmapsJ : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U
        ((fun v : E => expMap (I := I) (X.obj (L.φ k)).metric
          (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))
          (show TangentSpace I (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) from v)) ''
            Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k)
          (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)))) :
    ∃ (psi : Nat → Nat)
        (gInf : E → (CenterMap.LiveSlot L pb r → (E →L[Real] E →L[Real] Real)))
        (Jinf : CenterMap.LiveSlot L pb r → E → E),
      StrictMono psi ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts Set.univ
        (fun k _ gamma => NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0) gInf ∧
      ∀ gamma : CenterMap.LiveSlot L pb r,
        ContDiffOn Real (∞ : WithTop ℕ∞) (Jinf gamma) U ∧
        Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
          (fun k => NormalCoordinates.Metric.normalTransition (I := I) (X.obj (L.φ (psi k)))
            (beta (psi k)) (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat)))
          (Jinf gamma) ∧
        (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
          (NormalCoordinates.Metric.normalTransition (I := I) (X.obj (L.φ (psi k)))
            (beta (psi k)) (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat))) U) ∧
        (∀ k, NormalCoordinates.Transition.NormalOverlapOn (I := I) (X.obj (L.φ (psi k)))
          (beta (psi k)) (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat)) U) ∧
        (∀ k, Covering.GoodCovering.Sequence.seqCenter hd D P (L.φ (psi k)) (gamma.1 : Nat) =
          some (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat))) := by
  classical
  obtain ⟨psi1, gInf, hpsi1, hginf, hg⟩ :=
    AtomWeights.existsLiveMetric0 (I := I) metricInput P L pb r
  have htail : ∀ᶠ k in Filter.atTop, ∀ gamma : CenterMap.LiveSlot L pb r,
      NormalCoordinates.Transition.NormalOverlapOn (I := I) (X.obj (L.φ (psi1 k))) (beta (psi1 k))
          (CenterMap.seqCenterD hd P L (psi1 k) (gamma.1 : Nat)) U ∧
        U ⊆ Metric.ball (0 : E)
          (metricInput.radius (L.φ (psi1 k)) (beta (psi1 k))) ∧
        (letI : TopologicalSpace (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).topology
         letI : ChartedSpace H (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).charted
         letI : IsManifold I ∞ (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).smooth
         letI : T2Space (TangentBundle I (X.obj (L.φ (psi1 k))).M) :=
            (X.obj (L.φ (psi1 k))).t2TangentBundle
         U ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I)
            (X.obj (L.φ (psi1 k))).metric (beta (psi1 k)))) ∧
        (letI : TopologicalSpace (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).topology
         letI : ChartedSpace H (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).charted
         letI : IsManifold I ∞ (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).smooth
         letI : T2Space (TangentBundle I (X.obj (L.φ (psi1 k))).M) :=
            (X.obj (L.φ (psi1 k))).t2TangentBundle
         Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi1 k))).metric
              (beta (psi1 k)) z) U
            ((fun v : E => expMap (I := I) (X.obj (L.φ (psi1 k))).metric
              (CenterMap.seqCenterD hd P L (psi1 k) (gamma.1 : Nat))
              (show TangentSpace I
                (CenterMap.seqCenterD hd P L (psi1 k) (gamma.1 : Nat)) from v)) ''
                Metric.ball (0 : E) rho)) ∧
        Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
          (metricInput.radius (L.φ (psi1 k))
            (CenterMap.seqCenterD hd P L (psi1 k) (gamma.1 : Nat))) ∧
        (letI : TopologicalSpace (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).topology
         letI : ChartedSpace H (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).charted
         letI : IsManifold I ∞ (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).smooth
         letI : T2Space (TangentBundle I (X.obj (L.φ (psi1 k))).M) :=
            (X.obj (L.φ (psi1 k))).t2TangentBundle
         Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
          (expMapC2Radius (I := I) (X.obj (L.φ (psi1 k))).metric
            (CenterMap.seqCenterD hd P L (psi1 k) (gamma.1 : Nat)))) ∧
        Covering.GoodCovering.Sequence.seqCenter hd D P (L.φ (psi1 k)) (gamma.1 : Nat) =
          some (CenterMap.seqCenterD hd P L (psi1 k) (gamma.1 : Nat)) := by
    filter_upwards
      [Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hovlJ gamma)),
        hpsi1.tendsto_atTop.eventually hUmetric,
        hpsi1.tendsto_atTop.eventually hUexp,
        Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hmapsJ gamma)),
        Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hVmetric gamma)),
        Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hVexp gamma)),
        Filter.eventually_all.mpr (fun gamma : CenterMap.LiveSlot L pb r =>
          hpsi1.tendsto_atTop.eventually
            (CenterMap.seqCenterD_live hd P L (gamma.1 : Nat) gamma.2))]
      with k hkOvl hkUmetric hkUexp hkMaps hkVmetric hkVexp hkLive
    exact fun gamma => ⟨hkOvl gamma, hkUmetric, hkUexp, hkMaps gamma,
      hkVmetric gamma, hkVexp gamma, hkLive gamma⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
  let tau : Nat → Nat := fun k => k + N
  have htau : StrictMono tau := by
    intro a b hab
    simpa only [tau, Nat.add_lt_add_iff_right] using hab
  have hgeom (k : Nat) (gamma : CenterMap.LiveSlot L pb r) :=
    hN (tau k) (by simpa only [tau] using Nat.le_add_left N k) gamma
  have hOvl k gamma := (hgeom k gamma).1
  have hUMetric k gamma := (hgeom k gamma).2.1
  have hUExp k gamma := (hgeom k gamma).2.2.1
  have hMaps k gamma := (hgeom k gamma).2.2.2.1
  have hVMetric k gamma := (hgeom k gamma).2.2.2.2.1
  have hVExp k gamma := (hgeom k gamma).2.2.2.2.2.1
  have hLive k gamma := (hgeom k gamma).2.2.2.2.2.2
  let J : Nat → E → (CenterMap.LiveSlot L pb r → E) := fun k z gamma =>
    NormalCoordinates.Metric.normalTransition (I := I) (X.obj (L.φ (psi1 (tau k))))
      (beta (psi1 (tau k)))
      (CenterMap.seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat)) z
  have hsmooth : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (J k) U := by
    intro k
    refine contDiffOn_pi.mpr fun gamma => ?_
    exact NormalCoordinates.Transition.normalTransition_contDiffOn (I := I) (X.obj (L.φ (psi1 (tau k))))
      (beta (psi1 (tau k)))
      (CenterMap.seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat))
      (hUExp k gamma)
      ((hMaps k gamma).mono_right (Set.image_mono (hVExp k gamma)))
  have hcoord (k : Nat) (gamma : CenterMap.LiveSlot L pb r) : Set.MapsTo
      (NormalCoordinates.Metric.normalTransition (I := I) (X.obj (L.φ (psi1 (tau k))))
        (beta (psi1 (tau k)))
        (CenterMap.seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat)))
      U (Metric.ball (0 : E) rho) := by
    exact NormalCoordinates.Transition.normalTransition_mapsTo (I := I) (X.obj (L.φ (psi1 (tau k))))
      (beta (psi1 (tau k)))
      (CenterMap.seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat))
      (hVExp k gamma) (hMaps k gamma)
  have hbddComp (gamma : CenterMap.LiveSlot L pb r) : Analysis.Calculus.MapConvergence.iteratedFDerivBoundsOnCompactsWithin U
      (fun k z => NormalCoordinates.Metric.normalTransition (I := I) (X.obj (L.φ (psi1 (tau k))))
        (beta (psi1 (tau k)))
        (CenterMap.seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat)) z) := by
    let f : Nat → Nat := fun k => L.φ (psi1 (tau k))
    have hbound := BoundedGeometry.NormalCoordinates.normal_bounds_on (I := I)
      (X.subseq f) (NormalCoordinates.Metric.NormalCoordMetricBounds.subseq (I := I) metricInput f)
      (fun k => beta (psi1 (tau k)))
      (fun k => CenterMap.seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat))
      U (Metric.ball (0 : E) rho) hU Metric.isOpen_ball
      ⟨max rho 0, fun z hz =>
        (le_of_lt (mem_ball_zero_iff.mp hz)).trans (le_max_left _ _)⟩
      (fun k => by
        simpa only [NormalCoordinates.Metric.NormalCoordMetricBounds.subseq, f] using hUMetric k gamma)
      (fun k => by
        simpa only [NormalCoordinates.Metric.NormalCoordMetricBounds.subseq, f] using hVMetric k gamma)
      (fun k => by
        simpa only [CheegerGromov.Pointed.PointedRiemannianSeq.subseq, f] using hUExp k gamma)
      (fun k => by
        simpa only [CheegerGromov.Pointed.PointedRiemannianSeq.subseq, f] using hVExp k gamma)
      (fun k => by
        simpa only [CheegerGromov.Pointed.PointedRiemannianSeq.subseq, f] using
          (contDiffOn_pi.mp (hsmooth k) gamma))
      (fun k => by
        intro z hz
        have hov := hOvl k gamma z hz
        exact ⟨hov.1, hov.2⟩)
      (fun k => by
        simpa only [CheegerGromov.Pointed.PointedRiemannianSeq.subseq, f] using hcoord k gamma)
    simpa only [CheegerGromov.Pointed.PointedRiemannianSeq.subseq, f] using hbound
  have hbdd : Analysis.Calculus.MapConvergence.iteratedFDerivBoundsOnCompactsWithin U J := by
    apply Analysis.Calculus.MapConvergence.iteratedFDerivBoundsOnCompactsWithin.pi hU
    · intro k gamma
      exact contDiffOn_pi.mp (hsmooth k) gamma
    · intro gamma
      simpa only [J] using hbddComp gamma
  obtain ⟨psi2, Jhat, hpsi2, hJhat, hJconv⟩ :=
    Analysis.Calculus.MapConvergence.exists_c_inf_convergent_subsequence_on hU J hsmooth hbdd
  refine ⟨psi1 ∘ tau ∘ psi2, gInf, fun gamma z => Jhat z gamma,
    hpsi1.comp (htau.comp hpsi2), hginf, ?_, ?_⟩
  · simpa only [Function.comp_apply] using hg.comp_subseq (htau.comp hpsi2)
  · intro gamma
    refine ⟨contDiffOn_pi.mp hJhat gamma, ?_, ?_, ?_, ?_⟩
    · have hcomponent := Analysis.Calculus.MapConvergence.mapCInf_apply hU hJconv
        (fun k => hsmooth (psi2 k)) hJhat gamma
      simpa only [J, Function.comp_apply] using hcomponent
    · intro k
      simpa only [Function.comp_apply] using
        (contDiffOn_pi.mp (hsmooth (psi2 k)) gamma)
    · intro k
      simpa only [Function.comp_apply] using hOvl (psi2 k) gamma
    · intro k
      simpa only [Function.comp_apply] using hLive (psi2 k) gamma


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Transition

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageConstruction.Seed
public import DifferentialGeometry.Topology.Sequences.NestedSubsequence

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing
namespace StageConstruction

open Filter Set _root_.Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

structure NestedSubseq where
  sigma : Nat → Nat → Nat
  tau : Nat → Nat → Nat
  sigma_strict : ∀ m, StrictMono (sigma m)
  tau_strict : ∀ m, StrictMono (tau m)
  sigma_zero : sigma 0 = id
  sigma_succ : ∀ m, sigma (m + 1) = sigma m ∘ tau m

structure StageConvergenceSelection
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (r : Real) (hr : 0 ≤ r) where
  phi : Nat → Nat
  phi_strict : StrictMono phi
  U : CenterMap.LiveSlot L inp.pack r → Set E
  C0 : CenterMap.LiveSlot L inp.pack r → Set E
  C1 : CenterMap.LiveSlot L inp.pack r → Set E
  aInf : (alpha : CenterMap.LiveSlot L inp.pack r) →
    Fin (inp.pack.A r) → E → Real
  Jinf : (alpha : CenterMap.LiveSlot L inp.pack r) →
    Gluing.Transition.InterSlot L inp.pack r alpha → E → E
  Jbarinf : (alpha : CenterMap.LiveSlot L inp.pack r) →
    Gluing.Transition.InterSlot L inp.pack r alpha → E → E
  gInf : CenterMap.LiveSlot L inp.pack r →
    E → (E →L[Real] E →L[Real] Real)
  convergence : StageComparison.HasStageJetConvergence inp P L hr phi phi_strict U C0 C1
    aInf Jinf Jbarinf gInf

theorem HasStageRefine.payload_nonempty
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (r : Real) (hr : 0 ≤ r)
    (h : HasStageRefine inp P L r hr) :
    Nonempty (StageConvergenceSelection inp P L r hr) := by
  rcases h with ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩
  exact ⟨⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩⟩

structure StageConvergenceSelectionOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (r : Real) (hr : 0 ≤ r) where
  phi : Nat → Nat
  phi_strict : StrictMono phi
  V : CenterMap.LiveSlot L inp.pack r → Set E
  U : CenterMap.LiveSlot L inp.pack r → Set E
  C0 : CenterMap.LiveSlot L inp.pack r → Set E
  C1 : CenterMap.LiveSlot L inp.pack r → Set E
  aInf : (alpha : CenterMap.LiveSlot L inp.pack r) →
    Fin (inp.pack.A r) → E → Real
  Jinf : (alpha : CenterMap.LiveSlot L inp.pack r) →
    Gluing.Transition.InterSlot L inp.pack r alpha → E → E
  Jbarinf : (alpha : CenterMap.LiveSlot L inp.pack r) →
    Gluing.Transition.InterSlot L inp.pack r alpha → E → E
  gInf : CenterMap.LiveSlot L inp.pack r →
    E → (E →L[Real] E →L[Real] Real)
  convergence : StageComparison.HasStageJetConvergenceOn inp P L hr phi phi_strict chart
    V U C0 C1 aInf Jinf Jbarinf gInf

theorem HasStageRefineOn.payload_nonempty
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (r : Real) (hr : 0 ≤ r)
    (h : HasStageRefineOn inp P L chart r hr) :
    Nonempty (StageConvergenceSelectionOn inp P L chart r hr) := by
  rcases h with
    ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩
  exact
    ⟨⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩⟩

structure StageSubsequence where
  sigma : Nat → Nat
  sigma_strict : StrictMono sigma

noncomputable def choosePayload
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (S : StageSubsequence) (m : Nat) :
    StageConvergenceSelection inp P (L0.subseq S.sigma_strict) (m : Real)
      (Nat.cast_nonneg m) :=
  Classical.choice <| HasStageRefine.payload_nonempty inp P
    (L0.subseq S.sigma_strict) (m : Real) (Nat.cast_nonneg m) <|
      hseed.refine inp P L0 (L0.subseq S.sigma_strict)
        (Covering.GoodCovering.Sequence.NetLimitData.stable_subseq inp.decay P L0 S.sigma_strict hseed.1)
        (m : Real) (Nat.cast_nonneg m)

noncomputable def nextState
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (S : StageSubsequence) (m : Nat) : StageSubsequence :=
  let d := choosePayload inp P L0 hseed S m
  ⟨S.sigma ∘ d.phi, S.sigma_strict.comp d.phi_strict⟩

noncomputable def stageSubsequence
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) : Nat → StageSubsequence
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 => nextState inp P L0 hseed
      (stageSubsequence inp P L0 hseed m) m

noncomputable def radiusConvergenceSelection
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) (m : Nat) :=
  choosePayload inp P L0 hseed
    (stageSubsequence inp P L0 hseed m) m

noncomputable def stageNested
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) : NestedSubseq where
  sigma m := (stageSubsequence inp P L0 hseed m).sigma
  tau m := (radiusConvergenceSelection inp P L0 hseed m).phi
  sigma_strict m := (stageSubsequence inp P L0 hseed m).sigma_strict
  tau_strict m := (radiusConvergenceSelection inp P L0 hseed m).phi_strict
  sigma_zero := rfl
  sigma_succ m := by
    rw [stageSubsequence]
    rfl

def HasRadiusTail
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (psi : Nat → Nat) (q : Nat) : Prop :=
  let S := stageSubsequence inp P L0 hseed q
  let d := radiusConvergenceSelection inp P L0 hseed q
  ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (d.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    StageComparison.HasStageJetConvergence inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf

theorem HasStageSeed.exists_radius_diag
    (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat, HasRadiusTail inp P L0 hseed psi q := by
  let T := stageNested inp P L0 hseed
  obtain ⟨d, hd, hdf⟩ :=
    DifferentialGeometry.exists_strictMono_diagonal_of_nested T.sigma T.tau
      T.sigma_strict T.tau_strict T.sigma_succ
  let psi := L0.φ ∘ d
  have hpsi : StrictMono psi := L0.φ_mono.comp hd
  refine ⟨psi, hpsi, ?_⟩
  intro q
  let S := stageSubsequence inp P L0 hseed q
  let dsel := radiusConvergenceSelection inp P L0 hseed q
  obtain ⟨rho, hrho, hfactor⟩ := hdf q
  change ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (dsel.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    StageComparison.HasStageJetConvergence inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (dsel.phi ∘ rho) (dsel.phi_strict.comp hrho)
      dsel.U dsel.C0 dsel.C1 dsel.aInf dsel.Jinf dsel.Jbarinf dsel.gInf
  refine ⟨rho, hrho, ?_, ?_⟩
  · intro n
    have hstep := congrArg L0.φ (hfactor n)
    simpa only [Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply, psi, T, S, dsel,
      stageNested] using hstep.symm
  · exact dsel.convergence.subseq inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) dsel.phi_strict dsel.U dsel.C0 dsel.C1 dsel.aInf
      dsel.Jinf dsel.Jbarinf dsel.gInf hrho

noncomputable def choosePayloadOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (S : StageSubsequence) (m : Nat) :
    StageConvergenceSelectionOn inp P (L0.subseq S.sigma_strict) chart
      (m : Real) (Nat.cast_nonneg m) :=
  Classical.choice <| HasStageRefineOn.payload_nonempty inp P
    (L0.subseq S.sigma_strict) chart (m : Real)
    (Nat.cast_nonneg m) <|
      hseed.refine inp P L0 chart (L0.subseq S.sigma_strict)
        (Covering.GoodCovering.Sequence.NetLimitData.stable_subseq inp.decay P L0 S.sigma_strict hseed.1)
        (m : Real) (Nat.cast_nonneg m)

noncomputable def nextStateOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (S : StageSubsequence) (m : Nat) : StageSubsequence :=
  let d := choosePayloadOn inp P L0 chart hseed S m
  ⟨S.sigma ∘ d.phi, S.sigma_strict.comp d.phi_strict⟩

noncomputable def stageSubsequenceOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) : Nat → StageSubsequence
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 => nextStateOn inp P L0 chart hseed
      (stageSubsequenceOn inp P L0 chart hseed m) m

noncomputable def radiusConvergenceSelectionOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) (m : Nat) :=
  choosePayloadOn inp P L0 chart hseed
    (stageSubsequenceOn inp P L0 chart hseed m) m

noncomputable def stageNestedOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) : NestedSubseq where
  sigma m := (stageSubsequenceOn inp P L0 chart hseed m).sigma
  tau m := (radiusConvergenceSelectionOn inp P L0 chart hseed m).phi
  sigma_strict m :=
    (stageSubsequenceOn inp P L0 chart hseed m).sigma_strict
  tau_strict m :=
    (radiusConvergenceSelectionOn inp P L0 chart hseed m).phi_strict
  sigma_zero := rfl
  sigma_succ m := by
    rw [stageSubsequenceOn]
    rfl

def HasRadiusTailOn
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (psi : Nat → Nat) (q : Nat) : Prop :=
  let S := stageSubsequenceOn inp P L0 chart hseed q
  let d := radiusConvergenceSelectionOn inp P L0 chart hseed q
  ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (d.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    StageComparison.HasStageJetConvergenceOn inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      chart d.V d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf

theorem HasStageSeedOn.exists_radius_diag
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P)
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat, HasRadiusTailOn inp P L0 chart hseed psi q := by
  let T := stageNestedOn inp P L0 chart hseed
  obtain ⟨d, hd, hdf⟩ :=
    DifferentialGeometry.exists_strictMono_diagonal_of_nested T.sigma T.tau
      T.sigma_strict T.tau_strict T.sigma_succ
  let psi := L0.φ ∘ d
  have hpsi : StrictMono psi := L0.φ_mono.comp hd
  refine ⟨psi, hpsi, ?_⟩
  intro q
  let S := stageSubsequenceOn inp P L0 chart hseed q
  let dsel := radiusConvergenceSelectionOn inp P L0 chart hseed q
  obtain ⟨rho, hrho, hfactor⟩ := hdf q
  change ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (dsel.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    StageComparison.HasStageJetConvergenceOn inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (dsel.phi ∘ rho) (dsel.phi_strict.comp hrho)
      chart dsel.V dsel.U dsel.C0 dsel.C1 dsel.aInf dsel.Jinf dsel.Jbarinf dsel.gInf
  refine ⟨rho, hrho, ?_, ?_⟩
  · intro n
    have hstep := congrArg L0.φ (hfactor n)
    simpa only [Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply, psi, T, S, dsel,
      stageNestedOn] using hstep.symm
  · exact dsel.convergence.subseq inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) dsel.phi_strict chart dsel.V dsel.U dsel.C0 dsel.C1
      dsel.aInf dsel.Jinf dsel.Jbarinf dsel.gInf hrho

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.MetricCompactBase.exists_stage_diag
    (b : MetricCompactness.MetricCompactBase (I := I) X)
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    ∃ (inp : MetricCompactness.MetricCompactnessAssumptions (I := I) X)
        (L0 : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D
          (MetricCompactness.properMetricsOfCompleteConnected (I := I) hcomplete hconn))
        (hseed : HasStageSeed inp (MetricCompactness.properMetricsOfCompleteConnected (I := I) hcomplete hconn) L0)
        (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat, HasRadiusTail inp (MetricCompactness.properMetricsOfCompleteConnected (I := I) hcomplete hconn)
        L0 hseed psi q := by
  obtain ⟨inp, L0, hseed⟩ := b.exists_stage_seed hcomplete hconn
  obtain ⟨psi, hpsi, htail⟩ :=
    hseed.exists_radius_diag inp (MetricCompactness.properMetricsOfCompleteConnected (I := I) hcomplete hconn)
      L0
  exact ⟨inp, L0, hseed, psi, hpsi, htail⟩

end StageConstruction
end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing

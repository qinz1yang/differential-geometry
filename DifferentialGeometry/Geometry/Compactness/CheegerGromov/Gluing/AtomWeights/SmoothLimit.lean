module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.Average.Weights.Convergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Transition.MetricLimit

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights


open Filter _root_.Topology
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem atomWeightOn_of_atoms
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hcoverU : ∀ k,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (aInf : Fin (pb.A r) → E → Real)
    (hdead : ∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0)
    (hatom : ∀ gamma : Fin (pb.A r),
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun k => seqAtomOn (I := I) chart hd hD P L pb r beta gamma k)
        (aInf gamma))
    (hatomSmooth : ∀ k (gamma : Fin (pb.A r)),
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomOn (I := I) chart hd hD P L pb r beta gamma k) U)
    (hatomInfSmooth : ∀ gamma : Fin (pb.A r),
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U) :
    let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
      seqAtomOn (I := I) chart hd hD P L pb r beta gamma k
    let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
    let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
    let i0 := baseIndex hd hre pb hr
    let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
      CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
    let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
      CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
    (∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf := by
  classical
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomOn (I := I) chart hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  have hatomPi : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf :=
    Analysis.Calculus.MapConvergence.mapCInfConvergence_pi (E' := E) (Q := Real) hU hatom
      (fun gamma k => hatomSmooth k gamma) hatomInfSmooth
  have hatomPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U :=
    contDiffOn_pi.mpr fun gamma => hatomSmooth k gamma
  have hatomInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U :=
    contDiffOn_pi.mpr hatomInfSmooth
  let i0 := baseIndex hd hre pb hr
  have hcover (k : Nat) (z : E) (hz : z ∈ U) :
      ∃ gamma, atom k gamma z = 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    obtain ⟨gamma, hgamma⟩ := Set.mem_iUnion.mp (hcoverU k hz)
    refine ⟨gamma, ?_⟩
    change seqAtom hd hD P L pb r k gamma
      ((chart (L.φ k) (beta k)).hom z) = 1
    exact seqAtom_one hd hD P L pb r k gamma hgamma
  have hbase (k : Nat) (z : E) (_hz : z ∈ U) :
      atom k i0 z ∈ Set.Icc (0 : Real) 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change seqAtom hd hD P L pb r k i0
      ((chart (L.φ k) (beta k)).hom z) ∈
        Set.Icc (0 : Real) 1
    exact seqAtom_Icc hd hD P L pb r k i0 _
  have hnn (k : Nat) (z : E) (_hz : z ∈ U) :
      ∀ gamma, 0 ≤ atom k gamma z := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    intro gamma
    change 0 ≤ seqAtom hd hD P L pb r k gamma
      ((chart (L.φ k) (beta k)).hom z)
    exact seqAtom_nonneg hd hD P L pb r k gamma _
  have hweight (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutWeights_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 hbase hnn hcover gamma
  have hraw (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutRaw_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 gamma
  have hrawc (k : Nat) (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutRaw_contDiffOn (fun q => hatomSmooth k q) i0 gamma
  have hrawcinf (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutRaw_contDiffOn hatomInfSmooth i0 gamma
  have hden (k : Nat) (z : E) (hz : z ∈ U) :
      (∑ gamma, CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0 gamma z) ≠ 0 := by
    have hh := CenterOfMass.Average.Weights.cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz)
    linarith
  have hdenInf (z : E) (hz : z ∈ U) :
      (∑ gamma, CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0 gamma z) ≠ 0 := by
    have hsum : Filter.Tendsto
        (fun k => ∑ gamma, CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0 gamma z)
        Filter.atTop (nhds (∑ gamma, CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0 gamma z)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => Analysis.Calculus.MapConvergence.tendsto_of_cInf (hraw gamma) hz
    have hh : (1 / 2 : Real) ≤ ∑ gamma, CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0 gamma z :=
      ge_of_tendsto hsum (Filter.Eventually.of_forall fun k =>
        CenterOfMass.Average.Weights.cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz))
    linarith
  have hweightSmooth (k : Nat) (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (CenterOfMass.Average.Weights.normWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) gamma) U
    exact CenterOfMass.Average.Weights.normWeights_contDiffOn (fun q => hrawc k q) (fun z hz => hden k z hz) gamma
  have hweightInfSmooth (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (CenterOfMass.Average.Weights.normWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) gamma) U
    exact CenterOfMass.Average.Weights.normWeights_contDiffOn hrawcinf hdenInf gamma
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
  have hweightPi : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf :=
    Analysis.Calculus.MapConvergence.mapCInfConvergence_pi (E' := E) (Q := Real) hU hweight
      (fun gamma k => hweightSmooth k gamma) hweightInfSmooth
  have hweightPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U :=
    contDiffOn_pi.mpr fun gamma => hweightSmooth k gamma
  have hweightInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U :=
    contDiffOn_pi.mpr hweightInfSmooth
  dsimp only
  exact ⟨hdead, hatomPiSmooth, hatomInfPiSmooth, hatomPi,
    hweightPiSmooth, hweightInfPiSmooth, hweightPi⟩

theorem atomWeight_of_atoms
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hcoverU : ∀ k,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (aInf : Fin (pb.A r) → E → Real)
    (hdead : ∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0)
    (hatom : ∀ gamma : Fin (pb.A r),
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun k => seqAtomChart (I := I) hd hD P L pb r beta gamma k)
        (aInf gamma))
    (hatomSmooth : ∀ k (gamma : Fin (pb.A r)),
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomChart (I := I) hd hD P L pb r beta gamma k) U)
    (hatomInfSmooth : ∀ gamma : Fin (pb.A r),
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U) :
    let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
      seqAtomChart (I := I) hd hD P L pb r beta gamma k
    let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
    let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
    let i0 := baseIndex hd hre pb hr
    let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
      CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
    let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
      CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
    (∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf := by
  classical
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomChart (I := I) hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  have hatomPi : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf :=
    Analysis.Calculus.MapConvergence.mapCInfConvergence_pi (E' := E) (Q := Real) hU hatom
      (fun gamma k => hatomSmooth k gamma) hatomInfSmooth
  have hatomPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U :=
    contDiffOn_pi.mpr fun gamma => hatomSmooth k gamma
  have hatomInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U :=
    contDiffOn_pi.mpr hatomInfSmooth
  let i0 := baseIndex hd hre pb hr
  have hcover (k : Nat) (z : E) (hz : z ∈ U) :
      ∃ gamma, atom k gamma z = 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    obtain ⟨gamma, hgamma⟩ := Set.mem_iUnion.mp (hcoverU k hz)
    refine ⟨gamma, ?_⟩
    change seqAtom hd hD P L pb r k gamma
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) = 1
    exact seqAtom_one hd hD P L pb r k gamma hgamma
  have hbase (k : Nat) (z : E) (_hz : z ∈ U) :
      atom k i0 z ∈ Set.Icc (0 : Real) 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change seqAtom hd hD P L pb r k i0
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) ∈
        Set.Icc (0 : Real) 1
    exact seqAtom_Icc hd hD P L pb r k i0 _
  have hnn (k : Nat) (z : E) (_hz : z ∈ U) :
      ∀ gamma, 0 ≤ atom k gamma z := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    intro gamma
    change 0 ≤ seqAtom hd hD P L pb r k gamma
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
    exact seqAtom_nonneg hd hD P L pb r k gamma _
  have hweight (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutWeights_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 hbase hnn hcover gamma
  have hraw (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutRaw_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 gamma
  have hrawc (k : Nat) (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutRaw_contDiffOn (fun q => hatomSmooth k q) i0 gamma
  have hrawcinf (gamma : Fin (pb.A r)) :=
    CenterOfMass.Average.Weights.cutRaw_contDiffOn hatomInfSmooth i0 gamma
  have hden (k : Nat) (z : E) (hz : z ∈ U) :
      (∑ gamma, CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0 gamma z) ≠ 0 := by
    have hh := CenterOfMass.Average.Weights.cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz)
    linarith
  have hdenInf (z : E) (hz : z ∈ U) :
      (∑ gamma, CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0 gamma z) ≠ 0 := by
    have hsum : Filter.Tendsto
        (fun k => ∑ gamma, CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0 gamma z)
        Filter.atTop (nhds (∑ gamma, CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0 gamma z)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => Analysis.Calculus.MapConvergence.tendsto_of_cInf (hraw gamma) hz
    have hh : (1 / 2 : Real) ≤ ∑ gamma, CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0 gamma z :=
      ge_of_tendsto hsum (Filter.Eventually.of_forall fun k =>
        CenterOfMass.Average.Weights.cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz))
    linarith
  have hweightSmooth (k : Nat) (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (CenterOfMass.Average.Weights.normWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) gamma) U
    exact CenterOfMass.Average.Weights.normWeights_contDiffOn (fun q => hrawc k q) (fun z hz => hden k z hz) gamma
  have hweightInfSmooth (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (CenterOfMass.Average.Weights.normWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) gamma) U
    exact CenterOfMass.Average.Weights.normWeights_contDiffOn hrawcinf hdenInf gamma
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
  have hweightPi : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf :=
    Analysis.Calculus.MapConvergence.mapCInfConvergence_pi (E' := E) (Q := Real) hU hweight
      (fun gamma k => hweightSmooth k gamma) hweightInfSmooth
  have hweightPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U :=
    contDiffOn_pi.mpr fun gamma => hweightSmooth k gamma
  have hweightInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U :=
    contDiffOn_pi.mpr hweightInfSmooth
  dsimp only
  exact ⟨hdead, hatomPiSmooth, hatomInfPiSmooth, hatomPi,
    hweightPiSmooth, hweightInfPiSmooth, hweightPi⟩

private theorem existsAtomWeightCore
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : Covering.ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hUx : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k)))
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (hjoint :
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
            some (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat)))) :
    ∃ (psi : Nat -> Nat) (hpsi : StrictMono psi)
        (aInf : Fin (pb.A r) -> E -> Real),
      let Lpsi := L.subseq hpsi
      let betapsi : ∀ k, (X.obj (Lpsi.φ k)).M := fun k => beta (psi k)
      let atom : Nat -> Fin (pb.A r) -> E -> Real := fun k gamma =>
        seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k
      let atomPi : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma => atom k gamma z
      let atomInf : E -> (Fin (pb.A r) -> Real) := fun z gamma => aInf gamma z
      let i0 := baseIndex hd hre pb hr
      let weight : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma =>
        CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
      let weightInf : E -> (Fin (pb.A r) -> Real) := fun z gamma =>
        CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
      (∀ gamma : Fin (pb.A r),
        Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0) ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf := by
  classical
  obtain ⟨psi0, gInf, Jinf, hpsi0, hginf, hg, hJ⟩ :=
    hjoint
  have htail : ∀ᶠ k in Filter.atTop,
      (letI : TopologicalSpace (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).topology
       letI : ChartedSpace H (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).charted
       letI : IsManifold I ∞ (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).smooth
       letI : T2Space (TangentBundle I (X.obj (L.φ (psi0 k))).M) :=
          (X.obj (L.φ (psi0 k))).t2TangentBundle
       U ⊆ Metric.ball (0 : E)
          (expMapC2Radius (I := I) (X.obj (L.φ (psi0 k))).metric
            (beta (psi0 k)))) ∧
      (letI : TopologicalSpace (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).topology
       letI : ChartedSpace H (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).charted
       letI : IsManifold I ∞ (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).smooth
       letI : T2Space (TangentBundle I (X.obj (L.φ (psi0 k))).M) :=
          (X.obj (L.φ (psi0 k))).t2TangentBundle
       Set.MapsTo
          (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi0 k))).metric
            (beta (psi0 k)) z)
          U (⋃ gamma : Fin (pb.A r),
            L.innerBall hd D P pb r (psi0 k) gamma)) ∧
      Covering.ExponentialRadiusScaleAt (I := I) hd D P L pb r (psi0 k) := by
    filter_upwards
      [hpsi0.tendsto_atTop.eventually hUx,
        hpsi0.tendsto_atTop.eventually hcoverU,
        hpsi0.tendsto_atTop.eventually hgp]
      with k hkUx hkcover hkgp
    exact ⟨hkUx, hkcover, hkgp⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
  let tau : Nat -> Nat := fun k => k + N
  have htau : StrictMono tau := by
    intro a b hab
    simpa only [tau, Nat.add_lt_add_iff_right] using hab
  let psi : Nat -> Nat := psi0 ∘ tau
  have hpsi : StrictMono psi := by
    simpa only [psi] using hpsi0.comp htau
  have htailAt (k : Nat) :=
    hN (tau k) (by simpa only [tau] using Nat.le_add_left N k)
  let Lpsi := L.subseq hpsi
  let Xpsi := X.subseq Lpsi.φ
  let betapsi : ∀ k, (Xpsi.obj k).M := fun k => beta (psi k)
  let center : CenterMap.LiveSlot L pb r -> ∀ k, (Xpsi.obj k).M := fun gamma k =>
    CenterMap.seqCenterD hd P Lpsi k (gamma.1 : Nat)
  have hgsub := hg.comp_subseq htau
  have hgpsi : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun k (_ : E) (gamma : CenterMap.LiveSlot L pb r) =>
        NormalCoordinates.Metric.normalCoordMetric (I := I) (Xpsi.obj k) (center gamma k) 0) gInf := by
    change Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun k (_ : E) (gamma : CenterMap.LiveSlot L pb r) =>
        NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0) gInf
    intro K hK hKU p
    simpa only [psi, Function.comp_apply] using
      hgsub K hK (hKU.trans (Set.subset_univ U)) p
  have hginfU : ContDiffOn Real (∞ : WithTop ℕ∞) gInf U :=
    hginf.mono (Set.subset_univ U)
  have hJpsi (gamma : CenterMap.LiveSlot L pb r) :
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun k => NormalCoordinates.Metric.normalTransition (I := I) (Xpsi.obj k)
          (betapsi k) (center gamma k)) (Jinf gamma) := by
    change Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun k => NormalCoordinates.Metric.normalTransition (I := I) (X.obj (L.φ (psi k)))
        (beta (psi k)) (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat)))
      (Jinf gamma)
    simpa only [psi, Function.comp_apply] using (hJ gamma).2.1.comp_subseq htau
  have hJcpsi (gamma : CenterMap.LiveSlot L pb r) (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (NormalCoordinates.Metric.normalTransition (I := I) (Xpsi.obj k)
          (betapsi k) (center gamma k)) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (NormalCoordinates.Metric.normalTransition (I := I) (X.obj (L.φ (psi k)))
        (beta (psi k)) (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat))) U
    simpa only [psi, Function.comp_apply] using (hJ gamma).2.2.1 (tau k)
  have hsrcpsi (gamma : CenterMap.LiveSlot L pb r) (k : Nat) (z : E) (hz : z ∈ U) :
      letI : TopologicalSpace (Xpsi.obj k).M := (Xpsi.obj k).topology
      letI : ChartedSpace H (Xpsi.obj k).M := (Xpsi.obj k).charted
      letI : IsManifold I ∞ (Xpsi.obj k).M := (Xpsi.obj k).smooth
      letI : T2Space (Xpsi.obj k).M := (Xpsi.obj k).t2
      letI : T2Space (TangentBundle I (Xpsi.obj k).M) :=
        (Xpsi.obj k).t2TangentBundle
      expMapDiffeo (I := I) (Xpsi.obj k).metric (betapsi k) z ∈
        (normalChartAt (I := I) (Xpsi.obj k).metric (center gamma k)).source := by
    let : TopologicalSpace (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).topology
    let : ChartedSpace H (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).charted
    let : IsManifold I ∞ (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).smooth
    let : T2Space (X.obj (L.φ (psi k))).M := (X.obj (L.φ (psi k))).t2
    let : T2Space (TangentBundle I (X.obj (L.φ (psi k))).M) :=
      (X.obj (L.φ (psi k))).t2TangentBundle
    change expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
        (beta (psi k)) z ∈
      (normalChartAt (I := I) (X.obj (L.φ (psi k))).metric
        (CenterMap.seqCenterD hd P L (psi k) (gamma.1 : Nat))).source
    simpa only [psi, Function.comp_apply] using
      (((hJ gamma).2.2.2.1 (tau k)) z hz).2
  have hliveAtom (gamma : CenterMap.LiveSlot L pb r) :=
    gluing_atom_converges (I := I) (X := Xpsi) center betapsi
      (fun gamma => Lpsi.lamInf (gamma.1 : Nat))
      (fun gamma => hd.lambda_pos hD (Lpsi.rInf (gamma.1 : Nat)))
      hU hgpsi hginfU hJpsi hJcpsi (fun gamma => (hJ gamma).1) hsrcpsi gamma
  let aInf : Fin (pb.A r) -> E -> Real := fun gamma =>
    if hgamma : Lpsi.alive (gamma : Nat) = true then
      fun z => gluingBump (Lpsi.lamInf (gamma : Nat))
        (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat)))
        (gInf z (⟨gamma, hgamma⟩ : CenterMap.LiveSlot L pb r)
          (Jinf ⟨gamma, hgamma⟩ z) (Jinf ⟨gamma, hgamma⟩ z))
    else fun _ => 0
  have hliveForSeq : ∀ gamma : Fin (pb.A r),
      Lpsi.alive (gamma : Nat) = true ->
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun k => gluingAtomChart (I := I) (X.obj (Lpsi.φ k))
          (betapsi k) (CenterMap.seqCenterD hd P Lpsi k (gamma : Nat))
          (Lpsi.lamInf (gamma : Nat))
          (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat))))
        (aInf gamma) := by
    intro gamma hgamma
    have h := hliveAtom (⟨gamma, hgamma⟩ : CenterMap.LiveSlot L pb r)
    simpa only [Xpsi, center, CheegerGromov.Pointed.PointedRiemannianSeq.subseq, aInf,
      dite_eq_left hgamma] using h
  have hgpPsi (k : Nat) : Covering.ExponentialRadiusScaleAt (I := I) hd D P Lpsi pb r k := by
    exact (htailAt k).2.2
  have hatom0 :=
    seqAtoms_convergence (I := I) hd hD P Lpsi pb r hgpPsi betapsi hU aInf hliveForSeq
  have hatom : ∀ gamma : Fin (pb.A r),
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun k => seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k)
        (aInf gamma) := by
    intro gamma
    by_cases hgamma : Lpsi.alive (gamma : Nat) = true
    · simpa [aInf, hgamma] using hatom0 gamma
    · simpa [aInf, hgamma] using hatom0 gamma
  have hdead : ∀ gamma : Fin (pb.A r),
      Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0 := by
    intro gamma hgamma
    simp only [aInf, hgamma, Bool.false_eq_true, ↓reduceDIte]
    funext x
    rfl
  have hUxPsi (k : Nat) :
      letI : TopologicalSpace (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).topology
      letI : ChartedSpace H (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).charted
      letI : IsManifold I ∞ (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lpsi.φ k)).M) :=
        (X.obj (Lpsi.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (Lpsi.φ k)).metric (betapsi k)) := by
    let : TopologicalSpace (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).topology
    let : ChartedSpace H (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).charted
    let : IsManifold I ∞ (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).smooth
    let : T2Space (TangentBundle I (X.obj (L.φ (psi k))).M) :=
      (X.obj (L.φ (psi k))).t2TangentBundle
    change U ⊆ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj (L.φ (psi k))).metric (beta (psi k)))
    exact (htailAt k).1
  have hatomSmooth (k : Nat) (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k) U :=
    seqAtomChart_smooth (I := I) hd hD P Lpsi pb r k (hgpPsi k)
      betapsi gamma (hUxPsi k)
  have hatomInfSmooth (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U := by
    by_cases hgamma : Lpsi.alive (gamma : Nat) = true
    · let live : CenterMap.LiveSlot L pb r := ⟨gamma, hgamma⟩
      have hquad : ContDiffOn Real (∞ : WithTop ℕ∞)
          (fun z => gInf z live (Jinf live z) (Jinf live z)) U :=
        ((contDiffOn_pi.mp hginfU live).clm_apply (hJ live).1).clm_apply
          (hJ live).1
      have haInf : aInf gamma = fun z => gluingBump (Lpsi.lamInf (gamma : Nat))
          (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat)))
            (gInf z live (Jinf live z) (Jinf live z)) := by
        funext z
        simp only [aInf, dite_eq_left hgamma, live]
      rw [haInf]
      intro z hz
      exact ((gluingBump (Lpsi.lamInf (gamma : Nat))
        (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat)))).contDiff.comp_contDiffOn hquad) z hz
    · simpa [aInf, hgamma] using
        (contDiffOn_const :
          ContDiffOn Real (∞ : WithTop ℕ∞) (fun _ : E => (0 : Real)) U)
  have hcoverPsi (k : Nat) :
      letI : TopologicalSpace (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).topology
      letI : ChartedSpace H (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).charted
      letI : IsManifold I ∞ (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lpsi.φ k)).M) :=
        (X.obj (Lpsi.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (Lpsi.φ k)).metric (betapsi k) z)
        U (⋃ gamma : Fin (pb.A r), Lpsi.innerBall hd D P pb r k gamma) := by
    let : TopologicalSpace (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).topology
    let : ChartedSpace H (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).charted
    let : IsManifold I ∞ (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).smooth
    let : T2Space (TangentBundle I (X.obj (L.φ (psi k))).M) :=
      (X.obj (L.φ (psi k))).t2TangentBundle
    intro z hz
    have hm : expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
          (beta (psi k)) z ∈
        ⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r (psi k) gamma := by
      simpa only [psi, Function.comp_apply] using (htailAt k).2.1 hz
    obtain ⟨gamma, hgamma⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨gamma, by
      simpa only [Lpsi, betapsi, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply,
        Covering.GoodCovering.Sequence.NetLimitData.innerBall_subseq]⟩
  refine ⟨psi, hpsi, aInf, ?_⟩
  exact atomWeight_of_atoms (I := I) hD P Lpsi hre pb r hr betapsi U hU
    hcoverPsi aInf hdead hatom hatomSmooth hatomInfSmooth

theorem exists_smooth_atom_weight_limit_of_inner_cover
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X)
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : Covering.ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (rho : Real) (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hovlJ : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalCoordinates.Transition.NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta k)
        (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) U)
    (hUmetric : ∀ᶠ k in Filter.atTop,
      U ⊆ Metric.ball (0 : E) (metricInput.radius (L.φ k) (beta k)))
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
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) U
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) '' Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))))
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)) :
    ∃ (psi : Nat -> Nat) (hpsi : StrictMono psi)
        (aInf : Fin (pb.A r) -> E -> Real),
      let Lpsi := L.subseq hpsi
      let betapsi : ∀ k, (X.obj (Lpsi.φ k)).M := fun k => beta (psi k)
      let atom : Nat -> Fin (pb.A r) -> E -> Real := fun k gamma =>
        seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k
      let atomPi : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma => atom k gamma z
      let atomInf : E -> (Fin (pb.A r) -> Real) := fun z gamma => aInf gamma z
      let i0 := baseIndex hd hre pb hr
      let weight : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma =>
        CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
      let weightInf : E -> (Fin (pb.A r) -> Real) := fun z gamma =>
        CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
      (∀ gamma : Fin (pb.A r),
        Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0) ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf := by
  exact existsAtomWeightCore (I := I) hD P L hre pb r hr hgp beta U hU
    hUexp hcoverU
    (Gluing.Transition.exists_joint_normal_metric_transition_limit (I := I) metricInput P L pb r rho beta U hU
      hovlJ hUmetric hUexp hmapsJ hVmetric hVexp)

theorem exists_smooth_atom_weight_limit
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X)
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : Covering.ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (rho : Real) (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hovlJ : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalCoordinates.Transition.NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta k)
        (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) U)
    (hUmetric : ∀ᶠ k in Filter.atTop,
      U ⊆ Metric.ball (0 : E) (metricInput.radius (L.φ k) (beta k)))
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
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) U
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) '' Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))))
    (hbetaU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (L.hatSourceBall hd P r k)) :
    ∃ (psi : Nat -> Nat) (hpsi : StrictMono psi)
        (aInf : Fin (pb.A r) -> E -> Real),
      let Lpsi := L.subseq hpsi
      let betapsi : ∀ k, (X.obj (Lpsi.φ k)).M := fun k => beta (psi k)
      let atom : Nat -> Fin (pb.A r) -> E -> Real := fun k gamma =>
        seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k
      let atomPi : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma => atom k gamma z
      let atomInf : E -> (Fin (pb.A r) -> Real) := fun z gamma => aInf gamma z
      let i0 := baseIndex hd hre pb hr
      let weight : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma =>
        CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
      let weightInf : E -> (Fin (pb.A r) -> Real) := fun z gamma =>
        CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
      (∀ gamma : Fin (pb.A r),
        Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0) ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf := by
  have hcover := L.innerBall_cover hd hD P hre pb r
  have hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma) := by
    filter_upwards [hbetaU, hcover] with k hmap hinner
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    intro z hz
    apply hinner
    simpa only [Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall] using hmap hz
  exact exists_smooth_atom_weight_limit_of_inner_cover (I := I) metricInput hD P L hre pb r hr
    hgp rho beta U hU hovlJ hUmetric hUexp hmapsJ hVmetric hVexp hcoverU


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights

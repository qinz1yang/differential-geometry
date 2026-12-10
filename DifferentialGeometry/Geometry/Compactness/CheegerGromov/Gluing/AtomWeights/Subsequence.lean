module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.SmoothLimit

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH uι

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights


open Filter _root_.Topology
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasAtomWeightLim
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (U : Set E)
    (aInf : Fin (pb.A r) → E → Real) : Prop :=
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomChart (I := I) hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
  (∀ gamma : Fin (pb.A r), L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf

theorem HasAtomWeightLim.of_atoms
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
    HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf := by
  exact atomWeight_of_atoms (I := I) hD P L hre pb r hr beta U hU hcoverU
    aInf hdead hatom hatomSmooth hatomInfSmooth

theorem HasAtomWeightLim.subseq
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (h : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasAtomWeightLim (I := I) hd hD P (L.subseq hψ) hre pb r hr
      (fun k => beta (ψ k)) U aInf := by
  classical
  dsimp only [HasAtomWeightLim] at h ⊢
  rcases h with
    ⟨hdead, hatomSmooth, hatomInfSmooth, hatomConvergence,
      hweightSmooth, hweightInfSmooth, hweightConvergence⟩
  refine ⟨hdead, ?_, hatomInfSmooth, ?_, ?_, hweightInfSmooth, ?_⟩
  · intro k
    simpa only [seqAtomChart_subseq] using hatomSmooth (ψ k)
  · simpa only [seqAtomChart_subseq] using hatomConvergence.comp_subseq hψ
  · intro k
    simpa only [seqAtomChart_subseq] using hweightSmooth (ψ k)
  · simpa only [seqAtomChart_subseq] using hweightConvergence.comp_subseq hψ

theorem HasAtomWeightLim.weight_ne_tail
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    {z : E} (hz : z ∈ U) {gamma : Fin (pb.A r)}
    (hweight : CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw
          (seqAtomChart (I := I) hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 := by
  dsimp only [HasAtomWeightLim] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  exact
    ((tendsto_pi_nhds.mp (Analysis.Calculus.MapConvergence.tendsto_of_cInf hweightConvergence hz)) gamma).eventually_ne
      hweight

theorem HasAtomWeightLim.weightDataOn_of_innerCover
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)) :
    CenterOfMass.Average.centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  classical
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw
        (seqAtomChart (I := I) hd hD P L pb r beta i0 k)
        (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
        i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
  have hstage : ∀ᶠ k in Filter.atTop,
      CenterOfMass.Average.centerAverage.WeightDataOn
        (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)
        (fun gamma : Fin (pb.A r) => L.hatBall hd D P pb r k gamma)
        (CenterOfMass.Average.Weights.rawWeights
          (CenterOfMass.Average.Weights.cutRaw (seqAtom hd hD P L pb r k i0)
            (seqAtom hd hD P L pb r k) i0)) := by
    exact Filter.Eventually.of_forall fun k =>
      seqWeights_weightDataOn hd hD P L pb r k i0 Set.Subset.rfl
  dsimp only [HasAtomWeightLim] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hconv (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      Filter.Tendsto (fun k => weight k z gamma) Filter.atTop
        (nhds (weightInf z gamma)) := by
    simpa only [weight, weightInf] using
      (tendsto_pi_nhds.mp (Analysis.Calculus.MapConvergence.tendsto_of_cInf hweightConvergence hz)) gamma
  have hnonneg (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      0 ≤ weightInf z gamma := by
    apply ge_of_tendsto (hconv z hz gamma)
    filter_upwards [hcoverU, hstage] with k hmap hdata
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change 0 ≤ CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
        (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) gamma
    exact hdata.nonneg
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
      (hmap hz) gamma
  have hsum (z : E) (hz : z ∈ U) : ∑ gamma, weightInf z gamma = 1 := by
    have hsumConvergence : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (∑ gamma, weightInf z gamma)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => hconv z hz gamma
    have hsumStage : ∀ᶠ k in Filter.atTop, ∑ gamma, weight k z gamma = 1 := by
      filter_upwards [hcoverU, hstage] with k hmap hdata
      let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
      let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      change (∑ gamma, CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
          (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) gamma) = 1
      exact hdata.sum_one
        (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        (hmap hz)
    have hsumOne : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (1 : Real)) :=
      tendsto_const_nhds.congr' (hsumStage.mono fun _ hk => hk.symm)
    exact tendsto_nhds_unique hsumConvergence hsumOne
  change CenterOfMass.Average.centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ) weightInf
  refine
    { nonneg := hnonneg
      pos := ?_
      sum_one := hsum
      active_mem := ?_ }
  · intro z hz
    by_contra hpos
    have hle : ∀ gamma, weightInf z gamma ≤ 0 := by
      intro gamma
      exact le_of_not_gt (fun hgt => hpos ⟨gamma, hgt⟩)
    have hsumNonpos : ∑ gamma, weightInf z gamma ≤ 0 :=
      Finset.sum_nonpos fun gamma _ => hle gamma
    rw [hsum z hz] at hsumNonpos
    norm_num at hsumNonpos
  · intro _z _hz _gamma _hweight
    exact Set.mem_univ _

theorem HasAtomWeightLim.weightDataOn
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (L.hatSourceBall hd P r k)) :
    CenterOfMass.Average.centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  have hinner := L.innerBall_cover hd hD P hre pb r
  have hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma) := by
    filter_upwards [hsource, hinner] with k hmap hcover
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    intro z hz
    apply hcover
    simpa only [Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall] using hmap hz
  exact hlim.weightDataOn_of_innerCover hcoverU

theorem HasAtomWeightLim.binter_of_weight
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    (alpha gamma : Fin (pb.A r)) {z : E} (hz : z ∈ U)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun w => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) w)
        U (L.hatBall hd D P pb r k alpha))
    (hweight : CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      Covering.GoodCovering.Sequence.BInter hd D P L.lamInf (alpha : Nat) (gamma : Nat) (L.φ k) := by
  dsimp only [HasAtomWeightLim] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hweightTendsto : Tendsto
      (fun k => CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw
          (seqAtomChart (I := I) hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma)
      Filter.atTop
      (𝓝 (CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
        z gamma)) :=
    (tendsto_pi_nhds.mp (Analysis.Calculus.MapConvergence.tendsto_of_cInf hweightConvergence hz)) gamma
  have hweightEventually : ∀ᶠ k in Filter.atTop,
      CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw
          (seqAtomChart (I := I) hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 :=
    hweightTendsto.eventually_ne hweight
  filter_upwards [hsource, hweightEventually] with k hsourceK hweightK
  exact L.binter_of_mem_hat hd hD P pb r k (hsourceK hz)
    (seqAtom_mem_hat hd hD P L pb r k gamma (by
      simpa only [seqAtomChart] using
        (CenterOfMass.Average.Weights.num_ne_of_cut_ne (CenterOfMass.Average.Weights.num_ne_of_raw_ne hweightK))))

theorem exists_atom_lim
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
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) ''
          Metric.ball (0 : E) rho))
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
    ∃ (ψ : Nat → Nat) (hψ : StrictMono ψ)
        (aInf : Fin (pb.A r) → E → Real),
      HasAtomWeightLim (I := I) hd hD P (L.subseq hψ) hre pb r hr
        (fun k => beta (ψ k)) U aInf := by
  simpa only [HasAtomWeightLim] using
    exists_smooth_atom_weight_limit (I := I) metricInput hD P L hre pb r hr hgp rho
      beta U hU hovlJ hUmetric hUexp hmapsJ hVmetric hVexp hbetaU

theorem exists_atom_fin
    {ι : Type uι} (s : Finset ι)
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X)
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : Covering.ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (rho : Real) (beta : ι → ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : ι → Set E)
    (hU : ∀ i, i ∈ s → IsOpen (U i))
    (hovlJ : ∀ i, i ∈ s → ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalCoordinates.Transition.NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta i k)
        (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) (U i))
    (hUmetric : ∀ i, i ∈ s → ∀ᶠ k in Filter.atTop,
      U i ⊆ Metric.ball (0 : E) (metricInput.radius (L.φ k) (beta i k)))
    (hUexp : ∀ i, i ∈ s → ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta i k)))
    (hmapsJ : ∀ i, i ∈ s → ∀ gamma : CenterMap.LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta i k) z)
        (U i)
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (CenterMap.seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (CenterMap.seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) ''
          Metric.ball (0 : E) rho))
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
    (hbetaU : ∀ i, i ∈ s → ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta i k) z)
        (U i) (L.hatSourceBall hd P r k)) :
    ∃ (ψ : Nat → Nat) (hψ : StrictMono ψ),
      ∀ i, i ∈ s → ∃ aInf : Fin (pb.A r) → E → Real,
        HasAtomWeightLim (I := I) hd hD P (L.subseq hψ) hre pb r hr
          (fun k => beta i (ψ k)) (U i) aInf := by
  classical
  revert hU hovlJ hUmetric hUexp hmapsJ hbetaU
  induction s using Finset.induction with
  | empty =>
      intro _hU _hovlJ _hUmetric _hUexp _hmapsJ _hbetaU
      exact ⟨id, strictMono_id, fun i hi => by simp at hi⟩
  | @insert a s ha ih =>
      intro hU hovlJ hUmetric hUexp hmapsJ hbetaU
      obtain ⟨ψ₀, hψ₀, hprev⟩ := ih
        (fun i hi => hU i (Finset.mem_insert_of_mem hi))
        (fun i hi => hovlJ i (Finset.mem_insert_of_mem hi))
        (fun i hi => hUmetric i (Finset.mem_insert_of_mem hi))
        (fun i hi => hUexp i (Finset.mem_insert_of_mem hi))
        (fun i hi => hmapsJ i (Finset.mem_insert_of_mem hi))
        (fun i hi => hbetaU i (Finset.mem_insert_of_mem hi))
      let L₀ := L.subseq hψ₀
      have hgp₀ : Covering.ExponentialRadiusScaleTail (I := I) hd D P L₀ pb r :=
        hgp.subseq hd D P L pb r hψ₀
      have hovl₀ (gamma : CenterMap.LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          NormalCoordinates.Transition.NormalOverlapOn (I := I) (X.obj (L₀.φ k)) (beta a (ψ₀ k))
            (CenterMap.seqCenterD hd P L₀ k (gamma.1 : Nat)) (U a) := by
        simpa only [L₀, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply, CenterMap.seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually
            (hovlJ a (Finset.mem_insert_self a s) gamma)
      have hUmetric₀ : ∀ᶠ k in Filter.atTop,
          U a ⊆ Metric.ball (0 : E)
            (metricInput.radius (L₀.φ k) (beta a (ψ₀ k))) := by
        simpa only [L₀, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply] using
          hψ₀.tendsto_atTop.eventually
            (hUmetric a (Finset.mem_insert_self a s))
      have hUexp₀ : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          U a ⊆ Metric.ball (0 : E)
            (expMapC2Radius (I := I) (X.obj (L₀.φ k)).metric
              (beta a (ψ₀ k))) := by
        simpa only [L₀, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply] using
          hψ₀.tendsto_atTop.eventually (hUexp a (Finset.mem_insert_self a s))
      have hmaps₀ (gamma : CenterMap.LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L₀.φ k)).metric
              (beta a (ψ₀ k)) z)
            (U a)
            ((fun v : E => (expMap (I := I) (X.obj (L₀.φ k)).metric
                (CenterMap.seqCenterD hd P L₀ k (gamma.1 : Nat))
                (show TangentSpace I (CenterMap.seqCenterD hd P L₀ k (gamma.1 : Nat)) from v) :
                  (X.obj (L₀.φ k)).M)) ''
              Metric.ball (0 : E) rho) := by
        simpa only [L₀, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply, CenterMap.seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually
            (hmapsJ a (Finset.mem_insert_self a s) gamma)
      have hVmetric₀ (gamma : CenterMap.LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
            (metricInput.radius (L₀.φ k)
              (CenterMap.seqCenterD hd P L₀ k (gamma.1 : Nat))) := by
        simpa only [L₀, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply, CenterMap.seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually (hVmetric gamma)
      have hVexp₀ (gamma : CenterMap.LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
            (expMapC2Radius (I := I) (X.obj (L₀.φ k)).metric
              (CenterMap.seqCenterD hd P L₀ k (gamma.1 : Nat))) := by
        simpa only [L₀, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply, CenterMap.seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually (hVexp gamma)
      have hbeta₀ : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L₀.φ k)).metric
              (beta a (ψ₀ k)) z)
            (U a) (L₀.hatSourceBall hd P r k) := by
        simpa only [L₀, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi, Function.comp_apply,
          Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall_subseq] using
          hψ₀.tendsto_atTop.eventually (hbetaU a (Finset.mem_insert_self a s))
      obtain ⟨ψ₁, hψ₁, aInf, haInf⟩ :=
        exists_atom_lim (I := I) metricInput hD P L₀ hre pb r hr hgp₀ rho
          (fun k => beta a (ψ₀ k)) (U a) (hU a (Finset.mem_insert_self a s))
          hovl₀ hUmetric₀ hUexp₀ hmaps₀ hVmetric₀ hVexp₀ hbeta₀
      let ψ := ψ₀ ∘ ψ₁
      have hψ : StrictMono ψ := hψ₀.comp hψ₁
      refine ⟨ψ, hψ, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · refine ⟨aInf, ?_⟩
        change HasAtomWeightLim (I := I) hd hD P (L₀.subseq hψ₁) hre pb r hr
          (fun k => beta i (ψ₀ (ψ₁ k))) (U i) aInf
        exact haInf
      · obtain ⟨prevInf, hprevInf⟩ := hprev i his
        refine ⟨prevInf, ?_⟩
        have hsub := hprevInf.subseq hψ₁
        change HasAtomWeightLim (I := I) hd hD P (L₀.subseq hψ₁) hre pb r hr
          (fun k => beta i (ψ₀ (ψ₁ k))) (U i) prevInf
        exact hsub

def HasAtomWeightLimOn
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalCoordinates.NormalChartFamily (I := I) X)
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (U : Set E)
    (aInf : Fin (pb.A r) → E → Real) : Prop :=
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomOn (I := I) chart hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
  (∀ gamma : Fin (pb.A r), L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U weight weightInf

theorem HasAtomWeightLimOn.of_atoms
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
    HasAtomWeightLimOn (I := I) chart hd hD P L hre pb r hr beta U aInf := by
  exact atomWeightOn_of_atoms (I := I) chart hD P L hre pb r hr beta U hU
    hcoverU aInf hdead hatom hatomSmooth hatomInfSmooth

theorem HasAtomWeightLimOn.subseq
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (h : HasAtomWeightLimOn (I := I) chart hd hD P L hre pb r hr beta U aInf)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasAtomWeightLimOn (I := I) chart hd hD P (L.subseq hψ) hre pb r hr
      (fun k => beta (ψ k)) U aInf := by
  classical
  dsimp only [HasAtomWeightLimOn] at h ⊢
  rcases h with
    ⟨hdead, hatomSmooth, hatomInfSmooth, hatomConvergence,
      hweightSmooth, hweightInfSmooth, hweightConvergence⟩
  refine ⟨hdead, ?_, hatomInfSmooth, ?_, ?_, hweightInfSmooth, ?_⟩
  · intro k
    simpa only [seqAtomOn_subseq] using hatomSmooth (ψ k)
  · simpa only [seqAtomOn_subseq] using hatomConvergence.comp_subseq hψ
  · intro k
    simpa only [seqAtomOn_subseq] using hweightSmooth (ψ k)
  · simpa only [seqAtomOn_subseq] using hweightConvergence.comp_subseq hψ

theorem HasAtomWeightLimOn.weight_ne_tail
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart hd hD P L hre pb r hr beta U aInf)
    {z : E} (hz : z ∈ U) {gamma : Fin (pb.A r)}
    (hweight : CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw
          (seqAtomOn (I := I) chart hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomOn (I := I) chart
            hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 := by
  dsimp only [HasAtomWeightLimOn] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  exact
    ((tendsto_pi_nhds.mp (Analysis.Calculus.MapConvergence.tendsto_of_cInf hweightConvergence hz)) gamma).eventually_ne
      hweight

theorem HasAtomWeightLimOn.raw_weightDataOn
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart
      hd hD P L hre pb r hr beta U aInf)
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)) :
    CenterOfMass.Average.centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  classical
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw
        (seqAtomOn (I := I) chart hd hD P L pb r beta i0 k)
        (fun target => seqAtomOn (I := I) chart
          hd hD P L pb r beta target k)
        i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    CenterOfMass.Average.Weights.rawWeights (CenterOfMass.Average.Weights.cutRaw (aInf i0) aInf i0) z gamma
  have hstage : ∀ᶠ k in Filter.atTop,
      CenterOfMass.Average.centerAverage.WeightDataOn
        (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)
        (fun gamma : Fin (pb.A r) => L.hatBall hd D P pb r k gamma)
        (CenterOfMass.Average.Weights.rawWeights
          (CenterOfMass.Average.Weights.cutRaw (seqAtom hd hD P L pb r k i0)
            (seqAtom hd hD P L pb r k) i0)) := by
    exact Filter.Eventually.of_forall fun k =>
      seqWeights_weightDataOn hd hD P L pb r k i0 Set.Subset.rfl
  dsimp only [HasAtomWeightLimOn] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hconv (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      Filter.Tendsto (fun k => weight k z gamma) Filter.atTop
        (nhds (weightInf z gamma)) := by
    simpa only [weight, weightInf] using
      (tendsto_pi_nhds.mp (Analysis.Calculus.MapConvergence.tendsto_of_cInf hweightConvergence hz)) gamma
  have hnonneg (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      0 ≤ weightInf z gamma := by
    apply ge_of_tendsto (hconv z hz gamma)
    filter_upwards [hcoverU, hstage] with k hmap hdata
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change 0 ≤ CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
        ((chart (L.φ k) (beta k)).hom z) gamma
    exact hdata.nonneg ((chart (L.φ k) (beta k)).hom z) (hmap hz) gamma
  have hsum (z : E) (hz : z ∈ U) : ∑ gamma, weightInf z gamma = 1 := by
    have hsumConvergence : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (∑ gamma, weightInf z gamma)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => hconv z hz gamma
    have hsumStage : ∀ᶠ k in Filter.atTop, ∑ gamma, weight k z gamma = 1 := by
      filter_upwards [hcoverU, hstage] with k hmap hdata
      let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
      let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      change (∑ gamma, CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
          ((chart (L.φ k) (beta k)).hom z) gamma) = 1
      exact hdata.sum_one ((chart (L.φ k) (beta k)).hom z) (hmap hz)
    have hsumOne : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (1 : Real)) :=
      tendsto_const_nhds.congr' (hsumStage.mono fun _ hk => hk.symm)
    exact tendsto_nhds_unique hsumConvergence hsumOne
  change CenterOfMass.Average.centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ) weightInf
  refine
    { nonneg := hnonneg
      pos := ?_
      sum_one := hsum
      active_mem := ?_ }
  · intro z hz
    by_contra hpos
    have hle : ∀ gamma, weightInf z gamma ≤ 0 := by
      intro gamma
      exact le_of_not_gt (fun hgt => hpos ⟨gamma, hgt⟩)
    have hsumNonpos : ∑ gamma, weightInf z gamma ≤ 0 :=
      Finset.sum_nonpos fun gamma _ => hle gamma
    rw [hsum z hz] at hsumNonpos
    norm_num at hsumNonpos
  · intro _z _hz _gamma _hweight
    exact Set.mem_univ _

theorem HasAtomWeightLimOn.weightDataOn
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart
      hd hD P L hre pb r hr beta U aInf)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (L.hatSourceBall hd P r k)) :
    CenterOfMass.Average.centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  have hinner := L.innerBall_cover hd hD P hre pb r
  have hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma) := by
    filter_upwards [hsource, hinner] with k hmap hcover
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    intro z hz
    apply hcover
    simpa only [Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall] using hmap hz
  exact hlim.raw_weightDataOn hcoverU

theorem HasAtomWeightLimOn.binter_of_weight
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalCoordinates.NormalChartFamily (I := I) X}
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : Covering.GoodCovering.Sequence.NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart
      hd hD P L hre pb r hr beta U aInf)
    (alpha gamma : Fin (pb.A r)) {z : E} (hz : z ∈ U)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun w => (chart (L.φ k) (beta k)).hom w)
        U (L.hatBall hd D P pb r k alpha))
    (hweight : CenterOfMass.Average.Weights.rawWeights
      (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      Covering.GoodCovering.Sequence.BInter hd D P L.lamInf (alpha : Nat) (gamma : Nat) (L.φ k) := by
  dsimp only [HasAtomWeightLimOn] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hweightTendsto : Tendsto
      (fun k => CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw
          (seqAtomOn (I := I) chart hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomOn (I := I) chart
            hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma)
      Filter.atTop
      (𝓝 (CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
        z gamma)) :=
    (tendsto_pi_nhds.mp (Analysis.Calculus.MapConvergence.tendsto_of_cInf hweightConvergence hz)) gamma
  have hweightEventually : ∀ᶠ k in Filter.atTop,
      CenterOfMass.Average.Weights.rawWeights
        (CenterOfMass.Average.Weights.cutRaw
          (seqAtomOn (I := I) chart hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomOn (I := I) chart
            hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 :=
    hweightTendsto.eventually_ne hweight
  filter_upwards [hsource, hweightEventually] with k hsourceK hweightK
  exact L.binter_of_mem_hat hd hD P pb r k (hsourceK hz)
    (seqAtom_mem_hat hd hD P L pb r k gamma (by
      simpa only [seqAtomOn] using
        (CenterOfMass.Average.Weights.num_ne_of_cut_ne (CenterOfMass.Average.Weights.num_ne_of_raw_ne hweightK))))


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights

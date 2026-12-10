module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Partition.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Source.ChartConvergence
public import DifferentialGeometry.Topology.Compactness.Support

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData


open Filter Set _root_.Bundle _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]



noncomputable def hatSourceBall (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (r : Real) (n : Nat) :
    Set (X.obj (L.φ n)).M :=
  letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
  Metric.closedBall (X.obj (L.φ n)).basepoint r

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
@[simp] theorem hatSourceBall_subseq
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (r : Real) (n : Nat) {ψ : Nat -> Nat} (hψ : StrictMono ψ) :
    NetLimitData.hatSourceBall (I := I) (X := X) hd P (L.subseq hψ) r n =
      NetLimitData.hatSourceBall (I := I) (X := X) hd P L r (ψ n) := rfl

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem hatSource_nhds
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    {R s : Real} (n : Nat) (hRs : R < s)
    {x : (X.obj (L.φ n)).M}
    (hx : x ∈ hatSourceBall (I := I) (X := X) hd P L R n) :
    letI : TopologicalSpace (X.obj (L.φ n)).M :=
      (X.obj (L.φ n)).topology
    hatSourceBall (I := I) (X := X) hd P L s n ∈ nhds x := by
  let Y := X.obj (L.φ n)
  let : TopologicalSpace Y.M := Y.topology
  have hopen :
      @IsOpen Y.M Y.topology
        (letI : MetricSpace Y.M := (P (L.φ n)).ms
         Metric.ball Y.basepoint s) := by
    have hb :
        @IsOpen Y.M
          (P (L.φ n)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (letI : MetricSpace Y.M := (P (L.φ n)).ms
           Metric.ball Y.basepoint s) := by
      let : MetricSpace Y.M := (P (L.φ n)).ms
      exact Metric.isOpen_ball
    rw [CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq Y (P (L.φ n))] at hb
    exact hb
  have hxopen :
      x ∈ (letI : MetricSpace Y.M := (P (L.φ n)).ms
        Metric.ball Y.basepoint s) := by
    let : MetricSpace Y.M := (P (L.φ n)).ms
    exact Metric.closedBall_subset_ball hRs
      (by simpa only [hatSourceBall] using hx)
  refine mem_of_superset (hopen.mem_nhds hxopen) ?_
  intro y hy
  let : MetricSpace Y.M := (P (L.φ n)).ms
  simpa only [hatSourceBall] using (Metric.ball_subset_closedBall hy)

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem hatSourceCompact
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (r : Real) (n : Nat) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    IsCompact (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n) := by
  let : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
  have : ProperSpace (X.obj (L.φ n)).M := (P (L.φ n)).proper
  have htop := CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq (X.obj (L.φ n)) (P (L.φ n))
  have hcompact :
      @IsCompact (X.obj (L.φ n)).M
        (P (L.φ n)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n) := by
    simpa [NetLimitData.hatSourceBall] using
      (isCompact_closedBall (X.obj (L.φ n)).basepoint r)
  rw [← htop]
  exact hcompact

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem sourceComplete
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (n : Nat) (hX : CheegerGromov.Pointed.SeqMetricComplete (I := I) X) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ n)).M
    letI : T3Space (X.obj (L.φ n)).M := inferInstance
    letI : RiemannianBundle
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.inner,
        (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : EMetricSpace (X.obj (L.φ n)).M :=
      EMetricSpace.ofRiemannianMetric I (X.obj (L.φ n)).M
    CompleteSpace (X.obj (L.φ n)).M := by
  have h := CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj (L.φ n)) (hX.complete (L.φ n))
  simpa using h

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem hatBallInCompact
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (k : Nat) (gamma : Fin (pb.A r)) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    exists K : Set (X.obj (L.φ k)).M, IsCompact K ∧
      (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
        (P := P) (L := L) (pb := pb) (r := r) (k := k) (γ := gamma) :
        Set (X.obj (L.φ k)).M) ⊆ K := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have : ProperSpace (X.obj (L.φ k)).M := (P (L.φ k)).proper
  have htop := CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq (X.obj (L.φ k)) (P (L.φ k))
  cases hcenter : seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none =>
      refine ⟨∅, isCompact_empty, ?_⟩
      intro x hx
      simp [NetLimitData.hatBall, hcenter] at hx
  | some c =>
      refine ⟨Metric.closedBall c (4 * L.lamInf (gamma : Nat)), ?_, ?_⟩
      · have hcompact :
            @IsCompact (X.obj (L.φ k)).M
              (P (L.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
              (Metric.closedBall c (4 * L.lamInf (gamma : Nat))) := by
          simpa using (isCompact_closedBall c (4 * L.lamInf (gamma : Nat)))
        rw [← htop]
        exact hcompact
      · intro x hx
        have hdist : dist x c < 4 * L.lamInf (gamma : Nat) := by
          simpa [NetLimitData.hatBall, hcenter, Metric.mem_ball] using hx
        simpa [Metric.mem_closedBall] using le_of_lt hdist

noncomputable def hatSourceCage (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat) (gamma : Fin (pb.A r)) :
    Set (X.obj (L.φ n)).M :=
  letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  closure
    (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ∩
      (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
        (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
        Set (X.obj (L.φ n)).M))

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
@[simp] theorem hatSourceCage_subseq
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat) (gamma : Fin (pb.A r))
    {ψ : Nat -> Nat} (hψ : StrictMono ψ) :
    NetLimitData.hatSourceCage (I := I) (X := X) hd P (L.subseq hψ) pb r n gamma =
      NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r (ψ n) gamma := by
  simp [hatSourceCage]
  rfl

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem hat_source_cage_compact_and_covers_ball_intersection
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat) (gamma : Fin (pb.A r)) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    IsCompact (NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma) ∧
      (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ∩
        (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
          (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
          Set (X.obj (L.φ n)).M)) ⊆
        NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let S : Set (X.obj (L.φ n)).M :=
    NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n
  let H : Set (X.obj (L.φ n)).M :=
    NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
      (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma)
  have hScompact : IsCompact S := by
    simpa [S] using
      NetLimitData.hatSourceCompact (I := I) (X := X) hd P L r n
  have hsupport := DifferentialGeometry.Topology.isCompact_closure_support
    (support := S ∩ H) (cage := S) (f := id) (V := Set.univ)
    hScompact inter_subset_left continuousOn_id isClosed_univ (fun _ _ => Set.mem_univ _)
  refine ⟨?_, ?_⟩
  · simpa [NetLimitData.hatSourceCage, S, H] using hsupport.1
  · simpa [NetLimitData.hatSourceCage, S, H] using
      (subset_closure : S ∩ H ⊆ closure (S ∩ H))

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem hatCageCompact
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    forall gamma : Fin (pb.A r),
      IsCompact (NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma) := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  intro gamma
  exact (NetLimitData.hat_source_cage_compact_and_covers_ball_intersection (I := I) (X := X) hd P L pb r n gamma).1

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem hatCageSub
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    forall gamma : Fin (pb.A r),
      (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ∩
        (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
          (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
          Set (X.obj (L.φ n)).M)) ⊆
        NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  intro gamma
  exact (NetLimitData.hat_source_cage_compact_and_covers_ball_intersection (I := I) (X := X) hd P L pb r n gamma).2

omit [Module.Finite ℝ E] in
omit [CompleteSpace E] in
theorem hatCageInClosed
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat) (gamma : Fin (pb.A r))
    {c : (X.obj (L.φ n)).M}
    (hc : seqCenter hd D P (L.φ n) (gamma : Nat) = some c) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
    NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
      Metric.closedBall c (4 * L.lamInf (gamma : Nat)) := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
  have htop := CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq (X.obj (L.φ n)) (P (L.φ n))
  have hclosed :
      @IsClosed (X.obj (L.φ n)).M (X.obj (L.φ n)).topology
        (Metric.closedBall c (4 * L.lamInf (gamma : Nat))) := by
    have hclosed_metric :
        @IsClosed (X.obj (L.φ n)).M
          (P (L.φ n)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (Metric.closedBall c (4 * L.lamInf (gamma : Nat))) := by
      simpa using
        (Metric.isClosed_closedBall :
          @IsClosed (X.obj (L.φ n)).M
            (P (L.φ n)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (Metric.closedBall c (4 * L.lamInf (gamma : Nat))))
    rw [← htop]
    exact hclosed_metric
  have hsub :
      (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ∩
        (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
          (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
          Set (X.obj (L.φ n)).M)) ⊆
        Metric.closedBall c (4 * L.lamInf (gamma : Nat)) := by
    intro x hx
    have hdist : dist x c < 4 * L.lamInf (gamma : Nat) := by
      simpa [NetLimitData.hatBall, hc, Metric.mem_ball] using hx.2
    simpa [Metric.mem_closedBall] using le_of_lt hdist
  simpa [NetLimitData.hatSourceCage] using closure_minimal hsub hclosed

omit [Module.Finite ℝ E] in
theorem hat_source_cage_subset_normalChartAt_source_of_ball
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M) (gamma : Fin (pb.A r))
    (hcenter : seqCenter hd D P (L.φ n) (gamma : Nat) = some (center gamma))
    (hball :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      Metric.closedBall (center gamma) (4 * L.lamInf (gamma : Nat)) ⊆
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)).source) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
      (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
        (center gamma)).source := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
  exact
    (NetLimitData.hatCageInClosed (I := I) (X := X) hd P L pb r n gamma hcenter).trans
      hball

omit [Module.Finite ℝ E] in
theorem hat_source_cage_subset_normalChartAt_source_of_radius
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M) (gamma : Fin (pb.A r))
    (hcenter : seqCenter hd D P (L.φ n) (gamma : Nat) = some (center gamma))
    (hR :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      4 * L.lamInf (gamma : Nat) <
        Exponential.GaussLemma.metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric (center gamma)) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
      (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
        (center gamma)).source := by
  exact
    NetLimitData.hat_source_cage_subset_normalChartAt_source_of_ball (X := X) hd P L pb r n center gamma
      hcenter
      (Gluing.Source.closedBall_subset_normalChartAt_source_of_radius (I := I) (Y := X.obj (L.φ n)) (P := P (L.φ n)) hR)

omit [Module.Finite ℝ E] in
theorem hat_source_cage_subset_normalChartAt_source
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M)
    (hR :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r), forall c : (X.obj (L.φ n)).M,
        seqCenter hd D P (L.φ n) (gamma : Nat) = some c ->
          c = center gamma ∧
            4 * L.lamInf (gamma : Nat) <
              Exponential.GaussLemma.metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric c) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    forall gamma : Fin (pb.A r),
      NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)).source := by
  intro gamma
  cases hc : seqCenter hd D P (L.φ n) (gamma : Nat) with
  | none =>
      simp [NetLimitData.hatSourceCage, NetLimitData.hatBall, hc]
  | some c =>
      rcases hR gamma c hc with ⟨rfl, hrad⟩
      exact NetLimitData.hat_source_cage_subset_normalChartAt_source_of_radius (I := I) (X := X) hd P L pb r n center
        gamma hc hrad

omit [Module.Finite ℝ E] in
theorem exists_compact_source_cages_for_weight_support
    [FiniteDimensional Real E]
    (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (n : Nat)
    {s : Set (X.obj (L.φ n)).M} {ι : Type*}
    (mu : (X.obj (L.φ n)).M -> ι -> Real)
    (center : ι -> (X.obj (L.φ n)).M)
    (sourceCage : ι -> Set (X.obj (L.φ n)).M)
    (U V' : ι -> Set E)
    (Binf : ι -> E -> E)
    (hCageCompact :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      forall gamma : ι, IsCompact (sourceCage gamma))
    (hSupportCage :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      forall gamma : ι, forall x : (X.obj (L.φ n)).M,
        x ∈ s ->
        mu x gamma ≠ 0 -> x ∈ sourceCage gamma)
    (hsrc :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : ι,
        sourceCage gamma ⊆
          (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
            (center gamma)).source)
    (hBcont : forall gamma : ι, ContinuousOn (Binf gamma) (U gamma))
    (hKU :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : ι,
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            sourceCage gamma ⊆
          U gamma)
    (hV'closed : forall gamma : ι, IsClosed (V' gamma))
    (hSupportV :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : ι, forall x : (X.obj (L.φ n)).M,
        x ∈ s ->
        mu x gamma ≠ 0 ->
          Binf gamma
              ((NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
                (center gamma)) x) ∈ V' gamma) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    ∃ sourceK : ι -> Set (X.obj (L.φ n)).M,
      (forall gamma : ι, IsCompact (sourceK gamma)) ∧
      (forall gamma : ι, forall x : (X.obj (L.φ n)).M,
        x ∈ s ->
        mu x gamma ≠ 0 -> x ∈ sourceK gamma) ∧
      (forall gamma : ι, sourceK gamma ⊆
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)).source) ∧
      (forall gamma : ι,
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) '' sourceK gamma ⊆ U gamma) ∧
      (forall gamma : ι, forall v : E,
        v ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) '' sourceK gamma -> Binf gamma v ∈ V' gamma) := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let sourceBall : Set (X.obj (L.φ n)).M := s
  let chart : ι -> (X.obj (L.φ n)).M -> E := fun gamma =>
    NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
      (center gamma)
  let support : ι -> Set (X.obj (L.φ n)).M := fun gamma =>
    {x | x ∈ sourceBall ∧ mu x gamma ≠ 0}
  let sourceK : ι -> Set (X.obj (L.φ n)).M := fun gamma =>
    closure (support gamma)
  have hK (gamma : ι) : IsCompact (sourceK gamma) ∧
      sourceK gamma ⊆ sourceCage gamma ∧
      ∀ x ∈ sourceK gamma, Binf gamma (chart gamma x) ∈ V' gamma := by
    refine Topology.isCompact_closure_support (hCageCompact gamma) ?_ ?_
      (hV'closed gamma) ?_
    · intro x hx
      exact hSupportCage gamma x hx.1 hx.2
    · have hchart : ContinuousOn (chart gamma) (sourceCage gamma) :=
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)).contMDiffOn_toFun.continuousOn.mono (hsrc gamma)
      exact (hBcont gamma).comp' hchart (fun y hy => hKU gamma ⟨y, hy, rfl⟩)
    · intro x hx
      exact hSupportV gamma x hx.1 hx.2
  refine ⟨sourceK, ?_, ?_, ?_, ?_, ?_⟩
  · intro gamma
    exact (hK gamma).1
  · intro gamma x hx hmu
    exact subset_closure ⟨hx, hmu⟩
  · intro gamma x hx
    exact hsrc gamma ((hK gamma).2.1 hx)
  · intro gamma v hv
    rcases hv with ⟨x, hx, rfl⟩
    exact hKU gamma ⟨x, (hK gamma).2.1 hx, rfl⟩
  · intro gamma v hv
    rcases hv with ⟨x, hx, rfl⟩
    exact (hK gamma).2.2 x hx




end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData

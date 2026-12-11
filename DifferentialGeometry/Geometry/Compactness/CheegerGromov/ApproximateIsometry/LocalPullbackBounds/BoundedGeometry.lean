module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Convergence.Support
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.DistanceComparison
public import DifferentialGeometry.Topology.MetricSpace.BallPersistence

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData


open Set Filter _root_.Topology
open _root_.Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [CompleteSpace E] in
theorem source_stay
    (inp : Gluing.MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) {R S eta : Real}
    (hRS : R < S) (heta : 0 < eta)
    (kn : Nat → Nat) (z : Nat → E) (zInf : E)
    (hzconv : Tendsto z atTop (𝓝 zInf))
    (hbuffer : ∀ n, Metric.closedBall (z n) eta ⊆ interior (C0 alpha))
    (hsource : ∀ n,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      (d.chart (Lphi.φ (kn n))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom (z n) ∈
          Lphi.hatSourceBall inp.decay P R (kn n)) :
    ∃ q : Real, 0 < q ∧
      let V := Metric.ball zInf q
      let W := Metric.ball zInf (2 * q)
      IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ W ∧
        W ⊆ interior (C0 alpha) ∧
        ∀ᶠ n in atTop,
          let Lphi := L.subseq hphi
          let Yk := X.obj (Lphi.φ (kn n))
          letI : TopologicalSpace Yk.M := Yk.topology
          letI : ChartedSpace H Yk.M := Yk.charted
          letI : IsManifold I ∞ Yk.M := Yk.smooth
          letI : T2Space Yk.M := Yk.t2
          letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
          letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
          Set.MapsTo
            (d.chart (Lphi.φ (kn n))
              (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
            W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
  classical
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
  have hIntU : interior (C0 alpha) ⊆ U alpha :=
    interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
  let Lphi := L.subseq hphi
  let chi : ∀ n, E → (X.obj (Lphi.φ (kn n))).M := fun n =>
    let Yk := X.obj (Lphi.φ (kn n))
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    (d.chart (Lphi.φ (kn n))
      (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
  let y0 : ∀ n, (X.obj (Lphi.φ (kn n))).M := fun n =>
    (X.obj (Lphi.φ (kn n))).basepoint
  let : ∀ n, PseudoMetricSpace ((X.obj (Lphi.φ (kn n))).M) := fun n =>
    (P (Lphi.φ (kn n))).ms.toPseudoMetricSpace
  have hsource' : ∀ n, dist (chi n (z n)) (y0 n) ≤ R := by
    intro n
    let Yk := X.obj (Lphi.φ (kn n))
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    simpa only [chi, y0, Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall, Metric.mem_closedBall, Lphi, Yk] using hsource n
  have hLip : ∀ n x y, x ∈ Metric.closedBall (z n) eta →
      y ∈ Metric.closedBall (z n) eta →
      dist (chi n x) (chi n y) ≤ Real.sqrt 2 * dist x y := by
    intro n x y hx hy
    let Yk := X.obj (Lphi.φ (kn n))
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    let ck := Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
    let chiK := d.chart (Lphi.φ (kn n)) ck
    obtain ⟨hRad, _hMaps⟩ :=
      hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf (kn n) alpha
    have hEquiv : chiK.MetricEquivOn Yk.metric (U alpha) := by
      intro v hv xi
      exact d.metric_equiv (Lphi.φ (kn n)) ck v (hRad hv) xi
    have hUsrc : U alpha ⊆ chiK.hom.source := by
      intro v hv
      exact chiK.ball_subset (hRad hv)
    have hseg : segment ℝ x y ⊆ U alpha :=
      ((convex_closedBall (z n) eta).segment_subset hx hy).trans
        ((hbuffer n).trans hIntU)
    have hman := CheegerGromov.NormalCoordinates.hom_dist_le
      (J := I) Yk (P (Lphi.φ (kn n))) chiK hEquiv hUsrc hseg
    simpa only [chi, chiK, ck, Lphi, Yk] using hman
  obtain ⟨q, hq, hWint, hstay⟩ :=
    @DifferentialGeometry.Topology.eventually_mapsTo_closedBall_of_tendsto
      E _ (fun n => (X.obj (Lphi.φ (kn n))).M)
      (fun n => (P (Lphi.φ (kn n))).ms.toPseudoMetricSpace)
      (C0 alpha) chi z zInf y0 R S eta heta hzconv hbuffer hLip hsource' hRS
  refine ⟨q, hq, Metric.isOpen_ball, ?_, ?_, hWint, ?_⟩
  · rw [closure_ball zInf hq.ne']
    exact isCompact_closedBall zInf q
  · rw [closure_ball zInf hq.ne']
    exact Metric.closedBall_subset_ball (by linarith)
  · simpa only [chi, y0, Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall, Lphi] using hstay


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricConvergence.StageJet
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import DifferentialGeometry.Topology.MetricSpace.BallPersistence

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace ApproximateIsometry.LocalPullbackBounds

open Set Filter _root_.Topology
open _root_.Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem mapDerivNorm_tri
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {f g h : E → F} {x : E} (j : Nat)
    (hf : ContDiffAt Real (∞ : WithTop ℕ∞) f x)
    (hg : ContDiffAt Real (∞ : WithTop ℕ∞) g x)
    (hh : ContDiffAt Real (∞ : WithTop ℕ∞) h x) :
    Analysis.Calculus.MapConvergence.mapDerivNorm j f h x ≤ Analysis.Calculus.MapConvergence.mapDerivNorm j f g x + Analysis.Calculus.MapConvergence.mapDerivNorm j h g x := by
  have hfun : (fun y ↦ f y - h y) =
      (fun y ↦ f y - g y) - (fun y ↦ h y - g y) := by
    funext y
    simp only [Pi.sub_apply]
    abel
  rw [Analysis.Calculus.MapConvergence.mapDerivNorm, hfun, iteratedFDeriv_sub_apply
    ((hf.sub hg).of_le (by exact_mod_cast le_top))
    ((hh.sub hg).of_le (by exact_mod_cast le_top))]
  exact norm_sub_le _ _

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergence.source_stay
    (inp : Gluing.MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (hdata : Gluing.CenterMap.Convergence.HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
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
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (z n) ∈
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
            (NormalCoordinates.normalChartAt (I := I) Yk.metric
              (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
            W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
  classical
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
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
    (NormalCoordinates.normalChartAt (I := I) Yk.metric
      (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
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
    simpa only [chi, y0, Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall, Metric.mem_closedBall, Lphi, Yk]
      using hsource n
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
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric ck
    obtain ⟨hRad, hExp, _hMaps⟩ :=
      hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf (kn n) alpha
    have hEquiv : NormalCoordinates.Metric.NormalCoordMetricEquivOn (I := I) Yk ck (U alpha) := by
      intro v hv xi
      exact inp.normalBounds.metric_equiv (Lphi.φ (kn n)) ck v (hRad hv) xi
    have hUtgt : U alpha ⊆ chiK.target := by
      intro v hv
      have hvBall := hExp hv
      rw [Metric.mem_ball, dist_zero_right] at hvBall
      change v ∈ (NormalCoordinates.expMapDiffeo (I := I) Yk.metric ck).source
      apply Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Yk.metric ck
      exact hvBall
    have hseg : segment ℝ x y ⊆ U alpha :=
      ((convex_closedBall (z n) eta).segment_subset hx hy).trans
        ((hbuffer n).trans hIntU)
    have hman := NormalCoordinates.Metric.NormalCoordMetricEquivOn.symm_dist_le
      (I := I) Yk (P (Lphi.φ (kn n))) hEquiv hUtgt hseg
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

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.HasStageJetConvergence.pb_buf_tail
    (inp : Gluing.MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (gInf : Gluing.CenterMap.LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : Gluing.StageComparison.HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) {R S eta : Real}
    (hRS : R < S) (hSr : S < r) (heta : 0 < eta)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    let Lphi := L.subseq hphi
    let A : Nat → Nat → E → E := fun k l z ↦
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      chiL (Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
    let B : Nat → E → (E →L[Real] E →L[Real] Real) := fun l ↦
      NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj (Lphi.φ l))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    let Q : Nat → Nat → E → (E →L[Real] E →L[Real] Real) :=
      fun k l z ↦ _root_.DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm
        (B l (A k l z), fderiv Real (A k l) z)
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ z : E,
      Metric.closedBall z eta ⊆ interior (C0 alpha) →
      let Yk := X.obj (Lphi.φ k)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k →
        Analysis.Calculus.MapConvergence.mapDerivNorm j (Q k l) (B k) z ≤ eps := by
  classical
  let : NormedAddCommGroup (E →L[Real] Real) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace Real (E →L[Real] Real) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace Real (E →L[Real] E →L[Real] Real) :=
    ContinuousLinearMap.toNormedSpace
  dsimp only
  let Lphi := L.subseq hphi
  let A : Nat → Nat → E → E := fun k l z ↦
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
      (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    chiL (Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
  let B : Nat → E → (E →L[Real] E →L[Real] Real) := fun l ↦
    NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj (Lphi.φ l))
      (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let Q : Nat → Nat → E → (E →L[Real] E →L[Real] Real) :=
    fun k l z ↦ _root_.DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm
      (B l (A k l z), fderiv Real (A k l) z)
  change ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ z : E,
    Metric.closedBall z eta ⊆ interior (C0 alpha) →
    let Yk := X.obj (Lphi.φ k)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k →
      Analysis.Calculus.MapConvergence.mapDerivNorm j (Q k l) (B k) z ≤ eps
  rcases hstage with ⟨hdata, hmetric, hjets, hbase⟩
  obtain ⟨hUopen, hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  have hIntU : interior (C0 alpha) ⊆ U alpha :=
    interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
  by_contra htail
  push Not at htail
  choose k hk l hl j hj z hbuffer hrest using htail
  have hrest' : ∀ n,
      let Yk := X.obj (Lphi.φ (k n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (k n))).ms
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))
      chiK.symm (z n) ∈ Lphi.hatSourceBall inp.decay P R (k n) ∧
        eps < Analysis.Calculus.MapConvergence.mapDerivNorm (j n) (Q (k n) (l n)) (B (k n)) (z n) := by
    intro n
    have hn := hrest n
    dsimp only at hn ⊢
    push Not at hn
    exact hn
  have hsource : ∀ n,
      let Yk := X.obj (Lphi.φ (k n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (k n))).ms
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))
      chiK.symm (z n) ∈ Lphi.hatSourceBall inp.decay P R (k n) :=
    fun n ↦ (hrest' n).1
  have hbad : ∀ n,
      eps < Analysis.Calculus.MapConvergence.mapDerivNorm (j n) (Q (k n) (l n)) (B (k n)) (z n) :=
    fun n ↦ (hrest' n).2
  have hzC0 : ∀ n, z n ∈ C0 alpha := by
    intro n
    exact interior_subset (hbuffer n (Metric.mem_closedBall_self heta.le))
  obtain ⟨zInf, _hzInf, ψ, hψ, hzconv⟩ :=
    hC0compact.tendsto_subseq hzC0
  let kn : Nat → Nat := fun n ↦ k (ψ n)
  let ln : Nat → Nat := fun n ↦ l (ψ n)
  let zn : Nat → E := fun n ↦ z (ψ n)
  have hkn : Tendsto kn atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hψ.tendsto_atTop
  have hln : Tendsto ln atTop atTop :=
    (tendsto_atTop_mono hl tendsto_id).comp hψ.tendsto_atTop
  have hzn : Tendsto zn atTop (𝓝 zInf) := by
    change Tendsto (z ∘ ψ) atTop _
    exact hzconv
  have hbuffer' : ∀ n, Metric.closedBall (zn n) eta ⊆
      interior (C0 alpha) := fun n ↦ hbuffer (ψ n)
  have hsource' : ∀ n,
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n) ∈
          Lphi.hatSourceBall inp.decay P R (kn n) := by
    intro n
    simpa only [kn, zn, Lphi] using hsource (ψ n)
  obtain ⟨q, hq, hVopen, hVcompact, hVW, hWint, hstay⟩ :=
    hdata.source_stay inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
      alpha hRS heta kn zn zInf hzn hbuffer' hsource'
  let V : Set E := Metric.ball zInf q
  let W : Set E := Metric.ball zInf (2 * q)
  have hstay' : ∀ᶠ n in atTop,
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      Set.MapsTo
        (NormalCoordinates.normalChartAt (I := I) Yk.metric
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm
        W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
    simpa only [V, W, Lphi] using hstay
  have hQconv : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
      (fun n ↦ Q (kn n) (ln n)) (gInf alpha) := by
    simpa only [V, W, Q, B, A, Lphi] using
      Gluing.StageComparison.HasStageJetConvergence.pb_convergence (I := I) inp P L hr phi hphi
        U C0 C1 aInf Jinf Jbarinf gInf
        ⟨hdata, hmetric, hjets, hbase⟩ S hSr alpha V W hVopen hVcompact
        hVW hWint kn ln hkn hln hstay'
  let K : Set E := Metric.closedBall zInf (q / 2)
  have hKcompact : IsCompact K := isCompact_closedBall zInf (q / 2)
  have hKV : K ⊆ V := by
    exact Metric.closedBall_subset_ball (by linarith)
  obtain ⟨hC1D, hgInf, hBconv, _hgEquiv⟩ := hmetric alpha
  have hKC1 : K ⊆ C1 alpha := by
    exact hKV.trans (subset_closure.trans (hVW.trans (hWint.trans
      (interior_subset.trans (hC01.trans interior_subset)))))
  have hKD : K ⊆ Metric.ball (0 : E)
      (inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1)) :=
    hKC1.trans hC1D
  have hGconv : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1)))
      (fun n ↦ B (kn n)) (gInf alpha) := by
    simpa only [B, Lphi] using hBconv.comp_tendsto_atTop hkn
  obtain ⟨NQ, hNQ⟩ := hQconv K hKcompact hKV p (eps / 2) (by positivity)
  obtain ⟨NG, hNG⟩ := hGconv K hKcompact hKD p (eps / 2) (by positivity)
  obtain ⟨Nz, hNz⟩ := Metric.tendsto_atTop.1 hzn (q / 2) (by positivity)
  obtain ⟨Njet, hNjet⟩ := hjets S hSr 0 (eta / 2) (by positivity)
  let n := max (max NQ NG) (max Nz Njet)
  have hnQ : NQ ≤ n := (le_max_left NQ NG).trans (le_max_left _ _)
  have hnG : NG ≤ n := (le_max_right NQ NG).trans (le_max_left _ _)
  have hnZ : Nz ≤ n := (le_max_left Nz Njet).trans (le_max_right _ _)
  have hnJet : Njet ≤ n := (le_max_right Nz Njet).trans (le_max_right _ _)
  have hnψ : n ≤ ψ n := hψ.id_le n
  have hkJet : Njet ≤ kn n := by
    exact hnJet.trans (hnψ.trans (by simpa only [kn] using hk (ψ n)))
  have hlJet : Njet ≤ ln n := by
    exact hnJet.trans (hnψ.trans (by simpa only [ln] using hl (ψ n)))
  have hznK : zn n ∈ K := by
    change dist (zn n) zInf ≤ q / 2
    exact (hNz n hnZ).le
  have hQsmall : Analysis.Calculus.MapConvergence.mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
      (gInf alpha) (zn n) ≤ eps / 2 :=
    hNQ n hnQ (j (ψ n)) (hj (ψ n)) (zn n) hznK
  have hGsmall : Analysis.Calculus.MapConvergence.mapDerivNorm (j (ψ n)) (B (kn n))
      (gInf alpha) (zn n) ≤ eps / 2 :=
    hNG n hnG (j (ψ n)) (hj (ψ n)) (zn n) hznK
  have hznInt : zn n ∈ interior (C0 alpha) :=
    hbuffer' n (Metric.mem_closedBall_self heta.le)
  have hznC0 : zn n ∈ C0 alpha := interior_subset hznInt
  have hsrcS :
      let Yk := X.obj (Lphi.φ (kn n))
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n) ∈
          Lphi.hatSourceBall inp.decay P S (kn n) := by
    dsimp only
    let Yk := X.obj (Lphi.φ (kn n))
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
    have hsrc := hsource' n
    change dist
      ((NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n))
      Yk.basepoint ≤ R at hsrc
    change dist
      ((NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).symm (zn n))
      Yk.basepoint ≤ S
    exact hsrc.trans hRS.le
  have hjet := hNjet (kn n) hkJet (ln n) hlJet alpha (zn n) hznC0
    hznInt hsrcS
  have hAcd : ContDiffAt Real (∞ : WithTop ℕ∞) (A (kn n) (ln n)) (zn n) := by
    with_unfolding_all
      exact hjet.2.1
  have hAclose : dist (A (kn n) (ln n) (zn n)) (zn n) ≤ eta / 2 := by
    let Ykn := X.obj (Lphi.φ (kn n))
    let Yln := X.obj (Lphi.φ (ln n))
    let : TopologicalSpace Ykn.M := Ykn.topology
    let : ChartedSpace H Ykn.M := Ykn.charted
    let : IsManifold I ∞ Ykn.M := Ykn.smooth
    let : T2Space (TangentBundle I Ykn.M) := Ykn.t2TangentBundle
    let : TopologicalSpace Yln.M := Yln.topology
    let : ChartedSpace H Yln.M := Yln.charted
    let : IsManifold I ∞ Yln.M := Yln.smooth
    let : T2Space (TangentBundle I Yln.M) := Yln.t2TangentBundle
    let ckn := Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
    let cln := Gluing.CenterMap.seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
    have hhom : (NormalCoordinates.c2RadiusNormalBallChart (I := I) Ykn ckn).hom (zn n) =
        (NormalCoordinates.normalChartAt (I := I) Ykn.metric ckn).symm
          (zn n) := by
      rfl
    have hinv : (NormalCoordinates.c2RadiusNormalBallChart (I := I) Yln cln).inv =
        NormalCoordinates.normalChartAt (I := I) Yln.metric cln := by
      simpa only using NormalCoordinates.c2_radius_normal_ball_chart_inv (I := I) Yln cln
    have hjet0 := hjet.2.2 0 le_rfl
    simp only [Analysis.Calculus.MapConvergence.mapDerivNorm, norm_iteratedFDeriv_zero, id_eq,
      Gluing.MetricCompactness.MetricCompactnessAssumptions.toSeedWithDivisor, NormalCoordinates.c2RadiusNormalChartFamily] at hjet0
    change ‖(NormalCoordinates.c2RadiusNormalBallChart (I := I) Yln cln).inv
        (Gluing.StageComparison.stageComparisonMap inp P Lphi r hr (kn n) (ln n)
          ((NormalCoordinates.c2RadiusNormalBallChart (I := I) Ykn ckn).hom (zn n))) - zn n‖ ≤
      eta / 2 at hjet0
    rw [hinv, hhom] at hjet0
    simpa only [dist_eq_norm, A, Ykn, Yln, ckn, cln] using hjet0
  have hAzInt : A (kn n) (ln n) (zn n) ∈ interior (C0 alpha) := by
    apply hbuffer' n
    rw [Metric.mem_closedBall]
    exact hAclose.trans (by linarith)
  have hzU : zn n ∈ U alpha := hIntU hznInt
  have hAzU : A (kn n) (ln n) (zn n) ∈ U alpha := hIntU hAzInt
  have hgeomK := hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf
    (kn n) alpha
  have hgeomL := hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf
    (ln n) alpha
  have hBksm : ContDiffOn Real (∞ : WithTop ℕ∞) (B (kn n)) (U alpha) := by
    simpa only [B, Lphi] using
      (NormalCoordinates.Metric.normal_coord_metric_cont_diff_on_exp_ball (I := I)
        (X.obj (Lphi.φ (kn n)))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).mono hgeomK.2.1
  have hBlsm : ContDiffOn Real (∞ : WithTop ℕ∞) (B (ln n)) (U alpha) := by
    simpa only [B, Lphi] using
      (NormalCoordinates.Metric.normal_coord_metric_cont_diff_on_exp_ball (I := I)
        (X.obj (Lphi.φ (ln n)))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat))).mono hgeomL.2.1
  have hGcd : ContDiffAt Real (∞ : WithTop ℕ∞) (B (kn n)) (zn n) :=
    hBksm.contDiffAt (hUopen.mem_nhds hzU)
  have hgInfCd : ContDiffAt Real (∞ : WithTop ℕ∞) (gInf alpha) (zn n) := by
    apply hgInf.contDiffAt (Metric.isOpen_ball.mem_nhds (hC1D
      (interior_subset (hC01 hznC0))))
  have hBAcd : ContDiffAt Real (∞ : WithTop ℕ∞)
      (fun w ↦ B (ln n) (A (kn n) (ln n) w)) (zn n) :=
    (hBlsm.contDiffAt (hUopen.mem_nhds hAzU)).comp (zn n) hAcd
  have hDAcd : ContDiffAt Real (∞ : WithTop ℕ∞)
      (fun w ↦ fderiv Real (A (kn n) (ln n)) w) (zn n) :=
    hAcd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
  have hQcd : ContDiffAt Real (∞ : WithTop ℕ∞)
      (Q (kn n) (ln n)) (zn n) := by
    have hpair := hBAcd.prodMk hDAcd
    have hpull := (_root_.DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm.contDiff
      (E := E) (F := E)).contDiffAt.comp (zn n) hpair
    change ContDiffAt Real (∞ : WithTop ℕ∞)
      (Analysis.Calculus.MapConvergence.pullbackForm ∘ fun x =>
        (B (ln n) (A (kn n) (ln n) x),
          fderiv Real (A (kn n) (ln n)) x)) (zn n)
    exact hpull
  have hle : Analysis.Calculus.MapConvergence.mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
      (B (kn n)) (zn n) ≤ eps := by
    calc
      Analysis.Calculus.MapConvergence.mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
          (B (kn n)) (zn n) ≤
          Analysis.Calculus.MapConvergence.mapDerivNorm (j (ψ n)) (Q (kn n) (ln n))
              (gInf alpha) (zn n) +
            Analysis.Calculus.MapConvergence.mapDerivNorm (j (ψ n)) (B (kn n))
              (gInf alpha) (zn n) :=
        mapDerivNorm_tri (j (ψ n)) hQcd hgInfCd hGcd
      _ ≤ eps / 2 + eps / 2 := add_le_add hQsmall hGsmall
      _ = eps := by ring
  have hbad' := hbad (ψ n)
  simpa only [kn, ln, zn] using (not_lt_of_ge hle hbad')

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.HasStageJetConvergence.pb_local_tail
    (inp : Gluing.MetricCompactness.MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : Gluing.CenterMap.LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) →
      Gluing.Transition.InterSlot L inp.pack r alpha → E → E)
    (gInf : Gluing.CenterMap.LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : Gluing.StageComparison.HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    {R S : Real} (hRS : R < S) (hSr : S < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    let Lphi := L.subseq hphi
    let A : Gluing.CenterMap.LiveSlot L inp.pack r → Nat → Nat → E → E :=
      fun alpha k l z ↦
        let Yk := X.obj (Lphi.φ k)
        let Yl := X.obj (Lphi.φ l)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : TopologicalSpace Yl.M := Yl.topology
        letI : ChartedSpace H Yl.M := Yl.charted
        letI : IsManifold I ∞ Yl.M := Yl.smooth
        letI : T2Space Yl.M := Yl.t2
        letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
        let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
        chiL (Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
    let B : Gluing.CenterMap.LiveSlot L inp.pack r → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha l ↦
      NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj (Lphi.φ l))
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    let Q : Gluing.CenterMap.LiveSlot L inp.pack r → Nat → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha k l z ↦
      _root_.DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm
        (B alpha l (A alpha k l z), fderiv Real (A alpha k l) z)
    ∃ eta : Gluing.CenterMap.LiveSlot L inp.pack r → Real,
      (∀ alpha, 0 < eta alpha) ∧
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
        let Yk := X.obj (Lphi.φ k)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        ∀ y ∈ Lphi.hatSourceBall inp.decay P R k,
          ∃ (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) (z : E),
            (NormalCoordinates.normalChartAt (I := I) Yk.metric
              (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z = y ∧
            Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) ∧
            ∀ j ≤ p,
              Analysis.Calculus.MapConvergence.mapDerivNorm j (Q alpha k l) (B alpha k) z ≤ eps := by
  classical
  dsimp only
  let Lphi := L.subseq hphi
  let A : Gluing.CenterMap.LiveSlot L inp.pack r → Nat → Nat → E → E :=
    fun alpha k l z ↦
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
        (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      chiL (Gluing.StageComparison.stageComparisonMap inp P Lphi r hr k l (chiK.symm z))
  let B : Gluing.CenterMap.LiveSlot L inp.pack r → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha l ↦
    NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj (Lphi.φ l))
      (Gluing.CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let Q : Gluing.CenterMap.LiveSlot L inp.pack r → Nat → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha k l z ↦
    _root_.DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm
      (B alpha l (A alpha k l z), fderiv Real (A alpha k l) z)
  change ∃ eta : Gluing.CenterMap.LiveSlot L inp.pack r → Real,
    (∀ alpha, 0 < eta alpha) ∧
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Yk := X.obj (Lphi.φ k)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      ∀ y ∈ Lphi.hatSourceBall inp.decay P R k,
        ∃ (alpha : Gluing.CenterMap.LiveSlot L inp.pack r) (z : E),
          (NormalCoordinates.normalChartAt (I := I) Yk.metric
            (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z = y ∧
          Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) ∧
          ∀ j ≤ p, Analysis.Calculus.MapConvergence.mapDerivNorm j (Q alpha k l) (B alpha k) z ≤ eps
  obtain ⟨eta, heta, hcover⟩ :=
    hstage.1.buffer_cover inp P L r hr U C0 C1 aInf Jinf Jbarinf
  have hlocal : ∀ alpha : Gluing.CenterMap.LiveSlot L inp.pack r,
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ j ≤ p, ∀ z : E,
        Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) →
        let Yk := X.obj (Lphi.φ k)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
          (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k →
          Analysis.Calculus.MapConvergence.mapDerivNorm j (Q alpha k l) (B alpha k) z ≤ eps := by
    intro alpha
    simpa only [Q, B, A, Lphi] using
      hstage.pb_buf_tail inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
        gInf alpha hRS hSr (heta alpha) p eps heps
  choose Nalpha hNalpha using hlocal
  let := Fintype.ofFinite (Gluing.CenterMap.LiveSlot L inp.pack r)
  refine ⟨eta, heta, Finset.univ.sup Nalpha, ?_⟩
  intro k hk l hl
  dsimp only
  let Yk := X.obj (Lphi.φ k)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  intro y hy
  have hyBig : y ∈ Lphi.hatSourceBall inp.decay P r k :=
    Metric.closedBall_subset_closedBall (hRS.trans hSr).le hy
  obtain ⟨alpha, z, hzy, hzbuffer⟩ := hcover k y hyBig
  let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
    (Gluing.CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  have hzy' : chiK.symm z = y := by
    with_unfolding_all
      exact hzy
  have hzSource : chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k := by
    simpa only [hzy'] using hy
  have hAlpha : Nalpha alpha ≤ Finset.univ.sup Nalpha :=
    Finset.le_sup (f := Nalpha) (Finset.mem_univ alpha)
  have hkAlpha : Nalpha alpha ≤ k := hAlpha.trans hk
  have hlAlpha : Nalpha alpha ≤ l := hAlpha.trans hl
  refine ⟨alpha, z, hzy', hzbuffer, ?_⟩
  intro j hj
  simpa only [chiK, Yk, Lphi] using
    hNalpha alpha k hkAlpha l hlAlpha j hj z hzbuffer hzSource

end ApproximateIsometry.LocalPullbackBounds
end DifferentialGeometry.Geometry.Compactness.CheegerGromov

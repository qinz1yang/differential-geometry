module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace Gluing.MappingControl

open Set _root_.Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [CompleteSpace E] in
theorem eventually_seqCenterD_distance_lt_add
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) (s : Real)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k l : Nat, N ≤ k → N ≤ l →
      ∀ alpha : CenterMap.LiveSlot L inp.pack s,
        let Lphi := L.subseq hphi
        let Yk := X.obj (Lphi.φ k)
        let Yl := X.obj (Lphi.φ l)
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
        dist (CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat)) Yl.basepoint <
          dist (CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) Yk.basepoint + eps := by
  let Lphi := L.subseq hphi
  have hrad : ∀ᶠ n in Filter.atTop, ∀ alpha : CenterMap.LiveSlot L inp.pack s,
      |Covering.GoodCovering.Sequence.seqRadius inp.decay inp.D P (Lphi.φ n) (alpha.1 : Nat) -
        L.rInf (alpha.1 : Nat)| < eps / 2 :=
    Filter.eventually_all.mpr fun alpha =>
      (Lphi.tendsto (alpha.1 : Nat)).eventually
        (Metric.ball_mem_nhds (L.rInf (alpha.1 : Nat)) (half_pos heps))
  rw [Filter.eventually_atTop] at hrad
  obtain ⟨N, hN⟩ := hrad
  refine ⟨N, ?_⟩
  intro k l hk hl alpha
  dsimp only
  let : MetricSpace (X.obj (Lphi.φ k)).M := (P (Lphi.φ k)).ms
  let : MetricSpace (X.obj (Lphi.φ l)).M := (P (Lphi.φ l)).ms
  rw [← CenterMap.seqCenterD_dist_eq inp.decay P Lphi l (alpha.1 : Nat),
    ← CenterMap.seqCenterD_dist_eq inp.decay P Lphi k (alpha.1 : Nat)]
  have hk' := abs_lt.mp (hN k hk alpha)
  have hl' := abs_lt.mp (hN l hl alpha)
  linarith

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData.mapsTo_tail
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (V U C0 C1 : CenterMap.LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : CenterMap.LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : CenterMap.LiveSlot L inp.pack s) →
      Gluing.Transition.InterSlot L inp.pack s alpha → E → E)
    (gInf : CenterMap.LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : StageComparison.HasStageJetConvergenceOn (I := I) inp P L hs phi hphi
      d.chart V U C0 C1 aInf Jinf Jbarinf gInf)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1s : R1 < s) :
    ∃ N : Nat, ∀ k l : Nat, N ≤ k → N ≤ l →
      let Lphi := L.subseq hphi
      Set.MapsTo
        (StageComparison.stageComparisonMap inp P Lphi s hs k l (chart := d.chart))
        (Lphi.hatSourceBall inp.decay P R0 k)
        (Lphi.hatSourceBall inp.decay P R1 l) := by
  classical
  rcases hstage with ⟨hdata, _hmetric, hjets, _hbase⟩
  have hraw := hdata
  dsimp only [CenterMap.Convergence.HasSupportedCenterMapConvergenceOn] at hraw
  rcases hraw with
    ⟨_hU, hU8, _hC0, _hC1, hC01, hC1U, hconvex, hzero,
      hbuffer, _hcore, hgeom, _hlim, _hweight, _htrans, _hsmooth⟩
  let Lphi := L.subseq hphi
  let lam0 := inp.decay.lambda inp.D 0
  have hlam0 : 0 < lam0 := inp.decay.lambda_pos inp.divisor_pos 0
  have hsqrt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hcoef : 0 <
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by
    positivity
  have hR0R1 : R0 < R1 := by linarith
  have hR0s : R0 < s := hR0R1.trans hR1s
  let gap := R1 - (R0 + (4 + 8 * Real.sqrt 2) * lam0)
  have hgap : 0 < gap := by
    dsimp only [gap, lam0]
    exact sub_pos.mpr hroom
  obtain ⟨eta, heta, hbuffer⟩ := hbuffer
  let epsA : CenterMap.LiveSlot L inp.pack s → Real := fun alpha =>
    min (eta alpha / 2) (gap / 8)
  have hepsA : ∀ alpha, 0 < epsA alpha := by
    intro alpha
    dsimp only [epsA]
    exact lt_min (div_pos (heta alpha) (by norm_num))
      (div_pos hgap (by norm_num))
  have hjetA : ∀ alpha : CenterMap.LiveSlot L inp.pack s,
      StageComparison.HasStageJetTail (I := I) inp P L hs phi hphi C0 R0 0
        (epsA alpha) (chart := d.chart) := fun alpha =>
    hjets R0 hR0s 0 (epsA alpha) (hepsA alpha)
  choose Njet hNjet using hjetA
  let Njets := Finset.univ.sup Njet
  obtain ⟨Nrad, hrad⟩ := eventually_seqCenterD_distance_lt_add inp P L s phi hphi
    (gap / 4) (div_pos hgap (by norm_num))
  refine ⟨max Nrad Njets, ?_⟩
  intro k l hk hl
  have hkRad : Nrad ≤ k := (le_max_left _ _).trans hk
  have hlRad : Nrad ≤ l := (le_max_left _ _).trans hl
  dsimp only
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : MetricSpace Yl.M := (P (Lphi.φ l)).ms
  let F := StageComparison.stageComparisonMap inp P Lphi s hs k l (chart := d.chart)
  intro x hx
  have hxLarge : x ∈ Lphi.hatSourceBall inp.decay P s k :=
    Metric.closedBall_subset_closedBall hR0s.le
      (by simpa only [Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall, Yk] using hx)
  obtain ⟨alpha, z, hzx, hzbuffer⟩ := hbuffer k x hxLarge
  have hzSelf : z ∈ Metric.closedBall z (eta alpha) := by
    simpa only [Metric.mem_closedBall, dist_self] using (heta alpha).le
  have hzInt : z ∈ interior (C0 alpha) := hzbuffer hzSelf
  have hzC0 : z ∈ C0 alpha := interior_subset hzInt
  have hzU : z ∈ U alpha :=
    hC1U alpha (interior_subset (hC01 alpha hzC0))
  let ck := CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let cl := CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := d.chart (Lphi.φ k) ck
  let chiL := d.chart (Lphi.φ l) cl
  have hxEq : chiK.hom z = x := by
    simpa only [chiK, ck, Lphi, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi,
      Function.comp_apply, CenterMap.seqCenterD_subseq,
      NormalCoordinates.NormalChartFamily.hom] using hzx
  have hxCoord : chiK.hom z ∈
      Lphi.hatSourceBall inp.decay P R0 k := by
    rwa [hxEq]
  have hNjetMax : Njet alpha ≤ Njets :=
    Finset.le_sup (s := Finset.univ) (f := Njet) (Finset.mem_univ alpha)
  have hkJet : Njet alpha ≤ k :=
    hNjetMax.trans ((le_max_right _ _).trans hk)
  have hlJet : Njet alpha ≤ l :=
    hNjetMax.trans ((le_max_right _ _).trans hl)
  have hjet := hNjet alpha k hkJet l hlJet alpha z hzC0 hzInt hxCoord
  obtain ⟨hRadK, hmapK⟩ := (hgeom k).1 alpha
  obtain ⟨hRadL, _hmapL⟩ := (hgeom l).1 alpha
  have hxHat : x ∈
      Lphi.hatBall inp.decay inp.D P inp.pack s k alpha.1 := by
    rw [Covering.GoodCovering.Sequence.NetLimitData.hatBall_subseq]
    have hmem : chiK.hom z ∈
        L.hatBall inp.decay inp.D P inp.pack s (phi k) alpha.1 := by
      simpa only [chiK, ck, Lphi, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi,
        Function.comp_apply, CenterMap.seqCenterD_subseq,
        NormalCoordinates.NormalChartFamily.hom] using (hmapK hzU).1
    exact hxEq ▸ hmem
  have hxCenter : dist x ck < 4 * L.lamInf (alpha.1 : Nat) := by
    simpa only [ck, Lphi, Covering.GoodCovering.Sequence.NetLimitData.subseq_lamInf] using
      Gluing.Source.hat_dist_centerD inp.decay P Lphi inp.pack s hxHat
  have hlam : L.lamInf (alpha.1 : Nat) ≤ lam0 := by
    dsimp only [lam0, Covering.GoodCovering.Sequence.NetLimitData.lamInf]
    exact inp.decay.lambda_antitone inp.divisor_pos (L.rInf_mem (alpha.1 : Nat)).1
  let w := chiL.inv (F x)
  have hcoord : dist w z ≤ epsA alpha := by
    simpa only [Analysis.Calculus.MapConvergence.mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm,
      w, F, chiK, chiL, ck, cl, Yk, Yl, Lphi, hxEq] using
        hjet.2.2 0 le_rfl
  have hepsEta : epsA alpha ≤ eta alpha := by
    have hhalf : eta alpha / 2 ≤ eta alpha := by linarith [heta alpha]
    exact (min_le_left _ _).trans hhalf
  have hwBall : w ∈ Metric.closedBall z (eta alpha) := by
    change dist w z ≤ eta alpha
    exact hcoord.trans hepsEta
  have hwInt : w ∈ interior (C0 alpha) := hzbuffer hwBall
  have hwC0 : w ∈ C0 alpha := interior_subset hwInt
  have hseg : segment Real w 0 ⊆ U alpha := by
    intro q hq
    have hqC0 := (hconvex alpha).segment_subset hwC0 (hzero alpha) hq
    exact hC1U alpha (interior_subset (hC01 alpha hqC0))
  have hEquiv : chiL.MetricEquivOn Yl.metric (U alpha) := by
    intro q hq v
    exact d.metric_equiv (Lphi.φ l) cl q (hRadL hq) v
  have hUsrc : U alpha ⊆ chiL.hom.source := by
    intro q hq
    exact chiL.ball_subset (hRadL hq)
  have hman := CheegerGromov.NormalCoordinates.hom_dist_le
    (J := I) Yl (P (Lphi.φ l)) chiL hEquiv hUsrc hseg
  have hFw : chiL.hom w = F x := by
    have hright := chiL.restrictBall.right_inv hjet.1
    change chiL.hom
        (chiL.inv
          (StageComparison.stageComparisonMap inp P Lphi s hs k l
            (chiK.hom z) (chart := d.chart))) =
      StageComparison.stageComparisonMap inp P Lphi s hs k l
        (chiK.hom z) (chart := d.chart) at hright
    simpa only [w, F, hxEq] using hright
  have hzeroL : chiL.hom (0 : E) = cl := chiL.map_zero
  rw [hFw, hzeroL] at hman
  have hzNorm : ‖z‖ < 8 * L.lamInf (alpha.1 : Nat) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hU8 alpha hzU
  have hw0 : dist w 0 < epsA alpha + 8 * L.lamInf (alpha.1 : Nat) := by
    calc
      dist w 0 ≤ dist w z + dist z 0 := dist_triangle _ _ _
      _ < epsA alpha + 8 * L.lamInf (alpha.1 : Nat) := by
        rw [dist_zero_right]
        exact add_lt_add_of_le_of_lt hcoord hzNorm
  have hepsGap : epsA alpha ≤ gap / 8 := min_le_right _ _
  have hfirst : Real.sqrt 2 * epsA alpha ≤ gap / 4 := by
    calc
      Real.sqrt 2 * epsA alpha ≤ 2 * epsA alpha :=
        mul_le_mul_of_nonneg_right hsqrt2 (hepsA alpha).le
      _ ≤ 2 * (gap / 8) :=
        mul_le_mul_of_nonneg_left hepsGap (by norm_num)
      _ = gap / 4 := by ring
  have hsecond : Real.sqrt 2 * (8 * L.lamInf (alpha.1 : Nat)) ≤
      8 * Real.sqrt 2 * lam0 := by
    calc
      Real.sqrt 2 * (8 * L.lamInf (alpha.1 : Nat)) ≤
          Real.sqrt 2 * (8 * lam0) := by
        gcongr
      _ = 8 * Real.sqrt 2 * lam0 := by ring
  have hFCenter : dist (F x) cl <
      gap / 4 + 8 * Real.sqrt 2 * lam0 := by
    calc
      dist (F x) cl ≤ Real.sqrt 2 * dist w 0 := hman
      _ < Real.sqrt 2 *
          (epsA alpha + 8 * L.lamInf (alpha.1 : Nat)) :=
        mul_lt_mul_of_pos_left hw0 hsqrt0
      _ = Real.sqrt 2 * epsA alpha +
          Real.sqrt 2 * (8 * L.lamInf (alpha.1 : Nat)) := by ring
      _ ≤ gap / 4 + 8 * Real.sqrt 2 * lam0 := add_le_add hfirst hsecond
  have hxRad : dist x Yk.basepoint ≤ R0 := by
    simpa only [Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall, Metric.mem_closedBall, Yk] using hx
  have hkCenter : dist ck Yk.basepoint < R0 + 4 * lam0 := by
    calc
      dist ck Yk.basepoint ≤ dist ck x + dist x Yk.basepoint :=
        dist_triangle _ _ _
      _ < 4 * L.lamInf (alpha.1 : Nat) + R0 := by
        rw [dist_comm ck x]
        exact add_lt_add_of_lt_of_le hxCenter hxRad
      _ ≤ 4 * lam0 + R0 := by gcongr
      _ = R0 + 4 * lam0 := by ring
  have hradPair := hrad k l hkRad hlRad alpha
  have hlCenter : dist cl Yl.basepoint <
      R0 + 4 * lam0 + gap / 4 := by
    dsimp only [Lphi, Yk, Yl, ck, cl] at hradPair
    linarith
  have hfinal : dist (F x) Yl.basepoint < R1 := by
    calc
      dist (F x) Yl.basepoint ≤
          dist (F x) cl + dist cl Yl.basepoint := dist_triangle _ _ _
      _ < (gap / 4 + 8 * Real.sqrt 2 * lam0) +
          (R0 + 4 * lam0 + gap / 4) := add_lt_add hFCenter hlCenter
      _ < R1 := by
        dsimp only [gap, lam0]
        linarith
  change dist (F x) Yl.basepoint ≤ R1
  exact hfinal.le

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData.return_tail
    (inp : MetricCompactness.MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : Covering.GoodCovering.Sequence.NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (V U C0 C1 : CenterMap.LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : CenterMap.LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : CenterMap.LiveSlot L inp.pack s) →
      Gluing.Transition.InterSlot L inp.pack s alpha → E → E)
    (gInf : CenterMap.LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : StageComparison.HasStageJetConvergenceOn (I := I) inp P L hs phi hphi
      d.chart V U C0 C1 aInf Jinf Jbarinf gInf)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1s : R1 < s) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k l : Nat, N ≤ k → N ≤ l →
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
      ∀ x ∈ Lphi.hatSourceBall inp.decay P R0 k,
        dist
          (StageComparison.stageComparisonMap inp P Lphi s hs l k
            (StageComparison.stageComparisonMap inp P Lphi s hs k l x
              (chart := d.chart))
            (chart := d.chart))
          x < eps := by
  classical
  obtain ⟨Nmap, hmap⟩ := d.mapsTo_tail inp P L hs phi hphi
    V U C0 C1 aInf Jinf Jbarinf gInf hstage R0 R1 hroom hR1s
  rcases hstage with ⟨hdata, _hmetric, hjets, _hbase⟩
  have hraw := hdata
  dsimp only [CenterMap.Convergence.HasSupportedCenterMapConvergenceOn] at hraw
  rcases hraw with
    ⟨_hU, _hU8, _hC0, _hC1, hC01, hC1U, hconvex, _hzero,
      hbuffer, _hcore, hgeom, _hlim, _hweight, _htrans, _hsmooth⟩
  let Lphi := L.subseq hphi
  have hlam0 : 0 < inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_pos inp.divisor_pos 0
  have hcoef : 0 <
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by
    positivity
  have hR0R1 : R0 < R1 := by linarith
  have hR0s : R0 < s := hR0R1.trans hR1s
  obtain ⟨eta, heta, hbuffer⟩ := hbuffer
  let delta : CenterMap.LiveSlot L inp.pack s → Real := fun alpha =>
    min (eta alpha / 4) (eps / 8)
  have hdelta : ∀ alpha, 0 < delta alpha := by
    intro alpha
    dsimp only [delta]
    exact lt_min (div_pos (heta alpha) (by norm_num))
      (div_pos heps (by norm_num))
  have hfwd : ∀ alpha : CenterMap.LiveSlot L inp.pack s,
      StageComparison.HasStageJetTail (I := I) inp P L hs phi hphi C0 R0 0
        (delta alpha) (chart := d.chart) := fun alpha =>
    hjets R0 hR0s 0 (delta alpha) (hdelta alpha)
  have hrev : ∀ alpha : CenterMap.LiveSlot L inp.pack s,
      StageComparison.HasStageJetTail (I := I) inp P L hs phi hphi C0 R1 0
        (delta alpha) (chart := d.chart) := fun alpha =>
    hjets R1 hR1s 0 (delta alpha) (hdelta alpha)
  choose Nfwd hNfwd using hfwd
  choose Nrev hNrev using hrev
  let Nf := Finset.univ.sup Nfwd
  let Nr := Finset.univ.sup Nrev
  refine ⟨max Nmap (max Nf Nr), ?_⟩
  intro k l hk hl
  have hkMap : Nmap ≤ k := (le_max_left _ _).trans hk
  have hlMap : Nmap ≤ l := (le_max_left _ _).trans hl
  dsimp only
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : MetricSpace Yl.M := (P (Lphi.φ l)).ms
  let Fkl := StageComparison.stageComparisonMap inp P Lphi s hs k l
    (chart := d.chart)
  let Flk := StageComparison.stageComparisonMap inp P Lphi s hs l k
    (chart := d.chart)
  intro x hx
  have hy := hmap k l hkMap hlMap hx
  have hxLarge : x ∈ Lphi.hatSourceBall inp.decay P s k :=
    Metric.closedBall_subset_closedBall hR0s.le
      (by simpa only [Covering.GoodCovering.Sequence.NetLimitData.hatSourceBall, Yk] using hx)
  obtain ⟨alpha, z, hzx, hzbuffer⟩ := hbuffer k x hxLarge
  have hzSelf : z ∈ Metric.closedBall z (eta alpha) := by
    simpa only [Metric.mem_closedBall, dist_self] using (heta alpha).le
  have hzInt : z ∈ interior (C0 alpha) := hzbuffer hzSelf
  have hzC0 : z ∈ C0 alpha := interior_subset hzInt
  let ck := CenterMap.seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let cl := CenterMap.seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := d.chart (Lphi.φ k) ck
  let chiL := d.chart (Lphi.φ l) cl
  have hxEq : chiK.hom z = x := by
    simpa only [chiK, ck, Lphi, Covering.GoodCovering.Sequence.NetLimitData.subseq_phi,
      Function.comp_apply, CenterMap.seqCenterD_subseq,
      NormalCoordinates.NormalChartFamily.hom] using hzx
  have hxCoord : chiK.hom z ∈
      Lphi.hatSourceBall inp.decay P R0 k := by
    rwa [hxEq]
  have hNf : Nfwd alpha ≤ Nf :=
    Finset.le_sup (s := Finset.univ) (f := Nfwd) (Finset.mem_univ alpha)
  have hNr : Nrev alpha ≤ Nr :=
    Finset.le_sup (s := Finset.univ) (f := Nrev) (Finset.mem_univ alpha)
  have hkF : Nfwd alpha ≤ k :=
    hNf.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
  have hlF : Nfwd alpha ≤ l :=
    hNf.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hl))
  have hkR : Nrev alpha ≤ k :=
    hNr.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hlR : Nrev alpha ≤ l :=
    hNr.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hl))
  have hforward := hNfwd alpha k hkF l hlF alpha z hzC0 hzInt hxCoord
  let w := chiL.inv (Fkl x)
  have hwz : dist w z ≤ delta alpha := by
    simpa only [Analysis.Calculus.MapConvergence.mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm,
      w, Fkl, chiK, chiL, ck, cl, Yk, Yl, Lphi, hxEq] using
        hforward.2.2 0 le_rfl
  have hdeltaEta : delta alpha ≤ eta alpha / 4 := min_le_left _ _
  have hquarterEta : eta alpha / 4 ≤ eta alpha := by
    linarith [heta alpha]
  have hwBall : w ∈ Metric.closedBall z (eta alpha) := by
    change dist w z ≤ eta alpha
    exact hwz.trans (hdeltaEta.trans hquarterEta)
  have hwInt : w ∈ interior (C0 alpha) := hzbuffer hwBall
  have hwC0 : w ∈ C0 alpha := interior_subset hwInt
  have hFw : chiL.hom w = Fkl x := by
    have hright := chiL.restrictBall.right_inv hforward.1
    change chiL.hom
        (chiL.inv
          (StageComparison.stageComparisonMap inp P Lphi s hs k l
            (chiK.hom z) (chart := d.chart))) =
      StageComparison.stageComparisonMap inp P Lphi s hs k l
        (chiK.hom z) (chart := d.chart) at hright
    simpa only [w, Fkl, hxEq] using hright
  have hyCoord : chiL.hom w ∈
      Lphi.hatSourceBall inp.decay P R1 l := by
    rwa [hFw]
  have hreverse := hNrev alpha l hlR k hkR alpha w
    hwC0 hwInt hyCoord
  let u := chiK.inv (Flk (Fkl x))
  have huw : dist u w ≤ delta alpha := by
    simpa only [Analysis.Calculus.MapConvergence.mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm,
      u, w, Fkl, Flk, chiK, chiL, ck, cl, Yk, Yl, Lphi, hFw] using
        hreverse.2.2 0 le_rfl
  have huz : dist u z ≤ 2 * delta alpha := by
    calc
      dist u z ≤ dist u w + dist w z := dist_triangle _ _ _
      _ ≤ delta alpha + delta alpha := add_le_add huw hwz
      _ = 2 * delta alpha := by ring
  have htwoDeltaEta : 2 * delta alpha ≤ eta alpha := by
    calc
      2 * delta alpha ≤ 2 * (eta alpha / 4) :=
        mul_le_mul_of_nonneg_left hdeltaEta (by norm_num)
      _ ≤ eta alpha := by linarith [heta alpha]
  have huBall : u ∈ Metric.closedBall z (eta alpha) := by
    change dist u z ≤ eta alpha
    exact huz.trans htwoDeltaEta
  have huInt : u ∈ interior (C0 alpha) := hzbuffer huBall
  have huC0 : u ∈ C0 alpha := interior_subset huInt
  have hseg : segment Real u z ⊆ U alpha := by
    intro q hq
    have hqC0 := (hconvex alpha).segment_subset huC0 hzC0 hq
    exact hC1U alpha (interior_subset (hC01 alpha hqC0))
  obtain ⟨hRadK, _hmapK⟩ := (hgeom k).1 alpha
  have hEquiv : chiK.MetricEquivOn Yk.metric (U alpha) := by
    intro q hq v
    exact d.metric_equiv (Lphi.φ k) ck q (hRadK hq) v
  have hUsrc : U alpha ⊆ chiK.hom.source := by
    intro q hq
    exact chiK.ball_subset (hRadK hq)
  have hman := CheegerGromov.NormalCoordinates.hom_dist_le
    (J := I) Yk (P (Lphi.φ k)) chiK hEquiv hUsrc hseg
  have hHu : chiK.hom u = Flk (Fkl x) := by
    have hright := chiK.restrictBall.right_inv hreverse.1
    change chiK.hom
        (chiK.inv
          (StageComparison.stageComparisonMap inp P Lphi s hs l k
            (chiL.hom w) (chart := d.chart))) =
      StageComparison.stageComparisonMap inp P Lphi s hs l k
        (chiL.hom w) (chart := d.chart) at hright
    simpa only [u, Flk, Fkl, hFw] using hright
  rw [hHu, hxEq] at hman
  have hdeltaEps : delta alpha ≤ eps / 8 := min_le_right _ _
  have hcoordEps : dist u z ≤ eps / 4 := by
    calc
      dist u z ≤ 2 * delta alpha := huz
      _ ≤ 2 * (eps / 8) :=
        mul_le_mul_of_nonneg_left hdeltaEps (by norm_num)
      _ = eps / 4 := by ring
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  calc
    dist (Flk (Fkl x)) x ≤ Real.sqrt 2 * dist u z := hman
    _ ≤ 2 * dist u z :=
      mul_le_mul_of_nonneg_right hsqrt2 dist_nonneg
    _ ≤ 2 * (eps / 4) :=
      mul_le_mul_of_nonneg_left hcoordEps (by norm_num)
    _ < eps := by linarith

end Gluing.MappingControl
end DifferentialGeometry.Geometry.Compactness.CheegerGromov

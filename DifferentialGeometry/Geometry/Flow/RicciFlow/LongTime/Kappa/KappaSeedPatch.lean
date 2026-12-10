module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaContracts
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Calculus.RealInequalities

public section

set_option autoImplicit false
noncomputable section

open Set Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_terminal_preimage_of_past_seed_ball
    (H : ObservedHistory.{u}) (t a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
    (p : (H.stageAt t).Carrier) (r v : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r)
    (hv : 0 ≤ v) (hvr : v ≤ r)
    (hclock : (a : ℝ) = (t : ℝ) - v ^ 2)
    (trace : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) p)
    (core R L : ℝ) (hR : 0 < R) (hRr : R < r) (hL : 0 < L)
    (hdistortion : Real.exp (2 * (3 / r ^ 2) * v ^ 2) ≤ L ^ 2)
    (hmargin : core < R / L) :
    let first := H.activeStage a
    let O := trace.point first le_rfl (H.activeStage_mono hat)
    let g := H.stageMetric first ((t : ℝ) - v ^ 2)
    ∃ (b : Icc (0 : ℝ) H.horizon) (hba : b ≤ a),
      (b : ℝ) = (t : ℝ) - r ^ 2 ∧
      ∀ y : (H.stage first).Carrier,
        riemannianEDistOf g O y < ENNReal.ofReal core →
        ∃ x' : (H.stageAt t).Carrier,
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x' ≤ ENNReal.ofReal R ∧
          ∃ A : Surgery.Topology.BackwardPointTrace H (H.activeStage b) (H.activeStage t)
              (H.activeStage_mono (hba.trans hat)) x',
            A.isRmControlled (hat := hba.trans hat) r ∧
            A.point first (H.activeStage_mono hba) (H.activeStage_mono hat) = y := by
  classical
  intro first O g
  have hr : 0 < r := hball.1
  have hvsq : v ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hv hvr 2
  obtain ⟨a0, ha0t, ha0, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm⟩ :=
    H.exists_common_flow_of_parabolicallyRmControlledBall t p r hball
  have ha0a : a0 ≤ a := by
    change (a0 : ℝ) ≤ (a : ℝ)
    rw [ha0, hclock]
    nlinarith
  let j : H.StageInterval (H.activeStage a0) (H.activeStage t) :=
    ⟨first, H.activeStage_mono ha0a, H.activeStage_mono hat⟩
  have hpU : p ∈ U := by
    change p ∈ (U : Set (H.stageAt t).Carrier)
    rw [hU]
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  let pU : U := ⟨p, hpU⟩
  let sourceTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage a0) (H.activeStage t)
      (H.activeStage_mono ha0t) p :=
    { point := fun k hk hl => f ⟨k, hk, hl⟩ pU
      endpoint_eq := hlast pU
      crossing := fun i hi hl => hcross i hi hl pU }
  have hcenter : f j pU = O := by
    have he : sourceTrace.restrictFirst (H.activeStage_mono ha0a)
        (H.activeStage_mono hat) = trace := Subsingleton.elim _ _
    exact congrArg (fun A => A.point first le_rfl (H.activeStage_mono hat)) he
  have hterminal : S.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen U := by
    have hh := hmetric ⟨H.activeStage t, H.activeStage_mono ha0t, le_rfl⟩ t
      ⟨ha0t, le_rfl⟩ (H.activeStage_mem t)
    have he : f ⟨H.activeStage t, H.activeStage_mono ha0t, le_rfl⟩ = Subtype.val :=
      funext hlast
    simpa only [he, localPullMetric_subtype_val] using hh
  have hpast : S.metric a = localPullMetric g (f j) (hf j) := by
    dsimp only [g]
    rw [← hclock]
    exact hmetric j a ⟨ha0a, hat⟩ (H.activeStage_mem a)
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hRic (s : ℝ) (hs : s ∈ Icc (a0 : ℝ) (t : ℝ)) (x : U)
      (z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      |ricciTensor (S.metric s) x z z| ≤
        (3 / r ^ 2) * (S.metric s).inner x z z := by
    have hnorm := DifferentialGeometry.Analysis.Calculus.sqrt_le_inv_sq_of_pow_four_mul_le hr
      (normSq0S_nonneg (S.metric s) x 4 (metricRm04At (S.metric s) x))
      (hRm s hs x)
    have hraw := DifferentialGeometry.Geometry.Curvature.abs_ricciTensor_apply_le_finrank_mul_norm (S.metric s) x z
    have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
    rw [hdim, Nat.cast_ofNat] at hraw
    calc
      _ ≤ 3 * Real.sqrt (normSq0S (S.metric s) x 4
          (metricRm04At (S.metric s) x)) * (S.metric s).inner x z z := hraw
      _ ≤ (3 / r ^ 2) * (S.metric s).inner x z z := by
        apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
        have h3 := mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 3)
        calc 3 * Real.sqrt (normSq0S (S.metric s) x 4
              (metricRm04At (S.metric s) x)) ≤ 3 * (1 / r ^ 2) := h3
          _ = 3 / r ^ 2 := by ring
  have htime : (t : ℝ) - (a : ℝ) = v ^ 2 := by rw [hclock]; ring
  have hexp : Real.exp (2 * (3 / r ^ 2) * ((t : ℝ) - (a : ℝ))) ≤ L ^ 2 := by
    simpa only [htime] using hdistortion
  have hcompare (x : U) (z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      (S.metric t).inner x z z ≤
        L ^ 2 * (localPullMetric g (f j) (hf j)).inner x z z := by
    have hh := metric_equiv_Icc_of_abs_ricciTensor_le S.metric
      (metricPDE_Icc S hS (Icc_subset_Icc ha0a le_rfl) (Ioo_subset_Ioo ha0a le_rfl))
      (fun s hs x z => hRic s ⟨le_trans (show (a0 : ℝ) ≤ a from ha0a) hs.1, hs.2⟩ x z)
      t ⟨hat, le_rfl⟩ x z
    have hupper := hh.2.trans
      (mul_le_mul_of_nonneg_right hexp (metric_inner_self_nonneg _ _ _))
    rwa [hpast] at hupper
  have hcompact : IsCompact (riemannianClosedBallOf (S.metric t) pU R) := by
    have hc := Geometry.Metric.isCompact_riemannianClosedBallOf_localPullMetric
      (H.stageMetric (H.activeStage t) t) (Subtype.val : U → (H.stageAt t).Carrier)
      (isLocalDiffeomorph_subtype_val U) Subtype.val_injective pU R
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
      (by
        rw [Subtype.range_coe, hU]
        intro z hz
        exact hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hRr))
    rw [hterminal]
    simpa only [localPullMetric_subtype_val] using hc
  let V := (hf j).image
  let e : U ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V :=
    DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage (f j) (hf j) (hinj j)
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel V ⟨e pU⟩
  let Φ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel U (H.stage first).Carrier ∞ :=
    e.toPartialDiffeomorph.trans iV
  have hΦ : (Φ : U → (H.stage first).Carrier) = f j := rfl
  have hsource : Φ.source = univ := by
    ext x
    change (x ∈ (univ : Set U) ∧ e x ∈ (univ : Set V)) ↔ x ∈ (univ : Set U)
    simp only [mem_univ, and_self]
  have hcapture := Geometry.Metric.Comparison.closedBall_subset_image_of_metric_lower
    (S.metric t) g Φ pU hR hL
    hmargin hcompact (by rw [hsource]; exact subset_univ _) (fun x _ z => by
      have hxz := hcompare x z
      rw [localPullMetric_inner] at hxz
      exact hxz)
  obtain ⟨_hr, b, _hbt, hb, htraces⟩ := hball
  have hb0 : b = a0 := Subtype.ext (hb.trans ha0.symm)
  subst b
  refine ⟨a0, ha0a, ha0, ?_⟩
  intro y hy
  have hyClosed : y ∈ riemannianClosedBallOf g (Φ pU) core := by
    rw [hΦ, hcenter]
    exact hy.le
  obtain ⟨x, hx, hxy⟩ := hcapture hyClosed
  have hfy : f j x = y := by simpa only [hΦ] using hxy
  obtain ⟨A, hA⟩ := htraces x.val (by
    change x.val ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r
    rw [← hU]
    exact x.property)
  let mapTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage a0) (H.activeStage t)
      (H.activeStage_mono ha0t) x.val :=
    { point := fun k hk hl => f ⟨k, hk, hl⟩ x
      endpoint_eq := hlast x
      crossing := fun i hi hl => hcross i hi hl x }
  have hEndpoint : A.point first (H.activeStage_mono ha0a)
      (H.activeStage_mono hat) = y :=
    (mapTrace.point_unique A first (H.activeStage_mono ha0a)
      (H.activeStage_mono hat)).symm.trans hfy
  have hxS : riemannianEDistOf (S.metric t) pU x ≤ ENNReal.ofReal R := hx
  rw [hterminal] at hxS
  exact ⟨x.val, (riemannianEDistOf_le_restrictOpen _ U pU x).trans hxS, A, hA, hEndpoint⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse

universe u

theorem isParabolicallyRmControlledBall_of_seed {H : EventData.ObservedHistory.{u}}
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {r : ℝ}
    (hseed : hasSmallParabolicCurvature H t p r) : H.isParabolicallyRmControlledBall t p r := by
  obtain ⟨hr, a, hat, ha, htraces⟩ := hseed
  have hsqrt : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hrr : r ≤ Real.sqrt 3 * r := le_mul_of_one_le_left hr.le hsqrt
  refine ⟨hr, a, hat, ha, ?_⟩
  intro x hx
  obtain ⟨A, hA⟩ := htraces x hx
  exact ⟨A.restrictFirst le_rfl (H.activeStage_mono hat),
    hA.restrictFirst A hr.le hrr le_rfl hat⟩

private theorem exp_nine_quarters_lt_ten : Real.exp (9 / 4) < 10 := by
  have h1 : Real.exp (9 / 4) ^ 4 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h2 : Real.exp 1 ^ 9 < 10 ^ 4 :=
    calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by
          gcongr
          exact Real.exp_one_lt_d9
      _ < 10 ^ 4 := by norm_num
  rw [← h1] at h2
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h2

theorem seedPatchTransport : SeedPatchTransport.{u} := by
  intro H t p r w htime hseed hvolume b hbt hb seedTrace s hbs hst hs
  have hr : 0 < r := hseed.1
  have hball := isParabolicallyRmControlledBall_of_seed hseed
  set v : ℝ := Real.sqrt (3 / 4) * r with hvdef
  have hv0 : 0 ≤ v := by positivity
  have hv2 : v ^ 2 = 3 / 4 * r ^ 2 := by
    rw [hvdef, mul_pow, Real.sq_sqrt (by norm_num)]
  have hvr : v ≤ r := by
    have h34 : Real.sqrt (3 / 4) ≤ 1 := by
      rw [Real.sqrt_le_one]
      norm_num
    exact mul_le_of_le_one_left hr.le h34
  have hclock : (s : ℝ) = (t : ℝ) - v ^ 2 := by
    rw [hv2, hs]
    ring
  have hexp := exp_nine_quarters_lt_ten
  have hL : 0 < Real.exp (9 / 4) := Real.exp_pos _
  have hdist : Real.exp (2 * (3 / r ^ 2) * v ^ 2) ≤ Real.exp (9 / 4) ^ 2 := by
    have h92 : 2 * (3 / r ^ 2) * (3 / 4 * r ^ 2) = 9 / 2 := by
      field_simp
      ring
    rw [hv2, h92, ← Real.exp_nat_mul]
    norm_num
  let trace := seedTrace.restrictFirst (H.activeStage_mono hbs) (H.activeStage_mono hst)
  unfold IsSeedPatch
  refine ⟨?_, ?_, ?_⟩
  · have hmargin : r / 20 < (r / 2) / Real.exp (9 / 4) := by
      rw [lt_div_iff₀ hL]
      nlinarith
    obtain ⟨b', hb's, hb', hcov⟩ := H.exists_terminal_preimage_of_past_seed_ball t s hst p
      r v hball hv0 hvr hclock trace (r / 20) (r / 2) (Real.exp (9 / 4)) (by positivity)
      (by linarith) hL hdist hmargin
    obtain rfl : b' = b := Subtype.ext (hb'.trans hb.symm)
    obtain ⟨aS, haSt, haS, hTr⟩ := hseed.2
    obtain rfl : aS = b' := Subtype.ext (haS.trans hb'.symm)
    intro y hy
    have hy' : riemannianEDistOf (H.stageMetric (H.activeStage s) ((t : ℝ) - v ^ 2))
        (trace.point (H.activeStage s) le_rfl (H.activeStage_mono hst)) y <
          ENNReal.ofReal (r / 20) := by
      rw [← hclock]
      exact hy
    obtain ⟨x', hx'R, A, _hA, hApt⟩ := hcov y hy'
    have hx'lt : ∀ ρ : ℝ, r / 2 < ρ →
        x' ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ := fun ρ hρ =>
      hx'R.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hρ)
    obtain ⟨B', hB'⟩ := hTr x' (hx'lt r (by linarith))
    refine ⟨x', hx'lt (3 * r / 5) (by linarith), B', hB', ?_⟩
    have hBA : B' = A := Subsingleton.elim _ _
    rw [hBA]
    exact hApt
  · intro ϱ hϱ hϱr
    have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (r / 4) := by
      change riemannianEDistOf _ p p < ENNReal.ofReal (r / 4)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact (hasSmallParabolicCurvature.volume_lower_along_nearby_trace hseed hvolume hp s hst
      (by rw [hs]; nlinarith)).2 trace ϱ hϱ hϱr
  · have hmargin : 3 * r / 40 < (3 * r / 4) / Real.exp (9 / 4) := by
      rw [lt_div_iff₀ hL]
      nlinarith
    obtain ⟨b', hb's, hb', hcore⟩ := H.exists_past_seed_core_traces t s hst p r v hball hv0
      hvr hclock trace (3 * r / 40) (Real.exp (9 / 4)) hL hdist hmargin
    obtain rfl : b' = b := Subtype.ext (hb'.trans hb.symm)
    intro y hy
    have hy' : riemannianEDistOf (H.stageMetric (H.activeStage s) ((t : ℝ) - v ^ 2))
        (trace.point (H.activeStage s) le_rfl (H.activeStage_mono hst)) y <
          ENNReal.ofReal (3 * r / 40) := by
      rw [← hclock]
      exact hy
    exact hcore y hy'

end DifferentialGeometry.RicciFlow.LongTime

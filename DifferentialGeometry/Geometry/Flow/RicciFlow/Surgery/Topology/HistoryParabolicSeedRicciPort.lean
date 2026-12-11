module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
public import Mathlib.Analysis.Complex.ExponentialBounds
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

private theorem exists_past_seed_core_traces_of_metric_distortion
    (H : ObservedHistory.{u}) (t a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
    (p : (H.stageAt t).Carrier) (r v : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r)
    (hv : 0 ≤ v) (hvr : v ≤ r)
    (hclock : (a : ℝ) = (t : ℝ) - v ^ 2)
    (trace : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) p)
    (core L : ℝ) (hL : 0 < L)
    (hdistortion : Real.exp (2 * (3 / r ^ 2) * v ^ 2) ≤ L ^ 2)
    (hmargin : core < (3 * r / 4) / L) :
    let first := H.activeStage a
    let O := trace.point first le_rfl (H.activeStage_mono hat)
    let g := H.stageMetric first ((t : ℝ) - v ^ 2)
    ∃ (b : Icc (0 : ℝ) H.horizon) (hba : b ≤ a),
      (b : ℝ) = (t : ℝ) - r ^ 2 ∧
      ∀ y : (H.stage first).Carrier,
        riemannianEDistOf g O y < ENNReal.ofReal core →
        ∃ A : Surgery.Topology.BackwardPointTrace H (H.activeStage b) first
          (H.activeStage_mono hba) y,
          A.isRmControlled (hat := hba) r := by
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
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hRic (s : ℝ) (hs : s ∈ Icc (a0 : ℝ) (t : ℝ)) (x : U)
      (z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      |ricciTensor (S.metric s) x z z| ≤
        (3 / r ^ 2) * (S.metric s).inner x z z := by
    have hnorm := DifferentialGeometry.Analysis.Calculus.sqrt_le_inv_sq_of_pow_four_mul_le hr
      (normSq0S_nonneg (S.metric s) x 4 (metricRm04At (S.metric s) x))
      (hRm s hs x)
    have hraw := abs_ricciTensor_apply_le_finrank_mul_norm
      (g := S.metric s) (x := x) z
    have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
    rw [hdim, Nat.cast_ofNat] at hraw
    calc
      _ ≤ 3 * Real.sqrt (normSq0S (S.metric s) x 4
          (metricRm04At (S.metric s) x)) * (S.metric s).inner x z z := hraw
      _ ≤ (3 / r ^ 2) * (S.metric s).inner x z z := by
        apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 3)
  have htime : (t : ℝ) - (a : ℝ) = v ^ 2 := by rw [hclock]; ring
  have hexp : Real.exp (2 * (3 / r ^ 2) * ((t : ℝ) - (a : ℝ))) ≤ L ^ 2 := by
    simpa only [htime] using hdistortion
  have hcompare (x : U) (z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      (S.metric t).inner x z z ≤
        L ^ 2 * (localPullMetric g (f j) (hf j)).inner x z z := by
    have hh := metric_equiv_Icc_of_abs_ricciTensor_le S.metric
      (metricPDE_Icc S hS (Icc_subset_Icc ha0a le_rfl) (Ioo_subset_Ioo ha0a le_rfl))
      (fun s hs x z => hRic s ⟨(show (a0 : ℝ) ≤ (a : ℝ) from ha0a).trans hs.1, hs.2⟩ x z)
      t ⟨hat, le_rfl⟩ x z
    have hupper := hh.2.trans
      (mul_le_mul_of_nonneg_right hexp (metric_inner_self_nonneg _ _ _))
    rwa [hpast] at hupper
  have hcompact : IsCompact (riemannianClosedBallOf (S.metric t) pU (3 * r / 4)) := by
    have hc := Geometry.Metric.isCompact_riemannianClosedBallOf_localPullMetric
      (H.stageMetric (H.activeStage t) t) (Subtype.val : U → (H.stageAt t).Carrier)
      (isLocalDiffeomorph_subtype_val U) Subtype.val_injective pU (3 * r / 4)
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
      (by
        rw [Subtype.range_coe, hU]
        intro z hz
        exact hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)))
    simpa only [localPullMetric_subtype_val, ← hterminal] using hc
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
    (S.metric t) g Φ pU (by positivity : 0 < 3 * r / 4) hL
    hmargin hcompact (by rw [hsource]; exact subset_univ _) (fun x _ z => by
      have h := hcompare x z
      simp only [localPullMetric_inner] at h
      exact h)
  obtain ⟨_hr, b, _hbt, hb, htraces⟩ := hball
  have hb0 : b = a0 := Subtype.ext (hb.trans ha0.symm)
  subst b
  refine ⟨a0, ha0a, ha0, ?_⟩
  intro y hy
  have hyClosed : y ∈ riemannianClosedBallOf g (Φ pU) core := by
    rw [hΦ, hcenter]
    exact hy.le
  obtain ⟨x, _hx, hxy⟩ := hcapture hyClosed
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
  rw [← hEndpoint]
  refine ⟨A.restrictLast (H.activeStage_mono ha0a) (H.activeStage_mono hat), ?_⟩
  constructor
  · intro u hbu hua
    exact hA.1 u hbu (hua.trans hat)
  · intro i hi hl
    exact hA.2 i hi (hl.trans (H.activeStage_mono hat))

private theorem ricci_le_on_past_seed_core_of_metric_distortion
    (H : ObservedHistory.{u}) (t a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
    (p : (H.stageAt t).Carrier) (r v : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r)
    (hv : 0 < v) (hvr : v ≤ r)
    (hclock : (a : ℝ) = (t : ℝ) - v ^ 2)
    (trace : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) p)
    (core L : ℝ) (hL : 0 < L)
    (hdistortion : Real.exp (2 * (3 / r ^ 2) * v ^ 2) ≤ L ^ 2)
    (hmargin : core < (3 * r / 4) / L) :
    let first := H.activeStage a
    let O := trace.point first le_rfl (H.activeStage_mono hat)
    let g := H.stageMetric first ((t : ℝ) - v ^ 2)
    ∀ y : (H.stage first).Carrier,
      riemannianEDistOf g O y < ENNReal.ofReal core →
      ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        ricciTensor g y w w ≤ (3 / r ^ 2) * g.inner y w w := by
  classical
  intro first O g y hy w
  have hr : 0 < r := hball.1
  obtain ⟨b, hba, _hb, htraces⟩ :=
    exists_past_seed_core_traces_of_metric_distortion H t a hat p r v hball
      hv.le hvr hclock trace core L hL hdistortion hmargin
  obtain ⟨A, hA⟩ := htraces y hy
  have hRmY : r ^ 4 * normSq0S g y 4 (metricRm04At g y) ≤ 1 := by
    have hb := hA.1 a hba le_rfl
    rw [A.endpoint_eq] at hb
    dsimp only [g]
    rw [← hclock]
    exact hb
  have hnorm := DifferentialGeometry.Analysis.Calculus.sqrt_le_inv_sq_of_pow_four_mul_le hr (normSq0S_nonneg g y 4 _) hRmY
  have hraw := abs_ricciTensor_apply_le_finrank_mul_norm
    (g := g) (x := y) w
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [hdim, Nat.cast_ofNat] at hraw
  apply (le_abs_self _).trans (hraw.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 3)

theorem isParabolicallyRmControlledBall.ricci_le_on_past_seed_ball
    (H : ObservedHistory.{u}) (t a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
    (p : (H.stageAt t).Carrier) (r v : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r)
    (hv : 0 < v) (hvr : v ≤ r / 2)
    (hclock : (a : ℝ) = (t : ℝ) - v ^ 2)
    (trace : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) p) :
    let first := H.activeStage a
    let O := trace.point first le_rfl (H.activeStage_mono hat)
    let g := H.stageMetric first ((t : ℝ) - v ^ 2)
    ∀ y : (H.stage first).Carrier,
      riemannianEDistOf g O y < ENNReal.ofReal (r / 4) →
      ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        ricciTensor g y w w ≤ (3 / r ^ 2) * g.inner y w w := by
  have hr : 0 < r := hball.1
  have hvrFull : v ≤ r := hvr.trans (by linarith)
  have hvsq : v ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hv.le hvr 2
  have hratio : v ^ 2 / r ^ 2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith
  have hdistortion : Real.exp (2 * (3 / r ^ 2) * v ^ 2) ≤ (Real.exp 1) ^ 2 := by
    have hcoef : 2 * (3 / r ^ 2) * v ^ 2 ≤ 2 := by
      calc
        _ = 6 * (v ^ 2 / r ^ 2) := by ring
        _ ≤ 6 * (1 / 4) := mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ ≤ 2 := by norm_num
    calc
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hcoef
      _ = (Real.exp 1) ^ 2 := by rw [pow_two, ← Real.exp_add]; norm_num
  have hmargin : r / 4 < (3 * r / 4) / Real.exp 1 := by
    apply (lt_div_iff₀ (Real.exp_pos 1)).mpr
    nlinarith [Real.exp_one_lt_three]
  exact ricci_le_on_past_seed_core_of_metric_distortion H t a hat p r v hball hv
    hvrFull hclock trace (r / 4) (Real.exp 1) (Real.exp_pos 1) hdistortion hmargin

theorem isParabolicallyRmControlledBall.ricci_le_on_past_seed_core_on_half_clock
    (H : ObservedHistory.{u}) (t a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
    (p : (H.stageAt t).Carrier) (r v : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r)
    (hv : 0 < v) (hhalf : v ^ 2 ≤ r ^ 2 / 2)
    (hclock : (a : ℝ) = (t : ℝ) - v ^ 2)
    (trace : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) p) :
    let first := H.activeStage a
    let O := trace.point first le_rfl (H.activeStage_mono hat)
    let g := H.stageMetric first ((t : ℝ) - v ^ 2)
    ∀ y : (H.stage first).Carrier,
      riemannianEDistOf g O y < ENNReal.ofReal (r / 40) →
      ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        ricciTensor g y w w ≤ (3 / r ^ 2) * g.inner y w w := by
  have hr : 0 < r := hball.1
  have hvrFull : v ≤ r := (sq_le_sq₀ hv.le hr.le).mp (by nlinarith [sq_nonneg r])
  have hratio : v ^ 2 / r ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith
  have hdistortion : Real.exp (2 * (3 / r ^ 2) * v ^ 2) ≤ (Real.exp 2) ^ 2 := by
    have hcoef : 2 * (3 / r ^ 2) * v ^ 2 ≤ 4 := by
      calc
        _ = 6 * (v ^ 2 / r ^ 2) := by ring
        _ ≤ 6 * (1 / 2) := mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ ≤ 4 := by norm_num
    calc
      _ ≤ Real.exp 4 := Real.exp_le_exp.mpr hcoef
      _ = (Real.exp 2) ^ 2 := by rw [pow_two, ← Real.exp_add]; norm_num
  have hexpTwo : Real.exp 2 < 9 := by
    have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [heq]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hmargin : r / 40 < (3 * r / 4) / Real.exp 2 := by
    apply (lt_div_iff₀ (Real.exp_pos 2)).mpr
    nlinarith [mul_lt_mul_of_pos_right hexpTwo hr]
  exact ricci_le_on_past_seed_core_of_metric_distortion H t a hat p r v hball hv
    hvrFull hclock trace (r / 40) (Real.exp 2) (Real.exp_pos 2) hdistortion hmargin

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

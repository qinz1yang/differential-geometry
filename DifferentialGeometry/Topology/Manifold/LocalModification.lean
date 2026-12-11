module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

public section

set_option autoImplicit false

noncomputable section

open Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_local_modification_preserving_zero_jet
    (f : ℝ × ℝ → M) {P : Set ℝ} (hP : IsOpen P) (h0 : (0 : ℝ) ∈ P)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) f (P ×ˢ univ))
    (beta : ℝ → M) (hb : ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) beta P)
    {c k : ℝ} (hck : c ≠ k) (hb0 : beta 0 = f (0, c))
    (hbv : (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) I (fun e => f (e, c)) 0 (1 : ℝ)) :
    ∃ delta : ℝ, 0 < delta ∧ Ioo (-delta) delta ⊆ P ∧
      ∃ F : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) F (Ioo (-delta) delta ×ˢ univ) ∧
        (∀ t, F (0, t) = f (0, t)) ∧
        (∀ t, (mfderiv 𝓘(ℝ, ℝ) I (fun e => F (e, t)) 0 (1 : ℝ) : E) =
          mfderiv 𝓘(ℝ, ℝ) I (fun e => f (e, t)) 0 (1 : ℝ)) ∧
        (∀ e ∈ Ioo (-delta) delta, F (e, c) = beta e) ∧
        (∀ e ∈ Ioo (-delta) delta, F (e, k) = f (e, k)) := by
  classical
  let p := f (0, c)
  let q := extChartAt I p p
  have hfAt (z : ℝ × ℝ) (hz : z.1 ∈ P) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) f z :=
    (hf z ⟨hz, mem_univ _⟩).contMDiffAt ((hP.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
  have hbAt : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) beta 0 :=
    (hb 0 h0).contMDiffAt (hP.mem_nhds h0)
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := I) p) q (mem_extChartAt_target p)
  let r := eps / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hcoord : ContinuousAt (fun z : ℝ × ℝ => extChartAt I p (f z)) (0, c) :=
    (continuousAt_extChartAt (I := I) p).comp (hfAt (0, c) h0).continuousAt
  have hgood : {z : ℝ × ℝ | z.1 ∈ P ∧ f z ∈ (extChartAt I p).source ∧
      extChartAt I p (f z) ∈ Metric.ball q r} ∈ 𝓝 (0, c) := by
    filter_upwards [continuous_fst.continuousAt.eventually (hP.mem_nhds h0),
      (hfAt (0, c) h0).continuousAt.eventually
        ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)),
      hcoord.eventually (Metric.ball_mem_nhds q hr)] with z hz hsrc hq
    exact ⟨hz, hsrc, hq⟩
  obtain ⟨d, hd, hdgood⟩ := Metric.mem_nhds_iff.mp hgood
  have hbgood : {e : ℝ | beta e ∈ (extChartAt I p).source ∧
      extChartAt I p (beta e) ∈ Metric.ball q r} ∈ 𝓝 0 := by
    have hbsource : beta 0 ∈ (extChartAt I p).source := by
      rw [hb0]; exact mem_extChartAt_source p
    have hbcoord : ContinuousAt (fun e => extChartAt I p (beta e)) 0 :=
      (continuousAt_extChartAt' hbsource).comp hbAt.continuousAt
    filter_upwards [hbAt.continuousAt.eventually
      ((isOpen_extChartAt_source (I := I) p).mem_nhds hbsource),
      hbcoord.eventually (by
        change Metric.ball q r ∈ 𝓝 (extChartAt I p (beta 0))
        rw [hb0]
        exact Metric.ball_mem_nhds q hr)] with e hsrc hq
    exact ⟨hsrc, hq⟩
  obtain ⟨db, hdb, hdbgood⟩ := Metric.mem_nhds_iff.mp hbgood
  let delta := min d db / 2
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdeltaD : delta < d := (half_lt_self (lt_min hd hdb)).trans_le (min_le_left _ _)
  have hdeltaB : delta < db := (half_lt_self (lt_min hd hdb)).trans_le (min_le_right _ _)
  have heD (e : ℝ) (he : e ∈ Ioo (-delta) delta) : dist e 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [he.1, he.2]
  have heB (e : ℝ) (he : e ∈ Ioo (-delta) delta) : dist e 0 < db := by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [he.1, he.2]
  have h0d : (0 : ℝ) ∈ Ioo (-delta) delta := by constructor <;> linarith
  let W := Metric.ball c d
  have hmem (e t : ℝ) (he : e ∈ Ioo (-delta) delta) (ht : t ∈ W) :
      e ∈ P ∧ f (e, t) ∈ (extChartAt I p).source ∧
        extChartAt I p (f (e, t)) ∈ Metric.ball q r := by
    apply hdgood (a := (e, t))
    change dist (e, t) (0, c) < d
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨heD e he, ht⟩
  have hcW : c ∈ W := Metric.mem_ball_self hd
  have hsub : Ioo (-delta) delta ⊆ P := fun e he => (hmem e c he hcW).1
  let radius := min d (dist k c)
  have hrad : 0 < radius := lt_min hd (dist_pos.mpr (Ne.symm hck))
  let cut : ContDiffBump c :=
    { rIn := radius / 4, rOut := radius / 2,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hcutk : cut k = 0 := cut.zero_of_le_dist (by
    change radius / 2 ≤ dist k c
    have := min_le_right d (dist k c)
    change radius ≤ dist k c at this
    linarith)
  let B : ℝ → E := fun e => extChartAt I p (beta e) - extChartAt I p (f (e, c))
  let coord : ℝ × ℝ → E := fun z => extChartAt I p (f z) + cut z.2 • B z.1
  let F : ℝ × ℝ → M := fun z =>
    if z.2 ∈ W then (extChartAt I p).symm (coord z) else f z
  have htarget (e t : ℝ) (he : e ∈ Ioo (-delta) delta) (ht : t ∈ W) :
      coord (e, t) ∈ (extChartAt I p).target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hft := (hmem e t he ht).2.2
    have hfc := (hmem e c he hcW).2.2
    have hbe := (hdbgood (heB e he)).2
    rw [Metric.mem_ball, dist_eq_norm] at hft hfc hbe
    have hBd : ‖B e‖ < 2 * r := by
      calc
        ‖B e‖ = ‖(extChartAt I p (beta e) - q) - (extChartAt I p (f (e, c)) - q)‖ := by
          congr 1; dsimp only [B]; abel
        _ ≤ ‖extChartAt I p (beta e) - q‖ + ‖extChartAt I p (f (e, c)) - q‖ := norm_sub_le _ _
        _ < 2 * r := by linarith
    have hcutBd : ‖cut t • B e‖ ≤ ‖B e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg cut.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) cut.le_one
    calc
      ‖coord (e, t) - q‖ = ‖(extChartAt I p (f (e, t)) - q) + cut t • B e‖ := by
        congr 1; dsimp only [coord]; abel
      _ ≤ ‖extChartAt I p (f (e, t)) - q‖ + ‖cut t • B e‖ := norm_add_le _ _
      _ < eps := by dsimp only [r] at *; linarith
  have hzero (e t : ℝ) (he : e ∈ Ioo (-delta) delta) (hz : cut t = 0) :
      F (e, t) = f (e, t) := by
    dsimp only [F]
    split_ifs with ht
    · dsimp only [coord]; rw [hz, zero_smul, add_zero]
      exact (extChartAt I p).left_inv (hmem e t he ht).2.1
    · rfl
  have hchart {x : M} (hx : x ∈ (extChartAt I p).source) :
      ContMDiffAt I 𝓘(ℝ, E) (8 : ℕ) (extChartAt I p) x :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  have hcoordAt (z : ℝ × ℝ) (he : z.1 ∈ Ioo (-delta) delta) (ht : z.2 ∈ W) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (8 : ℕ) coord z := by
    have hfc : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => f (e, c)) z.1 :=
      (hfAt (z.1, c) (hsub he)).comp z.1 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
    have hbeta := (hb z.1 (hsub he)).contMDiffAt (hP.mem_nhds (hsub he))
    have hbcoord : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (8 : ℕ)
        ((extChartAt I p) ∘ beta) z.1 :=
      (hchart (hdbgood (heB z.1 he)).1).comp z.1 hbeta
    have hfcoord : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (8 : ℕ)
        ((extChartAt I p) ∘ (fun e => f (e, c))) z.1 :=
      (hchart (hmem z.1 c he hcW).2.1).comp z.1 hfc
    have hB' : ContDiffAt ℝ (8 : ℕ) B z.1 :=
      (contMDiffAt_iff_contDiffAt.mp hbcoord).sub
        (contMDiffAt_iff_contDiffAt.mp hfcoord)
    have hB : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (8 : ℕ) B z.1 :=
      contMDiffAt_iff_contDiffAt.mpr hB'
    have hcut' : ContDiffAt ℝ (8 : ℕ) (fun e : ℝ => cut e) z.1 :=
      (cut.contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top : (8 : WithTop ℕ∞) ≤ ∞)).contDiffAt
    have hscaled' : ContDiffAt ℝ (8 : ℕ) (fun e : ℝ => cut e • B e) z.1 :=
      hcut'.smul hB'
    have hfirst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (8 : ℕ)
        (fun q : ℝ × ℝ => extChartAt I p (f q)) z :=
      (hchart (hmem z.1 z.2 he ht).2.1).comp z (hfAt z (hsub he))
    have hcut_at : ContDiffAt ℝ (8 : ℕ) (fun e : ℝ => cut e) z.2 :=
      (cut.contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top : (8 : WithTop ℕ∞) ≤ ∞)).contDiffAt
    have hcut2' : ContDiffAt ℝ (8 : ℕ) (fun q : ℝ × ℝ => cut q.2) z :=
      ContDiffAt.comp (x := z) (g := fun e : ℝ => cut e)
        (f := fun q : ℝ × ℝ => q.2) hcut_at contDiff_snd.contDiffAt
    have hB1' : ContDiffAt ℝ (8 : ℕ) (fun q : ℝ × ℝ => B q.1) z :=
      ContDiffAt.comp (x := z) (g := B) (f := fun q : ℝ × ℝ => q.1)
        hB' contDiff_fst.contDiffAt
    have hsecond' : ContDiffAt ℝ (8 : ℕ)
        (fun q : ℝ × ℝ => cut q.2 • B q.1) z :=
      hcut2'.smul hB1'
    have hsecond : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (8 : ℕ)
        (fun q : ℝ × ℝ => cut q.2 • B q.1) z :=
      contMDiffAt_iff_contDiffAt.mpr hsecond'
    have hsum' : ContDiffAt ℝ (8 : ℕ)
        (fun q : ℝ × ℝ => extChartAt I p (f q) + cut q.2 • B q.1) z :=
      (contMDiffAt_iff_contDiffAt.mp hfirst).add
        (contMDiffAt_iff_contDiffAt.mp hsecond)
    exact contMDiffAt_iff_contDiffAt.mpr hsum'
  have hFAt (z : ℝ × ℝ) (he : z.1 ∈ Ioo (-delta) delta) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) F z := by
    by_cases ht : z.2 ∈ W
    · have hi := (contMDiffOn_extChartAt_symm (I := I) (n := (8 : ℕ)) p _
        (htarget z.1 z.2 he ht)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) p).mem_nhds (htarget z.1 z.2 he ht))
      apply (hi.comp z (hcoordAt z he ht)).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ht)] with y hy
      exact ite_eq_left (show y.2 ∈ W from hy)
    · have hout : radius / 2 < dist z.2 c := by
        have hn : d ≤ dist z.2 c := le_of_not_gt ht
        have hrD : radius ≤ d := min_le_left _ _
        linarith
      have hcutzero : ∀ᶠ t in 𝓝 z.2, cut t = 0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hout)] with t ht
        exact cut.zero_of_le_dist ht.le
      apply (hfAt z (hsub he)).congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds he),
        continuous_snd.continuousAt.tendsto.eventually hcutzero] with y hy hc
      exact hzero y.1 y.2 hy hc
  have hcenter (t : ℝ) : F (0, t) = f (0, t) := by
    dsimp only [F]
    split_ifs with ht
    · have hB0 : B 0 = 0 := by simp only [B, hb0, sub_self]
      dsimp only [coord]; rw [hB0, smul_zero, add_zero]
      exact (extChartAt I p).left_inv (hmem 0 t h0d ht).2.1
    · rfl
  have hfcAt : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => f (e, c)) 0 :=
    (hfAt (0, c) h0).comp 0 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
  have hBd : HasDerivAt B 0 0 := by
    have hbcoord := (hchart
      (hdbgood (heB 0 h0d)).1).comp 0 hbAt
    have hfcoord := (hchart
      (hmem 0 c h0d hcW).2.1).comp 0 hfcAt
    have hderiv : deriv (fun e => extChartAt I p (beta e)) 0 =
        deriv (fun e => extChartAt I p (f (e, c))) 0 := by
      rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
      change fderiv ℝ ((extChartAt I p) ∘ beta) 0 1 =
        fderiv ℝ ((extChartAt I p) ∘ (fun e => f (e, c))) 0 1
      rw [← DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (hbAt.mdifferentiableAt (by norm_num)) p (by
          simpa only [extChartAt_source] using (hdbgood (heB 0 h0d)).1),
        ← DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (hfcAt.mdifferentiableAt (by norm_num)) p (by
          simpa only [extChartAt_source] using (hmem 0 c h0d hcW).2.1)]
      erw [hb0, hbv]
    have hbD := (contMDiffAt_iff_contDiffAt.mp hbcoord).differentiableAt (by norm_num)
    have hfD := (contMDiffAt_iff_contDiffAt.mp hfcoord).differentiableAt (by norm_num)
    have hraw := hbD.hasDerivAt.sub hfD.hasDerivAt
    change HasDerivAt B
      (deriv (fun e => extChartAt I p (beta e)) 0 -
        deriv (fun e => extChartAt I p (f (e, c))) 0) 0 at hraw
    rwa [hderiv, sub_self] at hraw
  have hfield (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ) I (fun e => F (e, t)) 0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) I (fun e => f (e, t)) 0 (1 : ℝ) := by
    by_cases ht : t ∈ W
    · have hfat : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => f (e, t)) 0 := (hfAt (0, t) h0).comp 0 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
      have hFat : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => F (e, t)) 0 := (hFAt (0, t) h0d).comp 0 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
      have hsrc := (hmem 0 t h0d ht).2.1
      erw [DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.raw_mfderiv_eq_symmL_apply_fderiv_of_mdifferentiableAt
        (hFat.mdifferentiableAt (by norm_num)) p (by
          simpa only [hcenter, extChartAt_source] using hsrc),
        DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.raw_mfderiv_eq_symmL_apply_fderiv_of_mdifferentiableAt
        (hfat.mdifferentiableAt (by norm_num)) p (by
          simpa only [extChartAt_source] using hsrc), hcenter]
      congr 1
      have heq : (fun e => extChartAt I p (F (e, t))) =ᶠ[𝓝 0]
          fun e => coord (e, t) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0d] with e he
        dsimp only [F]; rw [ite_eq_left ht]
        exact (extChartAt I p).right_inv (htarget e t he ht)
      dsimp only [Function.comp_def, id_eq]
      rw [heq.fderiv_eq, fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
      have hfd := (contMDiffAt_iff_contDiffAt.mp
        ((hchart hsrc).comp 0 hfat)).differentiableAt
          (by norm_num)
      have hraw := hfd.hasDerivAt.add (hBd.const_smul (cut t))
      change HasDerivAt (fun e => coord (e, t))
        (deriv (fun e => extChartAt I p (f (e, t))) 0 + cut t • (0 : E)) 0 at hraw
      simpa only [smul_zero, add_zero] using hraw.deriv
    · have heq : (fun e => F (e, t)) = fun e => f (e, t) := by
        funext e; exact ite_eq_right ht
      exact congrArg (fun z : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I z 0 (1 : ℝ) : E)) heq
  refine ⟨delta, hdelta, hsub, F, fun z hz => (hFAt z hz.1).contMDiffWithinAt,
    hcenter, hfield, ?_, ?_⟩
  · intro e he
    have hone : cut c = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    dsimp only [F]; rw [ite_eq_left hcW]
    dsimp only [coord, B]; rw [hone, one_smul, add_sub_cancel]
    exact (extChartAt I p).left_inv (hdbgood (heB e he)).1
  · intro e he
    exact hzero e k he hcutk

end DifferentialGeometry.Topology.Manifold

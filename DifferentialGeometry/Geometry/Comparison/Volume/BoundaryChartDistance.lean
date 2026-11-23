module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorMetric

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Manifold Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] {H : Type*}
  [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M]
  [manifoldCharts : ChartedSpace H M] [manifoldSmooth : IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem boundaryChart_metricPathELength
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (p : M) (γ : ℝ → M) (a b : ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hsource : ∀ t ∈ Ioo a b, γ t ∈ (extChartAt I p).source)
    (hmetric : ∀ t ∈ Ioo a b, G.inner (extChartAt I p (γ t)) =
      metricFlatModelInChart g p (extChartAt I p (γ t))) :
    metricPathELength G ((extChartAt I p) ∘ γ) a b = metricPathELength g γ a b := by
  rw [metricPathELength_eq, metricPathELength_eq]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have hs : γ t ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using hsource t ht
  have hgd :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp_apply t (mdifferentiableAt_extChartAt hs) hgd]
  simp only [Function.comp_apply]
  congr 2
  change G.inner (extChartAt I p (γ t))
    (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (mfderiv 𝓘(ℝ) I γ t 1))
    (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (mfderiv 𝓘(ℝ) I γ t 1)) = _
  let v : E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (mfderiv 𝓘(ℝ) I γ t 1)
  have hcalc := metricFlatModelInChart_apply_of_target g p
    ((extChartAt I p).map_source (hsource t ht)) v v
  rw [(extChartAt I p).left_inv (hsource t ht)] at hcalc
  have hbase : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa using hs
  have hv : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ t) v =
      mfderiv 𝓘(ℝ) I γ t 1 := by
    dsimp only [v]
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hs]
    exact Trivialization.symmL_continuousLinearMapAt
      (R := ℝ) (trivializationAt E (TangentSpace I) p) hbase (mfderiv 𝓘(ℝ) I γ t 1)
  rw [hv] at hcalc
  exact (congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B v v) (hmetric t ht)).trans hcalc

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem boundaryChart_symm_metricPathELength
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (p : M) (γ : ℝ → E) (a b : ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (htarget : ∀ t ∈ Ioo a b, γ t ∈ interior (extChartAt I p).target)
    (hmetric : ∀ t ∈ Ioo a b, G.inner (γ t) = metricFlatModelInChart g p (γ t)) :
    metricPathELength g ((extChartAt I p).symm ∘ γ) a b = metricPathELength G γ a b := by
  rw [metricPathELength_eq, metricPathELength_eq]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have hsd := ((contMDiffOn_extChartAt_symm p).contMDiffAt
    (mem_interior_iff_mem_nhds.mp (htarget t ht))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgd :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp_apply t hsd hgd]
  simp only [Function.comp_apply]
  congr 2
  let v : E := mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1
  change g.inner ((extChartAt I p).symm (γ t))
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (γ t) v)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (γ t) v) = G.inner (γ t) v v
  exact (boundaryChart_metric_inner_of_interior g p (htarget t ht) v v).symm.trans
    (congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B v v) (hmetric t ht).symm)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

set_option autoImplicit false

noncomputable section

open Manifold Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] {H : Type*}
  [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M]
  [manifoldCharts : ChartedSpace H M] [manifoldSmooth : IsManifold I ∞ M]

variable [ambientFinite : FiniteDimensional ℝ E] [manifoldT2 : T2Space M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_boundaryChart_edist_le
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (p : M) (U : TopologicalSpace.Opens E) (hpU : extChartAt I p p ∈ U)
    (hmetric : ∀ y ∈ (U : Set E) ∩ range I, ∀ v w : E,
      G.inner y v w = metricFlatModelInChart g p y v w) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ riemannianClosedBallOf g p r,
      ∀ b ∈ riemannianClosedBallOf g p r,
      riemannianEDistOf G (extChartAt I p a) (extChartAt I p b) ≤
        riemannianEDistOf g a b := by
  have hnb : (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (U : Set E) ∈ 𝓝 p :=
    Filter.inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (U.isOpen.mem_nhds hpU))
  obtain ⟨R, hR, hball⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g p hnb
  let r : ℝ := R / 4
  have hr : 0 < r := div_pos hR (by norm_num)
  have hsum : ENNReal.ofReal r + (ENNReal.ofReal (2 * r) + ENNReal.ofReal r) =
      ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * r) hr.le,
      ← ENNReal.ofReal_add hr.le (by positivity : 0 ≤ 2 * r + r)]
    congr 1
    dsimp only [r]
    ring
  refine ⟨r, hr, ?_⟩
  intro a ha b hb
  change riemannianEDistOf g p a ≤ ENNReal.ofReal r at ha
  change riemannianEDistOf g p b ≤ ENNReal.ofReal r at hb
  have hap : riemannianEDistOf g a p ≤ ENNReal.ofReal r := by
    simpa only [riemannianEDistOf_comm g a p] using ha
  have hd : riemannianEDistOf g a b ≤ ENNReal.ofReal (2 * r) := by
    have h := (riemannianEDistOf_triangle g a p b).trans (add_le_add hap hb)
    simpa only [two_mul, ENNReal.ofReal_add hr.le hr.le] using h
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hεfin
  let η : ℝ := min (ε : ℝ) r
  have hη : 0 < η := lt_min hε hr
  have hηr : ENNReal.ofReal η ≤ ENNReal.ofReal r :=
    ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hηε : ENNReal.ofReal η ≤ ε := by
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (by simp)
  have hshort : riemannianEDistOf g a b <
      riemannianEDistOf g a b + ENNReal.ofReal η :=
    ENNReal.lt_add_right hεfin.ne (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨γ, hstart, hend, hγ, hlength⟩ := exists_lt_of_edistOf_lt g hshort
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (U : Set E) := by
    intro t ht
    have hprefix := edistOf_le_metricPathELength g ht.1
      (hγ.mono (Icc_subset_Icc le_rfl ht.2))
    rw [hstart] at hprefix
    have htotal := (hprefix.trans (metricPathELength_mono g γ le_rfl ht.2)).trans
      (hlength.le.trans (add_le_add le_rfl hηr))
    apply hball
    change riemannianEDistOf g p (γ t) ≤ ENNReal.ofReal R
    calc
      _ ≤ riemannianEDistOf g p a + riemannianEDistOf g a (γ t) :=
        riemannianEDistOf_triangle g p a (γ t)
      _ ≤ ENNReal.ofReal r + (riemannianEDistOf g a b + ENNReal.ofReal r) :=
        add_le_add ha htotal
      _ ≤ ENNReal.ofReal r + (ENNReal.ofReal (2 * r) + ENNReal.ofReal r) :=
        add_le_add le_rfl (add_le_add hd le_rfl)
      _ = _ := hsum
  have hmap : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 ((extChartAt I p) ∘ γ) (Icc 0 1) :=
    (contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).comp hγ
      (fun t ht => by simpa only [mem_preimage, extChartAt_source] using (hstay t ht).1)
  have hdist := edistOf_le_metricPathELength G zero_le_one hmap
  simp only [Function.comp_apply, hstart, hend] at hdist
  have heq := boundaryChart_metricPathELength g G p γ 0 1 hγ
    (fun t ht => (hstay t ⟨ht.1.le, ht.2.le⟩).1) (by
      intro t ht
      ext v w
      exact hmetric _ ⟨(hstay t ⟨ht.1.le, ht.2.le⟩).2,
        extChartAt_target_subset_range p ((extChartAt I p).map_source
          (hstay t ⟨ht.1.le, ht.2.le⟩).1)⟩ v w)
  exact (hdist.trans_eq heq).trans
    (hlength.le.trans (add_le_add le_rfl hηε))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

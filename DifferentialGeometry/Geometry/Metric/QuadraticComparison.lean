module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem continuous_tangentMap_family [IsManifold I ∞ M] (f : ℝ × M → M)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ f) :
    Continuous (fun p : ℝ × TangentBundle I M =>
      (TotalSpace.mk' E (f (p.1, p.2.proj))
        (mfderiv I I (fun x => f (p.1, x)) p.2.proj p.2.2) : TangentBundle I M)) := by
  have h1 : Continuous (fun p : ℝ × TangentBundle I M =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm
        ((TotalSpace.mk' ℝ p.1 (0 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ), p.2)) := by
    have hσ : Continuous (fun σ : ℝ =>
        (TotalSpace.mk' ℝ σ (0 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      ((hσ.comp continuous_fst).prodMk continuous_snd)
  have h2 := hf.continuous_tangentMap (by simp)
  refine (h2.comp h1).congr ?_
  rintro ⟨σ, ⟨x, u⟩⟩
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I f (σ, x) := hf.mdifferentiable (by simp) (σ, x)
  have hcomp : mfderiv I I (fun y => f (σ, y)) x =
      (mfderiv (𝓘(ℝ, ℝ).prod I) I f (σ, x)).comp
        (mfderiv I (𝓘(ℝ, ℝ).prod I) (fun y => (σ, y)) x) :=
    mfderiv_comp x hd (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [mfderiv_prod_right] at hcomp
  change _ = TotalSpace.mk' E (f (σ, x)) (mfderiv I I (fun y => f (σ, y)) x u)
  rw [hcomp]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

theorem exists_eventually_quadratic_le_of_eq_id (h : SmoothRiemannianMetric I M)
    (f : ℝ × M → M) (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ f) (sigma0 : ℝ)
    (hid : ∀ x, f (sigma0, x) = x) {K : Set M} (hK : IsCompact K) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ delta > 0, ∀ sigma, |sigma - sigma0| < delta → ∀ x ∈ K,
      ∀ u : TangentSpace I x,
        h.inner (f (sigma, x)) (mfderiv I I (fun y => f (sigma, y)) x u)
            (mfderiv I I (fun y => f (sigma, y)) x u) ≤
          Real.exp epsilon * h.inner x u u := by
  have hS : IsCompact {p : MetricUnitTangent (I := I) (M := M) h |
      MetricUnitTangent.base (I := I) (M := M) p ∈ K} := metricUnitOn_compact h hK
  have hΨ : Continuous (fun p : ℝ × TangentBundle I M =>
      h.inner (f (p.1, p.2.proj)) (mfderiv I I (fun x => f (p.1, x)) p.2.proj p.2.2)
        (mfderiv I I (fun x => f (p.1, x)) p.2.proj p.2.2)) :=
    (DifferentialGeometry.Geometry.continuous_metric_quadraticForm h).comp (continuous_tangentMap_family f hf)
  let W : Set (ℝ × MetricUnitTangent (I := I) (M := M) h) :=
    {q | h.inner (f (q.1, q.2.1.proj)) (mfderiv I I (fun x => f (q.1, x)) q.2.1.proj q.2.1.2)
        (mfderiv I I (fun x => f (q.1, x)) q.2.1.proj q.2.1.2) < Real.exp epsilon}
  have hWo : IsOpen W :=
    isOpen_lt (hΨ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  have hsub : ({sigma0} : Set ℝ) ×ˢ {p : MetricUnitTangent (I := I) (M := M) h |
      MetricUnitTangent.base (I := I) (M := M) p ∈ K} ⊆ W := by
    rintro ⟨sigma, p⟩ ⟨hsigma, -⟩
    rw [mem_singleton_iff] at hsigma
    subst hsigma
    have hfun : (fun x => f (sigma, x)) = id := funext hid
    change h.inner (f (sigma, p.1.proj)) (mfderiv I I (fun x => f (sigma, x)) p.1.proj p.1.2)
        (mfderiv I I (fun x => f (sigma, x)) p.1.proj p.1.2) < Real.exp epsilon
    rw [hfun, mfderiv_id, hid]
    have h1 : h.inner p.1.proj p.1.2 p.1.2 = 1 := p.2
    simp only [ContinuousLinearMap.id_apply]
    rw [h1]
    exact Real.one_lt_exp_iff.mpr hepsilon
  obtain ⟨u, v, hu, hv, hσu, hSv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hS hWo hsub
  obtain ⟨delta, hdelta, hball⟩ := Metric.isOpen_iff.mp hu sigma0 (hσu rfl)
  refine ⟨delta, hdelta, fun sigma hsigma x hx w => ?_⟩
  have hσu' : sigma ∈ u := hball (by simpa [Real.dist_eq] using hsigma)
  by_cases hw : w = 0
  · subst hw
    simp
  have hpos : 0 < h.inner x w w := h.pos x w hw
  set s : ℝ := Real.sqrt (h.inner x w w) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hss : s * s = h.inner x w w := by
    simpa only [hs_def, sq] using Real.sq_sqrt hpos.le
  have hunit : h.inner x (s⁻¹ • w) (s⁻¹ • w) = 1 := by
    rw [metric_smul2]
    field_simp [hs.ne']
    linarith [hss]
  let p : MetricUnitTangent (I := I) (M := M) h := ⟨(TotalSpace.mk' E x (s⁻¹ • w)), hunit⟩
  have hp : MetricUnitTangent.base (I := I) (M := M) p ∈ K := hx
  have hlt : ((sigma, p) : ℝ × MetricUnitTangent (I := I) (M := M) h) ∈ W :=
    huv (show ((sigma, p) : ℝ × MetricUnitTangent (I := I) (M := M) h) ∈ u ×ˢ v from
      ⟨hσu', hSv hp⟩)
  change h.inner (f (sigma, x)) (mfderiv I I (fun y => f (sigma, y)) x (s⁻¹ • w))
      (mfderiv I I (fun y => f (sigma, y)) x (s⁻¹ • w)) < Real.exp epsilon at hlt
  rw [map_smul, metric_smul2] at hlt
  have hm := mul_lt_mul_of_pos_right hlt (mul_pos hs hs)
  have hleft : s⁻¹ * s⁻¹ * h.inner (f (sigma, x)) (mfderiv I I (fun y => f (sigma, y)) x w)
      (mfderiv I I (fun y => f (sigma, y)) x w) * (s * s) =
      h.inner (f (sigma, x)) (mfderiv I I (fun y => f (sigma, y)) x w)
        (mfderiv I I (fun y => f (sigma, y)) x w) := by field_simp
  rw [hleft, hss] at hm
  exact hm.le

theorem exists_eventually_quadratic_close_of_continuousOn
    (G : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ) (tau0 : ℝ) (htau : tau0 ∈ A)
    (hcont : ContinuousOn (fun p : ℝ × TangentBundle I M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2) (A ×ˢ univ))
    {K : Set M} (hK : IsCompact K) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta > 0, ∀ t ∈ A, |t - tau0| < delta → ∀ x ∈ K, ∀ v : TangentSpace I x,
      (G t).inner x v v ≤ Real.exp epsilon * (G tau0).inner x v v ∧
        (G tau0).inner x v v ≤ Real.exp epsilon * (G t).inner x v v := by
  have hS : IsCompact {p : MetricUnitTangent (I := I) (M := M) (G tau0) |
      MetricUnitTangent.base (I := I) (M := M) p ∈ K} := metricUnitOn_compact (G tau0) hK
  have hΨ : Continuous (fun q : A × MetricUnitTangent (I := I) (M := M) (G tau0) =>
      (G q.1.1).inner q.2.1.proj q.2.1.2 q.2.1.2) :=
    hcont.comp_continuous (f := fun q : A × MetricUnitTangent (I := I) (M := M) (G tau0) =>
      ((q.1.1, q.2.1) : ℝ × TangentBundle I M))
      (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun q => ⟨q.1.2, mem_univ _⟩)
  let W : Set (A × MetricUnitTangent (I := I) (M := M) (G tau0)) :=
    {q | Real.exp (-epsilon) < (G q.1.1).inner q.2.1.proj q.2.1.2 q.2.1.2 ∧
      (G q.1.1).inner q.2.1.proj q.2.1.2 q.2.1.2 < Real.exp epsilon}
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const hΨ).inter (isOpen_lt hΨ continuous_const)
  have hsub : ({⟨tau0, htau⟩} : Set A) ×ˢ
      {p : MetricUnitTangent (I := I) (M := M) (G tau0) |
        MetricUnitTangent.base (I := I) (M := M) p ∈ K} ⊆ W := by
    rintro ⟨a, p⟩ ⟨ha, -⟩
    rw [mem_singleton_iff] at ha
    subst ha
    have h1 : (G tau0).inner p.1.proj p.1.2 p.1.2 = 1 := p.2
    refine ⟨?_, ?_⟩
    · change Real.exp (-epsilon) < (G tau0).inner p.1.proj p.1.2 p.1.2
      rw [h1]
      have := Real.exp_lt_exp.mpr (show -epsilon < 0 by linarith)
      simpa using this
    · change (G tau0).inner p.1.proj p.1.2 p.1.2 < Real.exp epsilon
      rw [h1]
      exact Real.one_lt_exp_iff.mpr hepsilon
  obtain ⟨u, v, hu, hv, hσu, hSv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hS hWo hsub
  obtain ⟨delta, hdelta, hball⟩ := Metric.isOpen_iff.mp hu ⟨tau0, htau⟩ (hσu rfl)
  refine ⟨delta, hdelta, fun t ht hdt x hx w => ?_⟩
  have hσu' : (⟨t, ht⟩ : A) ∈ u := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hdt)
  by_cases hw : w = 0
  · subst hw
    simp
  have hpos : 0 < (G tau0).inner x w w := (G tau0).pos x w hw
  set s : ℝ := Real.sqrt ((G tau0).inner x w w) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hss : s * s = (G tau0).inner x w w := by
    simpa only [hs_def, sq] using Real.sq_sqrt hpos.le
  have hunit : (G tau0).inner x (s⁻¹ • w) (s⁻¹ • w) = 1 := by
    rw [metric_smul2]
    field_simp [hs.ne']
    linarith [hss]
  let p : MetricUnitTangent (I := I) (M := M) (G tau0) :=
    ⟨(TotalSpace.mk' E x (s⁻¹ • w)), hunit⟩
  have hp : MetricUnitTangent.base (I := I) (M := M) p ∈ K := hx
  have hlt : ((⟨t, ht⟩, p) : A × MetricUnitTangent (I := I) (M := M) (G tau0)) ∈ W :=
    huv (show ((⟨t, ht⟩, p) : A × MetricUnitTangent (I := I) (M := M) (G tau0)) ∈ u ×ˢ v from
      ⟨hσu', hSv hp⟩)
  obtain ⟨hl, hr⟩ := hlt
  change Real.exp (-epsilon) < (G t).inner x (s⁻¹ • w) (s⁻¹ • w) at hl
  change (G t).inner x (s⁻¹ • w) (s⁻¹ • w) < Real.exp epsilon at hr
  rw [metric_smul2] at hl hr
  have hss' : 0 < s * s := mul_pos hs hs
  set a : ℝ := (G t).inner x w w with ha_def
  set c : ℝ := s⁻¹ * s⁻¹ * a with hc_def
  have hac : a = s * s * c := by
    rw [hc_def]
    field_simp
  have h3 : Real.exp epsilon * Real.exp (-epsilon) = 1 := by rw [← Real.exp_add]; simp
  rw [← hss]
  constructor
  · have := mul_lt_mul_of_pos_left hr hss'
    rw [hac]
    nlinarith [this]
  · have h2 := mul_lt_mul_of_pos_left hl hss'
    have h4 : s * s * Real.exp (-epsilon) * Real.exp epsilon <
        s * s * c * Real.exp epsilon :=
      mul_lt_mul_of_pos_right h2 (Real.exp_pos epsilon)
    have h5 : s * s * Real.exp (-epsilon) * Real.exp epsilon = s * s := by
      calc s * s * Real.exp (-epsilon) * Real.exp epsilon =
          s * s * (Real.exp epsilon * Real.exp (-epsilon)) := by ring
        _ = s * s := by rw [h3, mul_one]
    rw [h5] at h4
    rw [hac]
    nlinarith [h4]

end DifferentialGeometry.Geometry.Metric

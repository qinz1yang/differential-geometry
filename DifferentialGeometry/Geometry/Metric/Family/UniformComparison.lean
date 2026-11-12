module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.TimeSlab

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem continuousOn_tangentMap_family [IsManifold I ∞ M] (f : ℝ × M → M) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ f (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × TangentBundle I M =>
      (TotalSpace.mk' E (f (p.1, p.2.proj))
        (mfderiv I I (fun x => f (p.1, x)) p.2.proj p.2.2) : TangentBundle I M))
      (J ×ˢ univ) := by
  have hU : UniqueMDiffOn (𝓘(ℝ, ℝ).prod I) (J ×ˢ (univ : Set M)) :=
    hJ.uniqueMDiffOn.prod uniqueMDiffOn_univ
  have h1 : Continuous (fun p : ℝ × TangentBundle I M =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm
        ((TotalSpace.mk' ℝ p.1 (0 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ), p.2)) := by
    have hσ : Continuous (fun σ : ℝ =>
        (TotalSpace.mk' ℝ σ (0 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      ((hσ.comp continuous_fst).prodMk continuous_snd)
  have h2 := hf.continuousOn_tangentMapWithin (by simp) hU
  refine (h2.comp h1.continuousOn ?_).congr ?_
  · rintro ⟨σ, v⟩ ⟨hσ, -⟩
    exact ⟨hσ, mem_univ _⟩
  · rintro ⟨σ, ⟨x, u⟩⟩ ⟨hσ, -⟩
    have hsl : MDifferentiableWithinAt I (𝓘(ℝ, ℝ).prod I) (fun y : M => (σ, y)) univ x :=
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt
    have hdw : MDifferentiableWithinAt (𝓘(ℝ, ℝ).prod I) I f (J ×ˢ univ) (σ, x) :=
      (hf (σ, x) ⟨hσ, mem_univ _⟩).mdifferentiableWithinAt (by simp)
    have hcomp : mfderivWithin I I (f ∘ fun y : M => (σ, y)) univ x =
        (mfderivWithin (𝓘(ℝ, ℝ).prod I) I f (J ×ˢ univ) (σ, x)).comp
          (mfderivWithin I (𝓘(ℝ, ℝ).prod I) (fun y : M => (σ, y)) univ x) :=
      mfderivWithin_comp x hdw hsl (fun y _ => ⟨hσ, mem_univ _⟩) (uniqueMDiffWithinAt_univ I)
    rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_prod_right] at hcomp
    change TotalSpace.mk' E (f (σ, x)) (mfderiv I I (fun y => f (σ, y)) x u) = _
    change mfderiv I I (fun y => f (σ, y)) x = _ at hcomp
    rw [hcomp]
    rfl

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]

theorem eventually_uniform_pullback_comparison [CompactSpace M]
    (G : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) (hG : MetricFamilySmoothOn D G)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJD : J ⊆ D.carrier) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (f : ℝ × M → M) (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ f (J ×ˢ univ))
    (hid : ∀ x, f (t₀, x) = x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[J] t₀, ∀ (p : M) (w : TangentSpace I p),
      Real.exp (-ε) * (G t₀).inner p w w ≤
          (G s).inner (f (s, p)) (mfderiv I I (fun x => f (s, x)) p w)
            (mfderiv I I (fun x => f (s, x)) p w) ∧
      (G s).inner (f (s, p)) (mfderiv I I (fun x => f (s, x)) p w)
          (mfderiv I I (fun x => f (s, x)) p w) ≤ Real.exp ε * (G t₀).inner p w w := by
  have hQ : Continuous (fun q : {t : ℝ // t ∈ D.carrier} × TangentBundle I M =>
      (G q.1.1).inner q.2.proj q.2.2 q.2.2) := by
    have hq := tensor0SFamily_quadCont (I := I) (M := M) hG.metricTensor_cont
    simpa only [tensorQuadraticForm, Tensor0SBundle.metricTensorField_apply] using hq
  have hTF := DifferentialGeometry.RicciFlow.LongTime.continuousOn_tangentMap_family f hJ hf
  let U := MetricUnitTangent (I := I) (M := M) (G t₀)
  have hS : IsCompact {p : U | MetricUnitTangent.base (I := I) (M := M) p ∈ (univ : Set M)} :=
    metricUnitOn_compact (G t₀) isCompact_univ
  let Ψ : J × U → ℝ := fun q =>
    (G q.1.1).inner (f (q.1.1, q.2.1.proj)) (mfderiv I I (fun x => f (q.1.1, x)) q.2.1.proj q.2.1.2)
      (mfderiv I I (fun x => f (q.1.1, x)) q.2.1.proj q.2.1.2)
  have hΨ : Continuous Ψ := by
    have hr : Continuous (fun q : J × U => ((q.1.1, q.2.1) : ℝ × TangentBundle I M)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    have hT : Continuous (fun q : J × U =>
        (TotalSpace.mk' E (f (q.1.1, q.2.1.proj))
          (mfderiv I I (fun x => f (q.1.1, x)) q.2.1.proj q.2.1.2) : TangentBundle I M)) :=
      hTF.comp_continuous hr (fun q => ⟨q.1.2, mem_univ _⟩)
    have hs : Continuous (fun q : J × U => (⟨q.1.1, hJD q.1.2⟩ : {t : ℝ // t ∈ D.carrier})) :=
      (continuous_subtype_val.comp continuous_fst).subtype_mk _
    exact hQ.comp (hs.prodMk hT)
  let W : Set (J × U) := {q | Real.exp (-ε) < Ψ q ∧ Ψ q < Real.exp ε}
  have hWo : IsOpen W := (isOpen_lt continuous_const hΨ).inter (isOpen_lt hΨ continuous_const)
  have hsub : ({⟨t₀, ht₀⟩} : Set J) ×ˢ
      {p : U | MetricUnitTangent.base (I := I) (M := M) p ∈ (univ : Set M)} ⊆ W := by
    rintro ⟨a, p⟩ ⟨ha, -⟩
    rw [mem_singleton_iff] at ha
    subst ha
    have hfun : (fun x => f (t₀, x)) = id := funext hid
    have h1 : (G t₀).inner p.1.proj p.1.2 p.1.2 = 1 := p.2
    have hval : Ψ (⟨t₀, ht₀⟩, p) = 1 := by
      change (G t₀).inner (f (t₀, p.1.proj)) (mfderiv I I (fun x => f (t₀, x)) p.1.proj p.1.2)
        (mfderiv I I (fun x => f (t₀, x)) p.1.proj p.1.2) = 1
      rw [hfun, mfderiv_id, hid]
      simpa only [ContinuousLinearMap.id_apply] using h1
    refine ⟨?_, ?_⟩
    · rw [hval]
      have := Real.exp_lt_exp.mpr (show -ε < 0 by linarith)
      simpa using this
    · rw [hval]
      exact Real.one_lt_exp_iff.mpr hε
  obtain ⟨u, v, hu, -, hσu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton hS hWo hsub
  rw [nhdsWithin_eq_map_subtype_coe ht₀, Filter.eventually_map]
  filter_upwards [hu.mem_nhds (hσu rfl)] with s hs p w
  by_cases hw : w = 0
  · subst hw
    simp
  have hpos : 0 < (G t₀).inner p w w := (G t₀).pos p w hw
  set r : ℝ := Real.sqrt ((G t₀).inner p w w) with hr_def
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrr : r * r = (G t₀).inner p w w := by
    simpa only [hr_def, sq] using Real.sq_sqrt hpos.le
  have hunit : (G t₀).inner p (r⁻¹ • w) (r⁻¹ • w) = 1 := by
    rw [metric_smul2]
    field_simp [hr.ne']
    linarith [hrr]
  let q : U := ⟨(TotalSpace.mk' E p (r⁻¹ • w)), hunit⟩
  have hW : ((s, q) : J × U) ∈ W := huv ⟨hs, hSv (mem_univ _)⟩
  obtain ⟨hlo, hhi⟩ := hW
  change Real.exp (-ε) < (G s.1).inner (f (s.1, p)) (mfderiv I I (fun x => f (s.1, x)) p (r⁻¹ • w))
    (mfderiv I I (fun x => f (s.1, x)) p (r⁻¹ • w)) at hlo
  change (G s.1).inner (f (s.1, p)) (mfderiv I I (fun x => f (s.1, x)) p (r⁻¹ • w))
    (mfderiv I I (fun x => f (s.1, x)) p (r⁻¹ • w)) < Real.exp ε at hhi
  rw [map_smul, metric_smul2] at hlo hhi
  set Qw := (G s.1).inner (f (s.1, p)) (mfderiv I I (fun x => f (s.1, x)) p w)
    (mfderiv I I (fun x => f (s.1, x)) p w) with hQw
  have hrinv : r⁻¹ * r⁻¹ * (r * r) = 1 := by field_simp
  have hlo' : Real.exp (-ε) * (r * r) < Qw := by
    have := mul_lt_mul_of_pos_right hlo (mul_pos hr hr)
    calc Real.exp (-ε) * (r * r) < r⁻¹ * r⁻¹ * Qw * (r * r) := this
      _ = Qw := by rw [mul_right_comm, hrinv, one_mul]
  have hhi' : Qw < Real.exp ε * (r * r) := by
    have := mul_lt_mul_of_pos_right hhi (mul_pos hr hr)
    calc Qw = r⁻¹ * r⁻¹ * Qw * (r * r) := by rw [mul_right_comm, hrinv, one_mul]
      _ < Real.exp ε * (r * r) := this
  rw [hrr] at hlo' hhi'
  exact ⟨hlo'.le, hhi'.le⟩

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] in
theorem metricFamily_uniform_comparison_on_compact_carrier
    {D : RealTimeInterval} (G : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) D G)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.carrier)
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ J, ∀ x ∈ K, ∀ v : TangentSpace I x,
      gRef.inner x v v ≤ L ^ 2 * (G t).inner x v v ∧
      (G t).inner x v v ≤ L ^ 2 * gRef.inner x v v := by
  classical
  let P := {t : ℝ // t ∈ J} × MetricUnitTangent (I := I) gRef
  let Q : Set P := Set.univ ×ˢ {v : MetricUnitTangent (I := I) gRef |
    MetricUnitTangent.base v ∈ K}
  let f : P → ℝ := metricUnitTimeSlabRefQuad G J gRef
  have hf : Continuous f := metricUnitTimeSlabRefQuad_cont_of_bundle G J gRef
    (metricTimeBundleQuad_cont_of_metricFamilySmoothOn G hG hJD)
  have hpos (q : P) : 0 < f q := metricUnitTimeSlabRefQuad_pos G J gRef q
  have hc : IsCompact Q := by
    have : CompactSpace {t : ℝ // t ∈ J} := isCompact_iff_compactSpace.mp hJ
    exact isCompact_univ.prod (metricUnitOn_compact gRef hK)
  obtain ⟨B₁, hB₁⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B₂, hB₂⟩ := hc.exists_bound_of_continuousOn
    (hf.inv₀ (fun q => (hpos q).ne')).continuousOn
  let L := |B₁| + |B₂| + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith [abs_nonneg B₁, abs_nonneg B₂]
  have hB₁L : B₁ ≤ L ^ 2 := by
    have hB : B₁ ≤ L := by dsimp [L]; linarith [le_abs_self B₁, abs_nonneg B₂]
    nlinarith [sq_nonneg (L - 1)]
  have hB₂L : B₂ ≤ L ^ 2 := by
    have hB : B₂ ≤ L := by dsimp [L]; linarith [le_abs_self B₂, abs_nonneg B₁]
    nlinarith [sq_nonneg (L - 1)]
  refine ⟨L, hL, ?_⟩
  intro t ht x hx v
  by_cases hv : v = 0
  · subst v
    simp
  have hvpos : 0 < gRef.inner x v v := gRef.pos x v hv
  let r := Real.sqrt (gRef.inner x v v)
  have hr : 0 < r := Real.sqrt_pos.mpr hvpos
  have hrsq : r ^ 2 = gRef.inner x v v := Real.sq_sqrt hvpos.le
  let u : TangentSpace I x := r⁻¹ • v
  have hunit : gRef.inner x u u = 1 := by
    dsimp [u]
    rw [metric_smul2]
    rw [← hrsq]
    field_simp [hr.ne']
  let q : P := (⟨t, ht⟩, ⟨(⟨x, u⟩ : TangentBundle I M), hunit⟩)
  have hq : q ∈ Q := ⟨Set.mem_univ _, hx⟩
  have hfB₁ : |f q| ≤ B₁ := by simpa only [Real.norm_eq_abs] using hB₁ q hq
  have hfB₂ : |(f q)⁻¹| ≤ B₂ := by
    simpa only [Real.norm_eq_abs, Pi.inv_apply] using hB₂ q hq
  have hfupper : f q ≤ L ^ 2 := (le_abs_self _).trans (hfB₁.trans hB₁L)
  have hinv : (f q)⁻¹ ≤ L ^ 2 := (le_abs_self _).trans (hfB₂.trans hB₂L)
  have hflower : 1 ≤ L ^ 2 * f q := by
    have hh := mul_le_mul_of_nonneg_right hinv (hpos q).le
    simpa only [inv_mul_cancel₀ (hpos q).ne'] using hh
  have hscale : r ^ 2 * f q = (G t).inner x v v := by
    change r ^ 2 * (G t).inner x u u = _
    dsimp [u]
    rw [metric_smul2]
    field_simp [hr.ne']
  constructor
  · calc
      gRef.inner x v v = r ^ 2 := hrsq.symm
      _ ≤ r ^ 2 * (L ^ 2 * f q) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hflower (sq_nonneg r)
      _ = L ^ 2 * (G t).inner x v v := by rw [mul_left_comm, hscale]
  · calc
      (G t).inner x v v = r ^ 2 * f q := hscale.symm
      _ ≤ r ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hfupper (sq_nonneg r)
      _ = L ^ 2 * gRef.inner x v v := by rw [mul_comm, hrsq]

end DifferentialGeometry.Geometry.Metric

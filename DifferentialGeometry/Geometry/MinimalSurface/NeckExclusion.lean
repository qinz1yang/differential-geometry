module

public import DifferentialGeometry.Analysis.ODE.StabilityRadius
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.NeckDiskDistanceProperties

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology

open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.MinimalSurface

theorem exists_diskBoundary_eq (ζ : closedDisk) (h : ‖(ζ : ℂ)‖ = 1) :
    ∃ θ : ℝ, diskBoundary (θ : loopCircle) = ζ := by
  refine ⟨Complex.arg ζ / (2 * Real.pi), Subtype.ext ?_⟩
  rw [diskBoundary_coe]
  have h2 : (2 * Real.pi * (Complex.arg ζ / (2 * Real.pi)) : ℝ) = Complex.arg ζ := by
    field_simp
  rw [h2]
  have := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
  rw [h] at this
  simpa using this

theorem continuous_diskExtension {M : Type*} [TopologicalSpace M] (q : C(closedDisk, M)) :
    Continuous (diskExtension q) :=
  q.continuous.comp diskRetraction_lipschitz.continuous

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem ofReal_abs_sub_le_mul_curveELength_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Z : M → ℝ} {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (hZ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z (γ t))
    {L : ℝ} (hL : 0 < L)
    (hdz : ∀ t ∈ Ioo a b, ∀ w : TangentSpace 𝓘(ℝ, E) (γ t),
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z (γ t) w) ^ 2 ≤
        L ^ 2 * g.inner (γ t) w w) :
    ENNReal.ofReal |Z (γ b) - Z (γ a)| ≤
      ENNReal.ofReal L * riemannianCurveELength g γ a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set f : ℝ → ℝ := Z ∘ γ with hfdef
  have hfc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f (Icc a b) := fun t ht =>
    (hZ t ht).comp_contMDiffWithinAt t (hγ t ht)
  have hfd : ContDiffOn ℝ 1 f (Icc a b) := contMDiffOn_iff_contDiffOn.mp hfc
  have hcont : ContinuousOn f (Icc a b) := hfd.continuousOn
  have hfdA : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t := fun t ht =>
    ((hfd.differentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hder : ∀ t ∈ Ioo a b, HasDerivWithinAt f (derivWithin f (Icc a b) t) (Ioi t) t := by
    intro t ht
    have := (hfdA t ht).hasDerivAt
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact this.hasDerivWithinAt
  have hint : IntervalIntegrable (derivWithin f (Icc a b)) volume a b :=
    (hfd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).intervalIntegrable_of_Icc hlt.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hlt.le hcont hder hint
  have h1 : ENNReal.ofReal |f b - f a| ≤ ∫⁻ y in Ioc a b, ‖derivWithin f (Icc a b) y‖ₑ := by
    rw [← hFTC, intervalIntegral.integral_of_le hlt.le, ← Real.enorm_eq_ofReal_abs]
    exact enorm_integral_le_lintegral_enorm _
  refine h1.trans ?_
  have h2 : ∀ᵐ y ∂(volume.restrict (Ioc a b)),
      ‖derivWithin f (Icc a b) y‖ₑ ≤
        ENNReal.ofReal L * ENNReal.ofReal (riemannianCurveSpeed g γ y) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hyI : y ∈ Icc a b := Ioo_subset_Icc_self hy
    have hZd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z (γ y) :=
      (hZ y hyI).mdifferentiableAt one_ne_zero
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ y :=
      ((hγ y hyI).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt (Icc_mem_nhds hy.1 hy.2)
    have hD : derivWithin f (Icc a b) y =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z (γ y) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ y (1 : ℝ)) := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
      exact deriv_comp_curve hZd hγd
    have hsq := hdz y hy (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ y (1 : ℝ))
    have h0 := metric_inner_self_nonneg g (γ y) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ y (1 : ℝ))
    have hle : |derivWithin f (Icc a b) y| ≤ L * riemannianCurveSpeed g γ y := by
      rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL.le (by unfold riemannianCurveSpeed; positivity)),
        sq_abs, mul_pow, riemannianCurveSpeed, Real.sq_sqrt h0, hD]
      exact hsq
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal hle
  calc ∫⁻ y in Ioc a b, ‖derivWithin f (Icc a b) y‖ₑ
      ≤ ∫⁻ y in Ioc a b,
          ENNReal.ofReal L * ENNReal.ofReal (riemannianCurveSpeed g γ y) :=
        lintegral_mono_ae h2
    _ ≤ ∫⁻ y in Icc a b,
          ENNReal.ofReal L * ENNReal.ofReal (riemannianCurveSpeed g γ y) :=
        lintegral_mono_set Ioc_subset_Icc_self
    _ = ENNReal.ofReal L * riemannianCurveELength g γ a b := by
        rw [lintegral_const_mul' _ _ (by simp)]
        rfl

private theorem stay_or_exit_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1))
    (h0 : γ 0 ∈ Nset) (h0' : |Z (γ 0)| < R0) :
    ((∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Nset ∧ |Z (γ t)| < R0) ∧
        ENNReal.ofReal |Z (γ 1) - Z (γ 0)| ≤
          ENNReal.ofReal L * riemannianCurveELength g γ 0 1) ∨
      ENNReal.ofReal (R0 - |Z (γ 0)|) ≤
        ENNReal.ofReal L * riemannianCurveELength g γ 0 1 := by
  set B : Set M := {p : M | p ∈ Nset ∧ |Z p| < R0} with hB
  have hBopen : IsOpen B :=
    hZ.continuousOn.isOpen_inter_preimage hN (isOpen_lt continuous_abs continuous_const)
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B
  · left
    refine ⟨hall, ofReal_abs_sub_le_mul_curveELength_level_NK g zero_le_one hγ
      (fun t ht => hZ.contMDiffAt (hN.mem_nhds (hall t ht).1))
      hL (fun t ht w => hdz _ (hall t (Ioo_subset_Icc_self ht)).1
        (hall t (Ioo_subset_Icc_self ht)).2 w)⟩
  · right
    have hall' : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ B := by
      by_contra hc
      exact hall fun t ht => by
        by_contra hn
        exact hc ⟨t, ht, hn⟩
    set Bad : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ Bᶜ} with hBad
    have hBadc : IsClosed Bad :=
      hγc.preimage_isClosed_of_isClosed isClosed_Icc hBopen.isClosed_compl
    have hBadne : Bad.Nonempty := by
      obtain ⟨t, ht, hnt⟩ := hall'
      exact ⟨t, ht, hnt⟩
    have hBadbdd : BddBelow Bad := ⟨0, fun t ht => ht.1.1⟩
    set τ := sInf Bad with hτ
    have hτmem : τ ∈ Bad := hBadc.csInf_mem hBadne hBadbdd
    have hτ1 : τ ≤ 1 := hτmem.1.2
    have hτ0 : 0 ≤ τ := hτmem.1.1
    have hτpos : 0 < τ := by
      rcases hτ0.eq_or_lt with h | h
      · exfalso
        have : γ 0 ∉ B := by
          have := hτmem.2
          rw [← h] at this
          exact this
        exact this ⟨h0, h0'⟩
      · exact h
    have hbefore : ∀ t ∈ Ico (0 : ℝ) τ, γ t ∈ B := by
      intro t ht
      by_contra hnot
      have : t ∈ Bad := ⟨⟨ht.1, ht.2.le.trans hτ1⟩, hnot⟩
      exact absurd (csInf_le hBadbdd this) (not_le.mpr ht.2)
    have hτB : γ τ ∉ B := hτmem.2
    have hτcl : γ τ ∈ closure B := by
      have hmono : ContinuousWithinAt γ (Ico 0 τ) τ :=
        (hγc τ ⟨hτ0, hτ1⟩).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hτ1))
      have : (𝓝[Ico 0 τ] τ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hτpos.ne]
        exact ⟨hτ0, le_rfl⟩
      exact mem_closure_of_tendsto hmono (eventually_nhdsWithin_of_forall hbefore)
    have hτN : γ τ ∈ Nset := hcl hτcl
    have hτZ : R0 ≤ |Z (γ τ)| := by
      by_contra hlt
      exact hτB ⟨hτN, not_le.mp hlt⟩
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hτ1
    have hFTC := ofReal_abs_sub_le_mul_curveELength_level_NK g hτ0 (hγ.mono hsub)
      (fun t ht => by
        rcases ht.2.eq_or_lt with h | h
        · rw [h]; exact hZ.contMDiffAt (hN.mem_nhds hτN)
        · exact hZ.contMDiffAt (hN.mem_nhds (hbefore t ⟨ht.1, h⟩).1))
      hL
      (fun t ht w => hdz _ (hbefore t ⟨ht.1.le, ht.2⟩).1
        (hbefore t ⟨ht.1.le, ht.2⟩).2 w)
    have hmono : riemannianCurveELength g γ 0 τ ≤ riemannianCurveELength g γ 0 1 :=
      lintegral_mono_set (Icc_subset_Icc le_rfl hτ1)
    have hreal : R0 - |Z (γ 0)| ≤ |Z (γ τ) - Z (γ 0)| := by
      have := abs_sub_abs_le_abs_sub (Z (γ τ)) (Z (γ 0))
      linarith
    calc ENNReal.ofReal (R0 - |Z (γ 0)|) ≤ ENNReal.ofReal |Z (γ τ) - Z (γ 0)| :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal L * riemannianCurveELength g γ 0 τ := hFTC
      _ ≤ ENNReal.ofReal L * riemannianCurveELength g γ 0 1 := by gcongr

private theorem chain_exit_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L) {n : ℕ} {c : ℕ → ℂ} (hc : ∀ i ≤ n, c i ∈ Metric.ball (0 : ℂ) 1)
    (h0 : diskExtension q (c 0) ∈ Nset) (h0' : |Z (diskExtension q (c 0))| < R0)
    (hn : ¬ (diskExtension q (c n) ∈ Nset ∧ |Z (diskExtension q (c n))| < R0)) :
    ENNReal.ofReal (R0 - |Z (diskExtension q (c 0))|) ≤
      ENNReal.ofReal L *
        ∑ i ∈ Finset.range n, diskSegLength g q (c i) (c (i + 1)) := by
  set U := diskExtension q with hU
  set a₀ := Z (U (c 0)) with ha₀
  have key : ∀ m ≤ n,
      ((∀ i ≤ m, U (c i) ∈ Nset ∧ |Z (U (c i))| < R0) ∧
        ENNReal.ofReal |Z (U (c m)) - a₀| ≤
          ENNReal.ofReal L *
            ∑ i ∈ Finset.range m, diskSegLength g q (c i) (c (i + 1))) ∨
      ENNReal.ofReal (R0 - |a₀|) ≤
        ENNReal.ofReal L *
          ∑ i ∈ Finset.range m, diskSegLength g q (c i) (c (i + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      left
      refine ⟨fun i hi => ?_, by simp [ha₀]⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      exact ⟨h0, h0'⟩
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have hcm : c m ∈ Metric.ball (0 : ℂ) 1 := hc m hm'
      have hcm1 : c (m + 1) ∈ Metric.ball (0 : ℂ) 1 := hc (m + 1) hm
      rw [Finset.sum_range_succ]
      rcases ih hm' with ⟨hin, hlen⟩ | hex
      · have hseg := stay_or_exit_level_NK g hN hZ hcl hdz hL
          (diskSegCurve_contMDiffOn hq hcm hcm1) (by simpa using (hin m le_rfl).1)
          (by simpa using (hin m le_rfl).2)
        simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel] at hseg
        have hσ : diskSegLength g q (c m) (c (m + 1)) =
            riemannianCurveELength g (U ∘ fun t : ℝ => c m + t • (c (m + 1) - c m)) 0 1 := rfl
        rcases hseg with ⟨hall, hlen2⟩ | hex2
        · left
          refine ⟨fun i hi => ?_, ?_⟩
          · rcases hi.eq_or_lt with rfl | hlt
            · simpa using hall 1 ⟨zero_le_one, le_rfl⟩
            · exact hin i (Nat.lt_succ_iff.mp hlt)
          · calc ENNReal.ofReal |Z (U (c (m + 1))) - a₀|
                ≤ ENNReal.ofReal (|Z (U (c (m + 1))) - Z (U (c m))| + |Z (U (c m)) - a₀|) := by
                  apply ENNReal.ofReal_le_ofReal
                  have := abs_sub_le (Z (U (c (m + 1)))) (Z (U (c m))) a₀
                  linarith
              _ ≤ ENNReal.ofReal |Z (U (c (m + 1))) - Z (U (c m))| +
                    ENNReal.ofReal |Z (U (c m)) - a₀| := ENNReal.ofReal_add_le
              _ ≤ ENNReal.ofReal L * diskSegLength g q (c m) (c (m + 1)) +
                    ENNReal.ofReal L *
                      ∑ i ∈ Finset.range m, diskSegLength g q (c i) (c (i + 1)) :=
                  add_le_add (by rw [hσ]; exact hlen2) hlen
              _ = ENNReal.ofReal L *
                    (∑ i ∈ Finset.range m, diskSegLength g q (c i) (c (i + 1)) +
                      diskSegLength g q (c m) (c (m + 1))) := by ring
        · right
          calc ENNReal.ofReal (R0 - |a₀|)
              ≤ ENNReal.ofReal ((R0 - |Z (U (c m))|) + |Z (U (c m)) - a₀|) := by
                apply ENNReal.ofReal_le_ofReal
                have := abs_sub_abs_le_abs_sub (Z (U (c m))) a₀
                linarith
            _ ≤ ENNReal.ofReal (R0 - |Z (U (c m))|) +
                  ENNReal.ofReal |Z (U (c m)) - a₀| := ENNReal.ofReal_add_le
            _ ≤ ENNReal.ofReal L * diskSegLength g q (c m) (c (m + 1)) +
                  ENNReal.ofReal L *
                    ∑ i ∈ Finset.range m, diskSegLength g q (c i) (c (i + 1)) :=
                add_le_add (by rw [hσ]; exact hex2) hlen
            _ = ENNReal.ofReal L *
                  (∑ i ∈ Finset.range m, diskSegLength g q (c i) (c (i + 1)) +
                    diskSegLength g q (c m) (c (m + 1))) := by ring
      · right
        exact hex.trans (by gcongr; exact le_self_add)
  rcases key n le_rfl with ⟨hin, _⟩ | hex
  · exact absurd (hin n le_rfl) hn
  · exact hex

private theorem ofReal_div_le_diskEDist_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L) {z₀ w : ℂ}
    (h0 : diskExtension q z₀ ∈ Nset) (h0' : |Z (diskExtension q z₀)| < R0)
    (hw' : ¬ (diskExtension q w ∈ Nset ∧ |Z (diskExtension q w)| < R0)) :
    ENNReal.ofReal ((R0 - |Z (diskExtension q z₀)|) / L) ≤ diskEDist g q z₀ w := by
  change ENNReal.ofReal ((R0 - |Z (diskExtension q z₀)|) / L) ≤
    DifferentialGeometry.Geometry.chainEDist (Metric.ball (0 : ℂ) 1)
      (diskSegLength g q) z₀ w
  rw [DifferentialGeometry.Geometry.chainEDist_eq_iInf]
  refine le_iInf fun n => le_iInf fun c => le_iInf fun hc => ?_
  have hchain := chain_exit_level_NK g hq hN hZ hcl hdz hL hc.2.2 (by rw [hc.1]; exact h0)
    (by rw [hc.1]; exact h0') (by rw [hc.2.1]; exact hw')
  rw [hc.1] at hchain
  rw [ENNReal.ofReal_div_of_pos hL]
  refine (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).2 ?_
  simpa [mul_comm] using hchain

private theorem ofReal_bandBound_le_diskEDist_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hR0 : 0 < R0)
    (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L) {z₀ w : ℂ}
    (h0 : diskExtension q z₀ ∈ Nset) (hz : Z (diskExtension q z₀) = 0)
    (hw' : ¬ (diskExtension q w ∈ Nset ∧ |Z (diskExtension q w)| < R0)) :
    ENNReal.ofReal (R0 / L) ≤ diskEDist g q z₀ w := by
  have h0' : |Z (diskExtension q z₀)| < R0 := by
    rw [hz, abs_zero]
    exact hR0
  have h := ofReal_div_le_diskEDist_level_NK g hq hN hZ hcl hdz hL h0 h0' hw'
  simpa [hz, abs_zero] using h

private theorem mem_band_of_diskEDist_lt_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hR0 : 0 < R0)
    (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L) {z₀ w : ℂ}
    (h0 : diskExtension q z₀ ∈ Nset) (hz : Z (diskExtension q z₀) = 0)
    (hlt : diskEDist g q z₀ w < ENNReal.ofReal (R0 / L)) :
    diskExtension q w ∈ Nset ∧ |Z (diskExtension q w)| < R0 := by
  by_contra hw'
  exact absurd (ofReal_bandBound_le_diskEDist_level_NK g hq hN hZ hR0 hcl hdz hL h0 hz hw')
    (not_le.mpr hlt)

private theorem isCompact_diskEBall_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hR0 : 0 < R0)
    (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L)
    (htrace : ∀ ζ : closedDisk, ‖(ζ : ℂ)‖ = 1 →
      q ζ ∉ closure {p : M | p ∈ Nset ∧ |Z p| < R0})
    {z₀ : ℂ} (h0 : diskExtension q z₀ ∈ Nset) (hz : Z (diskExtension q z₀) = 0)
    {r : ℝ} (hr : r < R0 / L) :
    IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
      diskEDist g q z₀ z ≤ ENNReal.ofReal r} := by
  set K : Set ℂ := {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
    diskEDist g q z₀ z ≤ ENNReal.ofReal r} with hK
  set B : Set M := {p : M | p ∈ Nset ∧ |Z p| < R0} with hB
  have hUc := continuous_diskExtension q
  have hKband : ∀ z ∈ K, diskExtension q z ∈ B := fun z hzK =>
    mem_band_of_diskEDist_lt_level_NK g hq hN hZ hR0 hcl hdz hL h0 hz
      (hzK.2.trans_lt (ENNReal.ofReal_lt_ofReal_iff (div_pos hR0 hL) |>.mpr hr)) |> fun h => h
  have hKsub : K ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hzK =>
    Metric.ball_subset_closedBall hzK.1
  have hclosed : IsClosed K := by
    rw [← closure_subset_iff_isClosed]
    intro z hzcl
    have hzcb : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      closure_minimal hKsub Metric.isClosed_closedBall hzcl
    have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by
      by_contra hnot
      have hnorm : ‖z‖ = 1 := by
        have h1 : ‖z‖ ≤ 1 := by simpa using hzcb
        have h2 : ¬ ‖z‖ < 1 := by simpa using hnot
        exact le_antisymm h1 (not_lt.mp h2)
      have hmem : diskExtension q z ∈ closure B := by
        have h1 : diskExtension q z ∈ closure (diskExtension q '' K) :=
          image_closure_subset_closure_image hUc ⟨z, hzcl, rfl⟩
        exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hKband w hw) h1
      have := htrace ⟨z, hzcb⟩ hnorm
      rw [← diskExtension_coe q ⟨z, hzcb⟩] at this
      exact this hmem
    refine ⟨hzball, ?_⟩
    obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzball
    have hS : Metric.closedBall z (ε₀ / 2) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw =>
      hsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith))
    obtain ⟨C, hC⟩ := exists_diskEDist_le g hq hS
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
    have hδ : 0 < min (ε₀ / 2) ((ε : ℝ) / (C + 1)) := lt_min (by linarith) (by positivity)
    obtain ⟨y, hyK, hyd⟩ := Metric.mem_closure_iff.mp hzcl _ hδ
    have hyz : dist z y < min (ε₀ / 2) ((ε : ℝ) / (C + 1)) := hyd
    have hyS : y ∈ Metric.closedBall z (ε₀ / 2) := by
      rw [Metric.mem_closedBall, dist_comm]
      exact (hyz.trans_le (min_le_left _ _)).le
    have hzS : z ∈ Metric.closedBall z (ε₀ / 2) := Metric.mem_closedBall_self (by linarith)
    have hstep := hC y hyS z hzS
    have hCle : (C : ℝ≥0∞) * (‖z - y‖₊ : ℝ≥0∞) ≤ ε := by
      have hnn : C * ‖z - y‖₊ ≤ ε := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have h1 : ‖z - y‖ < (ε : ℝ) / (C + 1) := by
          rw [← dist_eq_norm]
          exact hyz.trans_le (min_le_right _ _)
        calc (C : ℝ) * ‖z - y‖ ≤ (C : ℝ) * ((ε : ℝ) / (C + 1)) :=
              mul_le_mul_of_nonneg_left h1.le C.2
          _ ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [C.2]
      exact_mod_cast hnn
    calc diskEDist g q z₀ z
        ≤ diskEDist g q z₀ y + diskEDist g q y z := diskEDist_triangle g q
      _ ≤ ENNReal.ofReal r + ε := add_le_add hyK.2 (hstep.trans hCle)
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1) hclosed hKsub

private theorem exists_diskEDist_eq_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hR0 : 0 < R0)
    (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L)
    (htrace : ∀ ζ : closedDisk, ‖(ζ : ℂ)‖ = 1 →
      q ζ ∉ closure {p : M | p ∈ Nset ∧ |Z p| < R0})
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (h0 : diskExtension q z₀ ∈ Nset) (hz : Z (diskExtension q z₀) = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R0 / L) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z = ENNReal.ofReal r := by
  set B : Set M := {p : M | p ∈ Nset ∧ |Z p| < R0} with hB
  have hUc := continuous_diskExtension q
  set zs : ℝ → ℂ := fun s => z₀ + s • (1 - z₀) with hzs
  have hzsc : Continuous zs := by fun_prop
  have hU1 : diskExtension q 1 ∉ closure B := by
    have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have := htrace ⟨1, h1⟩ (by simp)
    rwa [← diskExtension_coe q ⟨1, h1⟩] at this
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), diskExtension q (zs s) ∈ (closure B)ᶜ := by
    have hc : ContinuousAt (fun s => diskExtension q (zs s)) 1 :=
      (hUc.comp hzsc).continuousAt
    have h1 : diskExtension q (zs 1) ∈ (closure B)ᶜ := by
      have : zs 1 = 1 := by simp [hzs]
      rw [this]
      exact hU1
    exact hc.eventually (isClosed_closure.isOpen_compl.mem_nhds h1)
  obtain ⟨s₁, ⟨hs₁B, hs₁pos⟩, hs₁lt⟩ : ∃ s₁ : ℝ,
      (diskExtension q (zs s₁) ∈ (closure B)ᶜ ∧ 0 < s₁) ∧ s₁ < 1 :=
    (((hev.filter_mono nhdsWithin_le_nhds).and
      ((lt_mem_nhds (one_pos : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1)).exists
  have hz₀n : ‖z₀‖ < 1 := by simpa using hz₀
  set ρ' : ℝ := (1 - s₁) * ‖z₀‖ + s₁ with hρ'
  have hρ'lt : ρ' < 1 := by nlinarith [norm_nonneg z₀]
  have hznorm : ∀ s ∈ Icc (0 : ℝ) s₁, ‖zs s‖ ≤ ρ' := by
    intro s hs
    have h1 : zs s = (1 - s) • z₀ + s • (1 : ℂ) := by
      simp only [hzs]
      module
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
      Real.norm_of_nonneg hs.1, norm_one]
    nlinarith [norm_nonneg z₀, hs.2, hs.1]
  have hSsub : Metric.closedBall (0 : ℂ) ρ' ⊆ Metric.ball (0 : ℂ) 1 := fun w hw =>
    lt_of_le_of_lt (by simpa using hw) hρ'lt
  have hmem : ∀ s ∈ Icc (0 : ℝ) s₁, zs s ∈ Metric.closedBall (0 : ℂ) ρ' := fun s hs => by
    simpa using hznorm s hs
  have hz0mem : z₀ ∈ Metric.closedBall (0 : ℂ) ρ' := by
    have := hmem 0 ⟨le_rfl, hs₁pos.le⟩
    simpa [hzs] using this
  obtain ⟨C, hC⟩ := exists_diskEDist_le g hq hSsub
  have hfin : ∀ s ∈ Icc (0 : ℝ) s₁, diskEDist g q z₀ (zs s) ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      (hC z₀ hz0mem (zs s) (hmem s hs))
  set φ : ℝ → ℝ := fun s => (diskEDist g q z₀ (zs s)).toReal with hφ
  have hlip : ∀ s ∈ Icc (0 : ℝ) s₁, ∀ s' ∈ Icc (0 : ℝ) s₁,
      φ s ≤ φ s' + C * (‖1 - z₀‖ * |s - s'|) := by
    intro s hs s' hs'
    have htri := diskEDist_triangle g q (z := z₀) (w := zs s') (u := zs s)
    have hb := hC (zs s') (hmem s' hs') (zs s) (hmem s hs)
    have hnorm : ‖zs s - zs s'‖ = ‖1 - z₀‖ * |s - s'| := by
      have : zs s - zs s' = (s - s') • (1 - z₀) := by simp only [hzs]; module
      rw [this, norm_smul, Real.norm_eq_abs, mul_comm]
    have hfin' := hfin s' hs'
    have hle : diskEDist g q z₀ (zs s) ≤
        diskEDist g q z₀ (zs s') + (C : ℝ≥0∞) * (‖zs s - zs s'‖₊ : ℝ≥0∞) :=
      htri.trans (add_le_add le_rfl hb)
    have hne : diskEDist g q z₀ (zs s') + (C : ℝ≥0∞) * (‖zs s - zs s'‖₊ : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin', ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩
    have := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_add hfin' (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, coe_nnnorm, hnorm] at this
    exact this
  have hlipschitz : LipschitzOnWith (C * ‖1 - z₀‖₊) φ (Icc (0 : ℝ) s₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have h1 := hlip s hs s' hs'
    have h2 := hlip s' hs' s hs
    rw [abs_sub_comm s' s] at h2
    push_cast
    constructor <;>
      nlinarith [mul_nonneg C.2 (mul_nonneg (norm_nonneg (1 - z₀)) (abs_nonneg (s - s')))]
  have hcont : ContinuousOn φ (Icc (0 : ℝ) s₁) := hlipschitz.continuousOn
  have hφ0 : φ 0 = 0 := by
    simp [hφ, hzs, diskEDist_self g q hz₀]
  have hφ1 : R0 / L ≤ φ s₁ := by
    have hnotB : ¬ (diskExtension q (zs s₁) ∈ Nset ∧ |Z (diskExtension q (zs s₁))| < R0) :=
      fun h => hs₁B (subset_closure h)
    have hlower := ofReal_bandBound_le_diskEDist_level_NK g hq hN hZ hR0 hcl hdz hL h0 hz hnotB
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin s₁ ⟨hs₁pos.le, le_rfl⟩)).mp hlower
  obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc hs₁pos.le hcont
    (show r ∈ Icc (φ 0) (φ s₁) from ⟨by rw [hφ0]; exact hr0, hr.trans hφ1⟩)
  refine ⟨zs s, hSsub (hmem s hs), ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin s hs)]
  exact congrArg ENNReal.ofReal hφs

private theorem eventually_scalar_of_diskEDist_level_NK
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    {R0 L : ℝ} (hR0 : 0 < R0)
    (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    (hL : 0 < L) [FiniteDimensional ℝ E] [CompleteSpace E]
    {sigma : ℝ} (hR : ∀ p ∈ Nset, |Z p| < R0 → sigma ≤ metricScalarAt g p)
    {z₀ : ℂ} (h0 : diskExtension q z₀ ∈ Nset) (hz : Z (diskExtension q z₀) = 0)
    {r : ℝ} (hr : r < R0 / L) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
      ∀ᶠ w in 𝓝 z, sigma ≤ metricScalarAt g (diskExtension q w) := by
  intro z _ hd
  have hb := mem_band_of_diskEDist_lt_level_NK g hq hN hZ hR0 hcl hdz hL h0 hz
    (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (div_pos hR0 hL)).mpr hr))
  have hBopen : IsOpen {p : M | p ∈ Nset ∧ |Z p| < R0} :=
    hZ.continuousOn.isOpen_inter_preimage hN (isOpen_lt continuous_abs continuous_const)
  have hev : ∀ᶠ w in 𝓝 z, diskExtension q w ∈ {p : M | p ∈ Nset ∧ |Z p| < R0} :=
    (continuous_diskExtension q).continuousAt.eventually (hBopen.mem_nhds hb)
  exact hev.mono fun w hw => hR _ hw.1 hw.2

theorem _root_.DifferentialGeometry.Geometry.not_mem_middle_levelSet_of_stability_radius
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset)
    {R0 L sigma : ℝ} (hR0 : 0 < R0) (hL : 0 < L) (hsigma : 0 < sigma)
    (hgap : 2 * Real.pi * Real.sqrt (2 / (3 * sigma)) < R0 / L)
    {Z : M → ℝ} (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < R0} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < R0 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ L ^ 2 * g.inner p w w)
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (hR : ∀ p ∈ Nset, |Z p| < R0 → sigma ≤ metricScalarAt g p)
    (htrace : ∀ θ : loopCircle, diskTrace q θ ∉ closure {p : M | p ∈ Nset ∧ |Z p| < R0})
    (hIMS05 : ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        diskEDist g q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, sigma ≤ metricScalarAt g (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * sigma))) :
    ∀ ζ : closedDisk, ¬ (q ζ ∈ Nset ∧ Z (q ζ) = 0) := by
  let β : ℝ := 2 * Real.pi * Real.sqrt (2 / (3 * sigma))
  let r : ℝ := (β + R0 / L) / 2
  have hβ0 : 0 ≤ β := by
    dsimp [β]
    positivity
  have hβr : β < r := by
    dsimp [r]
    linarith
  have hrR0 : r < R0 / L := by
    dsimp [r]
    linarith
  have hr0 : 0 < r := lt_of_le_of_lt hβ0 hβr
  rintro ζ ⟨hζN, hζ0⟩
  have htrace' : ∀ ξ : closedDisk, ‖(ξ : ℂ)‖ = 1 →
      q ξ ∉ closure {p : M | p ∈ Nset ∧ |Z p| < R0} := by
    intro ξ hξ
    obtain ⟨θ, hθ⟩ := exists_diskBoundary_eq ξ hξ
    have := htrace (θ : loopCircle)
    rwa [show diskTrace q (θ : loopCircle) = q ξ by
      rw [← hθ]; rfl] at this
  have hzball : (ζ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    by_contra hnot
    have hnorm : ‖(ζ : ℂ)‖ = 1 := by
      have h1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
      have h2 : ¬ ‖(ζ : ℂ)‖ < 1 := by simpa using hnot
      exact le_antisymm h1 (not_lt.mp h2)
    exact htrace' ζ hnorm (subset_closure ⟨hζN, by simpa [hζ0] using hR0⟩)
  have h0 : diskExtension q (ζ : ℂ) ∈ Nset := by rwa [diskExtension_coe]
  have hz : Z (diskExtension q (ζ : ℂ)) = 0 := by rwa [diskExtension_coe]
  have hcompact := isCompact_diskEBall_level_NK g hq hN hZ hR0 hcl hdz hL htrace' h0 hz hrR0
  have hexists := exists_diskEDist_eq_level_NK g hq hN hZ hR0 hcl hdz hL htrace' hzball h0 hz
    hr0.le hrR0.le
  have hevent := eventually_scalar_of_diskEDist_level_NK g hq hN hZ hR0 hcl hdz hL hR h0 hz hrR0
  have hle := hIMS05 (ζ : ℂ) r hzball hr0 hcompact hexists hevent
  exact absurd hle (not_le.mpr hβr)

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
  (hq : DiskSmoothInterior (E := E) q) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
  (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
  (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < 20} ⊆ Nset)
  (hdz : ∀ p ∈ Nset, |Z p| < 20 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ 4 * g.inner p w w)

include hq hN hZ hcl hdz in
theorem not_mem_middle_sphere_of_stability_bound
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (hR : ∀ p ∈ Nset, |Z p| < 20 → 1 / 2 ≤ metricScalarAt g p)
    (htrace : ∀ θ : loopCircle, diskTrace q θ ∉ closure {p : M | p ∈ Nset ∧ |Z p| < 20})
    (hIMS05 : ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        diskEDist g q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, 1 / 2 ≤ metricScalarAt g (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) :
    ∀ ζ : closedDisk, ¬ (q ζ ∈ Nset ∧ Z (q ζ) = 0) := by
  have hgap : 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))) < 20 / 2 := by
    have hb := DifferentialGeometry.Analysis.two_pi_sqrt_two_div_three_half_lt_eight
    norm_num at hb ⊢
    linarith
  exact DifferentialGeometry.Geometry.not_mem_middle_levelSet_of_stability_radius (R0 := 20) (L := 2) (sigma := 1 / 2)
    g hq hN (by norm_num) (by norm_num) (by norm_num) hgap hZ hcl
      (fun p hp hz w => by
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        simpa [h4] using hdz p hp hz w) hR htrace hIMS05

include hq hN hZ hcl hdz in
theorem not_mem_middle_sphere_of_weighted_stability
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (hR : ∀ p ∈ Nset, |Z p| < 20 → 1 / 2 ≤ metricScalarAt g p)
    (htrace : ∀ θ : loopCircle, diskTrace q θ ∉ closure {p : M | p ∈ Nset ∧ |Z p| < 20})
    (hIMS05 : ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        diskEDist g q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, 1 / 2 ≤ metricScalarAt g (diskExtension q w)) →
      ∃ L : ℝ, r ≤ L ∧ 1 / 2 * L ^ 2 ≤ 8 * Real.pi ^ 2 / 3) :
    ∀ ζ : closedDisk, ¬ (q ζ ∈ Nset ∧ Z (q ζ) = 0) := by
  have hgap : 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))) < 20 / 2 := by
    have hb := DifferentialGeometry.Analysis.two_pi_sqrt_two_div_three_half_lt_eight
    norm_num at hb ⊢
    linarith
  refine DifferentialGeometry.Geometry.not_mem_middle_levelSet_of_stability_radius (R0 := 20) (L := 2) (sigma := 1 / 2)
    g hq hN (by norm_num) (by norm_num) (by norm_num) hgap hZ hcl
      (fun p hp hz w => by
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        simpa [h4] using hdz p hp hz w) hR htrace ?_
  intro z₀ r hz₀ hr hK hS hRz
  obtain ⟨L, hrL, hL⟩ := hIMS05 z₀ r hz₀ hr hK hS hRz
  exact DifferentialGeometry.Analysis.le_two_pi_sqrt_of_mul_sq_le (σ := 1 / 2)
    (by norm_num) (hr.le.trans hrL) hrL hL

end Main


end DifferentialGeometry.Geometry.MinimalSurface

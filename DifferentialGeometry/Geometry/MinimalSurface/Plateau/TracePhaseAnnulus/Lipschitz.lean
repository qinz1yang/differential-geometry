import Mathlib.Analysis.Calculus.Rademacher
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TracePhaseAnnulus
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Lipschitz
import DifferentialGeometry.Geometry.Measure.Area.CurveFactorization

section

noncomputable section

open Set Filter Function MeasureTheory Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem cylinderArea_tracePhaseAnnulus_eq_zero_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) {δ : loopCircle → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) :
    cylinderArea g (tracePhaseAnnulus γ δ) = 0 := by
  let φ : ℂ → ℝ := fun z => (1 - z.re) * ψ z.im + z.re * z.im
  have hφLip : ∃ K : ℝ≥0, LipschitzOnWith K φ unitSquare := by
    obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hψ.continuous.continuousOn
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (by norm_num))
    refine ⟨⟨(C : ℝ) + B + 2, by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro z hz w hw
    have hza : z.re ∈ Icc (0 : ℝ) 1 := hz.1
    have hzb : z.im ∈ Icc (0 : ℝ) 1 := hz.2
    have hwa : w.re ∈ Icc (0 : ℝ) 1 := hw.1
    have hwb : w.im ∈ Icc (0 : ℝ) 1 := hw.2
    have hψb : |ψ z.im - ψ w.im| ≤ (C : ℝ) * |z.im - w.im| := by
      simpa [Real.dist_eq] using hψ.dist_le_mul z.im w.im
    have hBw : |ψ w.im| ≤ B := by
      simpa [Real.norm_eq_abs] using hB w.im hwb
    have hb1 : |ψ w.im - z.im| ≤ B + 1 := by
      calc
        |ψ w.im - z.im| ≤ |ψ w.im| + |z.im| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (ψ w.im) (-z.im)
        _ ≤ B + 1 := by
          have : |z.im| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [hzb.1], hzb.2⟩
          linarith
    have h1 : |1 - z.re| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hza.1, hza.2]
    have hwr : |w.re| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hwa.1], hwa.2⟩
    have hform : φ z - φ w =
        (1 - z.re) * (ψ z.im - ψ w.im) +
          (w.re - z.re) * (ψ w.im - z.im) + w.re * (z.im - w.im) := by
      simp only [φ]
      ring
    have htri : |φ z - φ w| ≤
        |1 - z.re| * |ψ z.im - ψ w.im| +
          |w.re - z.re| * |ψ w.im - z.im| + |w.re| * |z.im - w.im| := by
      rw [hform]
      calc
        |(1 - z.re) * (ψ z.im - ψ w.im) +
            (w.re - z.re) * (ψ w.im - z.im) + w.re * (z.im - w.im)| ≤
            |(1 - z.re) * (ψ z.im - ψ w.im) +
              (w.re - z.re) * (ψ w.im - z.im)| + |w.re * (z.im - w.im)| :=
          abs_add_le _ _
        _ ≤ (|(1 - z.re) * (ψ z.im - ψ w.im)| +
              |(w.re - z.re) * (ψ w.im - z.im)|) + |w.re * (z.im - w.im)| := by
          gcongr
          exact abs_add_le _ _
        _ = |1 - z.re| * |ψ z.im - ψ w.im| +
              |w.re - z.re| * |ψ w.im - z.im| + |w.re| * |z.im - w.im| := by
          rw [abs_mul, abs_mul, abs_mul]
    have hbound : |φ z - φ w| ≤
        ((C : ℝ) + 1) * |z.im - w.im| + (B + 1) * |w.re - z.re| := by
      have hterm1 : |1 - z.re| * |ψ z.im - ψ w.im| ≤
          1 * ((C : ℝ) * |z.im - w.im|) :=
        mul_le_mul h1 hψb (abs_nonneg _) zero_le_one
      have hterm2 : |w.re - z.re| * |ψ w.im - z.im| ≤ (B + 1) * |w.re - z.re| := by
        calc
          |w.re - z.re| * |ψ w.im - z.im| ≤ |w.re - z.re| * (B + 1) :=
            mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
          _ = (B + 1) * |w.re - z.re| := by ring
      have hterm3 : |w.re| * |z.im - w.im| ≤ 1 * |z.im - w.im| :=
        mul_le_mul hwr (le_refl _) (abs_nonneg _) zero_le_one
      calc
        |φ z - φ w| ≤ |1 - z.re| * |ψ z.im - ψ w.im| +
            |w.re - z.re| * |ψ w.im - z.im| + |w.re| * |z.im - w.im| := htri
        _ ≤ 1 * ((C : ℝ) * |z.im - w.im|) + (B + 1) * |w.re - z.re| +
            1 * |z.im - w.im| := by
          exact add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = ((C : ℝ) + 1) * |z.im - w.im| + (B + 1) * |w.re - z.re| := by ring
    have hd_im : |z.im - w.im| ≤ dist z w := by
      simpa [Complex.sub_im, dist_eq_norm] using Complex.abs_im_le_norm (z - w)
    have hd_re : |w.re - z.re| ≤ dist z w := by
      have h := Complex.abs_re_le_norm (w - z)
      rw [Complex.sub_re] at h
      simpa [dist_eq_norm, norm_sub_rev] using h
    change |φ z - φ w| ≤ ((C : ℝ) + B + 2) * dist z w
    calc
      |φ z - φ w| ≤ ((C : ℝ) + 1) * |z.im - w.im| + (B + 1) * |w.re - z.re| := hbound
      _ ≤ ((C : ℝ) + 1) * dist z w + (B + 1) * dist z w := by
        exact add_le_add (mul_le_mul_of_nonneg_left hd_im (by positivity))
          (mul_le_mul_of_nonneg_left hd_re (by positivity))
      _ = ((C : ℝ) + B + 2) * dist z w := by ring
  obtain ⟨K, hK⟩ := hφLip
  obtain ⟨Φ, hΦLip, hΦeq⟩ := hK.extend_real
  have hEqOn : EqOn (cylinderLift (tracePhaseAnnulus γ δ))
      (fun z => γ (Φ z : loopCircle)) unitSquare := by
    intro z hz
    rw [cylinderLift_tracePhaseAnnulus hδ]
    exact congrArg (fun t : ℝ => γ (t : loopCircle)) (hΦeq hz)
  let S : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}
  have hSopen : IsOpen S :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hSsub : S ⊆ unitSquare := by
    intro z hz
    exact ⟨⟨le_of_lt hz.1.1, le_of_lt hz.1.2⟩,
      ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
  have hmem : ∀ᵐ z ∂volume.restrict unitSquare,
      z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem isCompact_unitSquare.measurableSet,
      ae_restrict_of_ae (ae_complex_re_ne 0), ae_restrict_of_ae (ae_complex_re_ne 1),
      ae_restrict_of_ae (ae_complex_im_ne 0), ae_restrict_of_ae (ae_complex_im_ne 1)]
      with z hz h0 h1 h2 h3
    exact ⟨⟨lt_of_le_of_ne hz.1.1 h0.symm, lt_of_le_of_ne hz.1.2 h1⟩,
      ⟨lt_of_le_of_ne hz.2.1 h2.symm, lt_of_le_of_ne hz.2.2 h3⟩⟩
  have harea : riemannianArea g (cylinderLift (tracePhaseAnnulus γ δ)) unitSquare =
      riemannianArea g (fun z => γ (Φ z : loopCircle)) unitSquare := by
    apply integral_congr_ae
    filter_upwards [hmem] with z hz
    exact riemannianAreaDensity_congr g (by
      filter_upwards [hSopen.mem_nhds hz] with w hw
      exact hEqOn (hSsub hw))
  change riemannianArea g (cylinderLift (tracePhaseAnnulus γ δ)) unitSquare = 0
  have hzero : riemannianArea g ((fun t : ℝ => γ (t : loopCircle)) ∘ Φ) unitSquare = 0 :=
    riemannianArea_eq_zero_of_comp_curve g hγ hΦLip unitSquare
  rw [harea]
  exact hzero

omit [FiniteDimensional ℝ E] in
theorem cylinderArea_tracePhaseAnnulusStrip_eq_zero_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) {δ : loopCircle → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) :
    cylinderArea g (tracePhaseAnnulusStrip γ δ) = 0 := by
  have heq : ∀ᵐ z ∂volume.restrict unitSquare,
      riemannianAreaDensity g (cylinderLift (tracePhaseAnnulusStrip γ δ)) z =
        riemannianAreaDensity g (cylinderLift (tracePhaseAnnulus γ δ)) z := by
    have hmem : ∀ᵐ z ∂volume.restrict unitSquare, z.re ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [ae_restrict_mem isCompact_unitSquare.measurableSet,
        ae_restrict_of_ae (ae_complex_re_ne 0), ae_restrict_of_ae (ae_complex_re_ne 1)]
        with z hz h0 h1
      exact ⟨lt_of_le_of_ne hz.1.1 h0.symm, lt_of_le_of_ne hz.1.2 h1⟩
    filter_upwards [hmem] with z hz
    exact riemannianAreaDensity_congr g (by
      filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz] with w hw
      simp only [cylinderLift, tracePhaseAnnulusStrip,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw)])
  exact (integral_congr_ae heq).trans
    (cylinderArea_tracePhaseAnnulus_eq_zero_of_lipschitz g hγ hψ hδ)

variable [T3Space M]

theorem exists_spanning_disk_area_eq_of_lipschitz_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {Lγ : ℝ≥0} (hγL : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤
      (Lγ : ℝ≥0∞) * edist s t)
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    (hp : ∀ t, ψ (t + 1) = ψ t + 1)
    {u : C(closedDisk, M)} {L : ℝ≥0}
    (htr : ∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ (ψ t : loopCircle))
    (hL : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ v ∈ spanningDiskCompetitors g γ, riemannianDiskArea g v = riemannianDiskArea g u := by
  have hper : Periodic (fun t => ψ t - t) 1 := by
    intro t
    change ψ (t + 1) - (t + 1) = ψ t - t
    rw [hp]
    ring
  let δ : loopCircle → ℝ := hper.lift
  have hδ (t : ℝ) : δ (t : loopCircle) = ψ t - t := hper.lift_coe t
  have hδL : LipschitzWith (C + 1) δ := by
    apply loop_lipschitz_of_lift
    exact hψ.sub (LipschitzWith.id)
  obtain ⟨B, hB⟩ := tracePhaseAnnulus_lipschitzOn_strip g hγL hδL
  obtain ⟨A, hA⟩ := tracePhaseAnnulusStrip_lipschitz_of_strip g hB
  let H := tracePhaseAnnulusStrip γ δ
  have hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (A : ℝ≥0∞) * edist p q := hA
  have hU := diskExtension_riemannian_lipschitz g hL
  have hglue (θ : loopCircle) : diskExtension u (AddCircle.toCircle θ : ℂ) = H (0, θ) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change diskExtension u (diskBoundary (t : loopCircle)) =
      tracePhaseAnnulusStrip γ δ (0, (t : loopCircle))
    rw [diskExtension_coe, htr]
    exact (tracePhaseAnnulusStrip_zero hδ
      (σ := affineCircleMap ψ hψ.continuous hp) (fun _ => rfl) (t : loopCircle)).symm
  obtain ⟨Kv, hKv⟩ := attachDiskAnnulus_riemannian_lipschitz g hU hH hglue
  let v : C(closedDisk, M) := ⟨fun z => attachDiskAnnulus (diskExtension u) H z,
    (continuous_of_riemannian_lipschitz g hKv).comp continuous_subtype_val⟩
  refine ⟨v, ⟨?_, Kv, fun z w => hKv z w⟩, ?_⟩
  · ext θ
    change attachDiskAnnulus (diskExtension u) H (AddCircle.toCircle θ : ℂ) = γ θ
    rw [attachDiskAnnulus_boundary]
    exact tracePhaseAnnulusStrip_one θ
  · rw [riemannianDiskArea_eq_of_extension g v
      (attachDiskAnnulus (diskExtension u) H) (fun _ => rfl),
      attachDiskAnnulus_area g hU hH hglue,
      cylinderArea_tracePhaseAnnulusStrip_eq_zero_of_lipschitz g hγ hψ hδ, add_zero]
    rfl

end DifferentialGeometry.Geometry

end

end

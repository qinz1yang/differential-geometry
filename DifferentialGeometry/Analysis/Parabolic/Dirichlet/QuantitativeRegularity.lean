module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.InteriorRegularity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialUniqueness
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialDifferenceQuotient

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

theorem exists_uniform_ae_hasWeakPartialDeriv_localWeakPartial_norm_le
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    (α : M) {Ω Ω' Ω'' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hΩ' : IsOpen Ω') (hΩ'' : IsOpen Ω'')
    (hΩ'c : IsCompact (closure Ω')) (hΩ'Ω : closure Ω' ⊆ Ω)
    (hΩ''c : IsCompact (closure Ω''))
    {η : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω'') {r : ℝ} (hr : 0 < r)
    (hroom : Metric.cthickening r (closure Ω'') ⊆ Ω')
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, Integration.Measure.Chart.chartDensity (I := I_hs) q α
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) = 1)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ Ω,
      ∀ ξ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ,
      lam * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        DifferentialGeometry.Analysis.Elliptic.invGramOnEuclid (I := I_hs)
          (G.metric t) α i j y * ξ i * ξ j)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀
      (f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q))
      (u : timeL2 (H1ComplDirichlet q) T), IsWeakEvolutionSolution hG hT hreg X a Bx Bv
        (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u → ∀ i k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      ∃ v : Lp ℝ 2 (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)),
        ‖v‖ ≤ Real.sqrt (C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T) +
          L * ‖dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i‖ * ‖u‖ ∧
        ∀ᵐ t ∂(timeMeasure T).restrict (Icc t₀ t₁), DeGiorgi.HasWeakPartialDeriv k
          (fun z => v (t, z)) (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀ := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ :=
    exists_uniform_integral_Icc_diffQuot_weakPartial_le
      (hG := hG) (hT := hT) (hreg := hreg) (hX := hX) (htrace := htrace) hXcont hacont α hΩ hΩc hΩs
      hΩ' hΩ'' hΩ'c hΩ'Ω hΩ''c hη hηc hηs hr hroom φ hφ hXsmooth hηb hlam hcoer ht₀ ht₁
  have hroom' : Metric.cthickening (min δ r) (tsupport η) ⊆ Ω :=
    (Metric.cthickening_mono (min_le_right δ r) _).trans
      ((Metric.cthickening_subset_of_subset r (hηs.trans subset_closure)).trans
        (hroom.trans (subset_closure.trans hΩ'Ω)))
  let μ := (timeMeasure T).restrict (Icc t₀ t₁)
  obtain ⟨L, hL, hsecond⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_ae_hasWeakPartialDeriv_family_norm_le_of_diffQuot
      (μ := μ) hΩ hη hηc hΩ₀ hηone
      (fun i => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i)
  refine ⟨C, L, hC, hL, ?_⟩
  intro f₀ u hu i k
  have huμ : MemLp u 2 μ := (Lp.memLp u).mono_measure Measure.restrict_le_self
  let uμ := huμ.toLp u
  have huμeq : uμ =ᵐ[μ] u := huμ.coeFn_toLp
  have huμnorm : ‖uμ‖ ≤ ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hΩ₀Ω : Ω₀ ⊆ Ω := by
    intro z hz
    apply hroom'
    exact Metric.self_subset_cthickening _
      (subset_tsupport η (by change η z ≠ 0; rw [hηone z hz]; norm_num))
  have hboundμ : ∀ (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) (h : ℝ),
      |h| ≤ min δ r →
      (∫ t, (∑ i, ∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (uμ t)) z) ^ 2) ∂μ) ≤
        C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T := by
    intro k h hh
    let F : H1ComplDirichlet q → ℝ := fun x =>
      ∑ i, ∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i x) z) ^ 2
    have heq : (∫ t, F (uμ t) ∂μ) = ∫ t, F (u t) ∂μ :=
      integral_congr_ae (huμeq.fun_comp F)
    exact heq.trans_le (hbound f₀ u hu k h (hh.trans (min_le_left _ _)))
  have hC' : 0 ≤ C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T :=
    mul_nonneg hC (integral_nonneg fun t => sq_nonneg _)
  obtain ⟨v, hv, hvweak⟩ := hsecond uμ hC' (lt_min hδ hr) hroom' hboundμ i k
  refine ⟨v, ?_, ?_⟩
  · calc
      ‖v‖ ≤ Real.sqrt (C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T) +
          L * ‖dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i‖ * ‖uμ‖ := hv
      _ ≤ Real.sqrt (C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T) +
          L * ‖dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i‖ * ‖u‖ := by
        nlinarith [mul_le_mul_of_nonneg_left huμnorm
          (mul_nonneg hL (norm_nonneg (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i)))]
  · filter_upwards [hvweak, huμeq.fun_comp
      (fun x => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i x)] with t ht hteq
    have hsource : (fun z => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (uμ t) z)
        =ᵐ[volume.restrict Ω₀]
          fun z => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) z :=
      (Lp.ext_iff.mp hteq).filter_mono (ae_mono (Measure.restrict_mono hΩ₀Ω le_rfl))
    exact DeGiorgi.HasWeakPartialDeriv.congr_ae ht hsource
      (EventuallyEq.refl (ae (volume.restrict Ω₀)) (fun z => v (t, z)))

theorem IsWeakEvolutionSolution.exists_ae_hasWeakPartialDeriv_localWeakPartial_norm_le
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω Ω' Ω'' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hΩ' : IsOpen Ω') (hΩ'' : IsOpen Ω'')
    (hΩ'c : IsCompact (closure Ω')) (hΩ'Ω : closure Ω' ⊆ Ω)
    (hΩ''c : IsCompact (closure Ω''))
    {η : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω'') {r : ℝ} (hr : 0 < r)
    (hroom : Metric.cthickening r (closure Ω'') ⊆ Ω')
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, Integration.Measure.Chart.chartDensity (I := I_hs) q α
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) = 1)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ Ω,
      ∀ ξ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ,
      lam * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        DifferentialGeometry.Analysis.Elliptic.invGramOnEuclid (I := I_hs)
          (G.metric t) α i j y * ξ i * ξ j)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ i k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      ∃ v : Lp ℝ 2 (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)),
        ‖v‖ ≤ Real.sqrt (C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T) +
          L * ‖dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i‖ * ‖u‖ ∧
        ∀ᵐ t ∂(timeMeasure T).restrict (Icc t₀ t₁), DeGiorgi.HasWeakPartialDeriv k
          (fun z => v (t, z)) (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀ := by
  obtain ⟨C, L, hC, hL, hbound⟩ := exists_uniform_ae_hasWeakPartialDeriv_localWeakPartial_norm_le
    (hG := hG) (hT := hT) (hreg := hreg) (hX := hX) (htrace := htrace)
    hXcont hacont α hΩ hΩc hΩs hΩ' hΩ'' hΩ'c hΩ'Ω hΩ''c
      hη hηc hηs hr hroom φ hφ hXsmooth hηb hlam hcoer ht₀ ht₁ hΩ₀ hηone
  exact ⟨C, L, hC, hL, hbound f₀ u hu⟩

theorem exists_uniform_local_weak_second_derivative_norm_bound_of_cutoff
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    (α : M) {Ω Ω' Ω'' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hΩ' : IsOpen Ω') (hΩ'' : IsOpen Ω'')
    (hΩ'c : IsCompact (closure Ω')) (hΩ'Ω : closure Ω' ⊆ Ω)
    (hΩ''c : IsCompact (closure Ω''))
    {η : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω'') {r : ℝ} (hr : 0 < r)
    (hroom : Metric.cthickening r (closure Ω'') ⊆ Ω')
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, Integration.Measure.Chart.chartDensity (I := I_hs) q α
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) = 1)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ Ω,
      ∀ ξ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ,
      lam * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        DifferentialGeometry.Analysis.Elliptic.invGramOnEuclid (I := I_hs)
          (G.metric t) α i j y * ξ i * ξ j)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀
      (f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q))
      (u : timeL2 (H1ComplDirichlet q) T), IsWeakEvolutionSolution hG hT hreg X a Bx Bv
        (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u → ∀ i k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      ∀ H : Lp ℝ 2 (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)),
        (∀ᵐ t ∂(timeMeasure T).restrict (Icc t₀ t₁), DeGiorgi.HasWeakPartialDeriv k
          (fun z => H (t, z)) (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) →
        ‖H‖ ≤ Real.sqrt (C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T) +
          L * ‖dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i‖ * ‖u‖ := by
  obtain ⟨C, L, hC, hL, hsecond⟩ :=
    exists_uniform_ae_hasWeakPartialDeriv_localWeakPartial_norm_le
      (hG := hG) (hT := hT) (hreg := hreg) (hX := hX) (htrace := htrace)
      hXcont hacont α hΩ hΩc hΩs hΩ' hΩ'' hΩ'c hΩ'Ω hΩ''c
      hη hηc hηs hr hroom φ hφ hXsmooth hηb hlam hcoer ht₀ ht₁ hΩ₀ hηone
  refine ⟨C, L, hC, hL, ?_⟩
  intro f₀ u hu i k H hH
  obtain ⟨v, hv, hvweak⟩ := hsecond f₀ u hu i k
  have heq := Sobolev.Euclidean.lp_eq_of_ae_hasWeakPartialDeriv hΩ₀ (by norm_num)
    k (fun t => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t))
    H v hH hvweak
  rwa [heq]

theorem IsWeakEvolutionSolution.exists_local_weak_second_derivative_norm_bound_of_cutoff
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω Ω' Ω'' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hΩ' : IsOpen Ω') (hΩ'' : IsOpen Ω'')
    (hΩ'c : IsCompact (closure Ω')) (hΩ'Ω : closure Ω' ⊆ Ω)
    (hΩ''c : IsCompact (closure Ω''))
    {η : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω'') {r : ℝ} (hr : 0 < r)
    (hroom : Metric.cthickening r (closure Ω'') ⊆ Ω')
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, Integration.Measure.Chart.chartDensity (I := I_hs) q α
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin n))).symm z)) = 1)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ Ω,
      ∀ ξ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ,
      lam * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        DifferentialGeometry.Analysis.Elliptic.invGramOnEuclid (I := I_hs)
          (G.metric t) α i j y * ξ i * ξ j)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ i k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      ∀ H : Lp ℝ 2 (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)),
        (∀ᵐ t ∂(timeMeasure T).restrict (Icc t₀ t₁), DeGiorgi.HasWeakPartialDeriv k
          (fun z => H (t, z)) (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) →
        ‖H‖ ≤ Real.sqrt (C * ∫ t, ‖u t‖ ^ 2 ∂timeMeasure T) +
          L * ‖dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i‖ * ‖u‖ := by
  obtain ⟨C, L, hC, hL, hbound⟩ := exists_uniform_local_weak_second_derivative_norm_bound_of_cutoff
    (hG := hG) (hT := hT) (hreg := hreg) (hX := hX) (htrace := htrace)
    hXcont hacont α hΩ hΩc hΩs hΩ' hΩ'' hΩ'c hΩ'Ω hΩ''c
      hη hηc hηs hr hroom φ hφ hXsmooth hηb hlam hcoer ht₀ ht₁ hΩ₀ hηone
  exact ⟨C, L, hC, hL, hbound f₀ u hu⟩

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

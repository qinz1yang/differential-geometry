module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.GradientTimeRegularity
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.ThirdWeakDerivative
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakSpatialDerivative

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private theorem exists_lp_h1_hessian_cutoff_of_joint_partials
    (q : SmoothRiemannianMetric I_hs M) (α : M)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀c : IsCompact (closure Ω₀))
    (hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {T t₀ t₁ : ℝ} {η : EuStd → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Ω₀) :
    let μ₀ := (timeMeasure T).restrict (Icc t₀ t₁)
    ∀ H₀ : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
    ∀ K : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
      (∀ i j k, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv k
        (fun z => K i j k (t, z)) (fun z => H₀ i j (t, z)) Ω₀) →
      ∃ v : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Lp (H1ComplDirichlet q) 2 μ₀,
        (∀ i j, ∀ᵐ t ∂μ₀,
          (H1ComplDirichletToLp q (v i j t) : M → ℝ) =ᵐ[
            riemannianVolumeMeasure (I := I_hs) (M := M) q]
            chartPullback I_hs α (fun z => η z * H₀ i j (t, z))) ∧
        ∀ i j k, ∀ᵐ t ∂μ₀,
          (dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k (v i j t) : EuStd → ℝ) =ᵐ[
            volume.restrict Ω₀]
            fun z => η z * K i j k (t, z) +
              fderiv ℝ η z (EuclideanSpace.single k 1) * H₀ i j (t, z) := by
  intro μ₀ H₀ K hK
  classical
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hηc : HasCompactSupport η :=
    hΩ₀c.of_isClosed_subset (isClosed_tsupport η) (hηs.trans subset_closure)
  have hcutoff (i j : Fin (Module.finrank ℝ EuN)) :=
    exists_lp_h1ComplDirichlet_chartPullback_mul_of_joint_weak_partials
      q α hΩ₀ hΩ₀c hΩ₀s hη hηc hηs (H₀ i j) (K i j) (hK i j)
  let v : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
      Lp (H1ComplDirichlet q) 2 μ₀ := fun i j => Classical.choose (hcutoff i j)
  have hv (i j : Fin (Module.finrank ℝ EuN)) := Classical.choose_spec (hcutoff i j)
  refine ⟨v, hv, ?_⟩
  intro i j k
  exact ((hv i j).and ((hK i j k).and
    (((Lp.memLp (H₀ i j)).prodMk_left htwo).and
      ((Lp.memLp (K i j k)).prodMk_left htwo)))).mono
    fun t ht => dirichletLocalWeakPartialLp_eq_ae_of_chartPullback_mul
      (P := fun z => H₀ i j (t, z)) (H := fun z => K i j k (t, z)) (η := η)
      q α hΩ₀ hΩ₀c hΩ₀s (v i j t) ht.1 ht.2.2.1 ht.2.2.2 k ht.2.1 hη hηc

theorem IsWeakEvolutionSolution.exists_lp_h1_hessian_chartPullback_mul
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
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T) (ht₀₁ : t₀ ≤ t₁)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηs : tsupport η ⊆ Ω₀) :
    let μ₀ := (timeMeasure T).restrict (Icc t₀ t₁)
    ∀ H₀ : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
      (∀ i j, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
        (fun z => H₀ i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) →
      ∃ K : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
        (∀ i j k, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv k
          (fun z => K i j k (t, z)) (fun z => H₀ i j (t, z)) Ω₀) ∧
        ∃ v : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Lp (H1ComplDirichlet q) 2 μ₀,
        (∀ i j, ∀ᵐ t ∂μ₀,
          (H1ComplDirichletToLp q (v i j t) : M → ℝ) =ᵐ[
            riemannianVolumeMeasure (I := I_hs) (M := M) q]
            chartPullback I_hs α (fun z => η z * H₀ i j (t, z))) ∧
        ∀ i j k, ∀ᵐ t ∂μ₀,
          (dirichletLocalWeakPartialLp q α hΩ₀
            (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
            (hΩ₀Ω.trans (subset_closure.trans hΩs)) k (v i j t) : EuStd → ℝ) =ᵐ[
              volume.restrict Ω₀]
            fun z => η z * K i j k (t, z) +
              fderiv ℝ η z (EuclideanSpace.single k 1) * H₀ i j (t, z) := by
  intro μ₀ H₀ hH₀
  classical
  obtain ⟨K, hK⟩ := hu.exists_local_third_weak_derivative hXcont hacont
    α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω H₀ hH₀
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  refine ⟨K, hK, ?_⟩
  exact exists_lp_h1_hessian_cutoff_of_joint_partials (T := T) (t₀ := t₀) (t₁ := t₁)
    (η := η) q α hΩ₀ hΩ₀c hΩ₀s hη hηs H₀ K hK

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
end

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem IsWeakEvolutionSolution.exists_timeH1_weighted_hessian_dual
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
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T) (ht₀₁ : t₀ < t₁)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c : EuStd → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hcs : tsupport c ⊆ Ω₀) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    ∀ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun z => H i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) →
      ∀ i j, ∃ w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (t₁ - t₀),
        ∀ᵐ s ∂timeMeasure (t₁ - t₀), ∀ v : H1ComplDirichlet q,
          w.toFun s v = ∫ z in Ω₀, H i j (t₀ + s, z) * c z *
            H1ComplDirichletToLp q v
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) := by
  intro μ H hH i j
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  obtain ⟨z, hz⟩ := hu.exists_timeH1_localWeakPartial (n := n) (M := M) (q := q) (D := D)
    (G := G) (hG := hG) (T := T) (hT := hT) (hreg := hreg) (X := X) (a := a) (Bx := Bx)
    (Bv := Bv) (hX := hX) (htrace := htrace) (f₀ := f₀) (u := u) (Ω := Ω)
    (t₀ := t₀) (t₁ := t₁) (Ω₀ := Ω₀)
    hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω i
  have hI : Icc t₀ t₁ ⊆ Icc (0 : ℝ) T :=
    fun t ht => ⟨ht₀.le.trans ht.1, ht.2.trans ht₁.le⟩
  have hshift : MeasurePreserving (fun s : ℝ => t₀ + s)
      (timeMeasure (t₁ - t₀)) μ :=
    measurePreserving_add_right_timeMeasure_restrict (T := T) (t₀ := t₀) (t₁ := t₁) hI
  have hweak : ∀ᵐ s ∂timeMeasure (t₁ - t₀), DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t₀ + s, x)) (z.toFun s) Ω₀ := by
    filter_upwards [hz, hshift.quasiMeasurePreserving.ae
      (p := fun t => DeGiorgi.HasWeakPartialDeriv j (fun x => H i j (t, x))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) (hH i j)] with s hzs hHs
    intro φ hφ hφc hφs
    refine (integral_congr_ae ?_).trans (hHs φ hφ hφc hφs)
    filter_upwards [hzs] with x hx
    exact congrArg (· * fderiv ℝ φ x (EuclideanSpace.single j 1)) hx
  obtain ⟨w, hw, _⟩ := exists_timeH1_weighted_weak_partial_dual (n := n) (M := M)
    (Ω := Ω₀) (c := c) (T := t₁ - t₀) q α hΩ₀ hΩ₀c hΩ₀s
    hc hcs j z (fun p => H i j (t₀ + p.1, p.2))
    (hshift.quasiMeasurePreserving.ae
      (p := fun t => MemLp (fun x => H i j (t, x)) 2 (volume.restrict Ω₀))
      ((Lp.memLp (H i j)).prodMk_left (by norm_num))) hweak
  exact ⟨w, hw⟩

theorem IsWeakEvolutionSolution.exists_timeH1_cutoff_hessian_mass_dual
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
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T) (ht₀₁ : t₀ < t₁)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηs : tsupport η ⊆ Ω₀) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    ∀ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun z => H i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) →
      ∃ v : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Lp (H1ComplDirichlet q) 2 μ,
        (∀ i j, ∀ᵐ t ∂μ,
          (H1ComplDirichletToLp q (v i j t) : M → ℝ) =ᵐ[
            riemannianVolumeMeasure (I := I_hs) (M := M) q]
            chartPullback I_hs α (fun z => η z * H i j (t, z))) ∧
        ∀ i j, ∃ w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (t₁ - t₀),
          ∀ᵐ s ∂timeMeasure (t₁ - t₀), ∀ z : H1ComplDirichlet q,
            w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v i j (t₀ + s)))
              (H1ComplDirichletToLp q z) := by
  intro μ H hH
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  obtain ⟨_, _, v, hv, _⟩ := hu.exists_lp_h1_hessian_chartPullback_mul
    (n := n) (M := M) (q := q) (D := D) (G := G) (hG := hG) (T := T) (hT := hT)
    (hreg := hreg) (X := X) (a := a) (Bx := Bx) (Bv := Bv) (hX := hX) (htrace := htrace)
    (f₀ := f₀) (u := u) (Ω := Ω) (t₀ := t₀) (t₁ := t₁) (Ω₀ := Ω₀) (η := η)
    hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁.le hΩ₀ hΩ₀Ω hη hηs H hH
  refine ⟨v, hv, ?_⟩
  intro i j
  obtain ⟨z, hz⟩ := hu.exists_timeH1_localWeakPartial
    (n := n) (M := M) (q := q) (D := D) (G := G) (hG := hG) (T := T) (hT := hT)
    (hreg := hreg) (X := X) (a := a) (Bx := Bx) (Bv := Bv) (hX := hX) (htrace := htrace)
    (f₀ := f₀) (u := u) (Ω := Ω) (t₀ := t₀) (t₁ := t₁) (Ω₀ := Ω₀)
    hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω i
  have hI : Icc t₀ t₁ ⊆ Icc (0 : ℝ) T :=
    fun t ht => ⟨ht₀.le.trans ht.1, ht.2.trans ht₁.le⟩
  have hshift : MeasurePreserving (fun s : ℝ => t₀ + s)
      (timeMeasure (t₁ - t₀)) μ :=
    measurePreserving_add_right_timeMeasure_restrict (T := T) (t₀ := t₀) (t₁ := t₁) hI
  have hweak : ∀ᵐ s ∂timeMeasure (t₁ - t₀), DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t₀ + s, x)) (z.toFun s) Ω₀ :=
    (hz.and (hshift.quasiMeasurePreserving.ae
      (p := fun t => DeGiorgi.HasWeakPartialDeriv j (fun x => H i j (t, x))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) (hH i j))).mono
      (fun _ hs φ hφ hφc hφs =>
        (integral_congr_ae (hs.1.mono (fun x hx =>
          congrArg (· * fderiv ℝ φ x (EuclideanSpace.single j 1)) hx))).trans
            (hs.2 φ hφ hφc hφs))
  exact exists_timeH1_mass_dual_of_chartPullback_weak_partial
    (n := n) (M := M) (Ω := Ω₀) (η := η) (T := t₁ - t₀) q α hΩ₀ hΩ₀c hΩ₀s
    hη hηs j z (fun p => H i j (t₀ + p.1, p.2))
    (hshift.quasiMeasurePreserving.ae
      (p := fun t => MemLp (fun x => H i j (t, x)) 2 (volume.restrict Ω₀))
      ((Lp.memLp (H i j)).prodMk_left (by norm_num)))
    hweak (fun s => v i j (t₀ + s)) (hshift.quasiMeasurePreserving.ae
      (p := fun t => (H1ComplDirichletToLp q (v i j t) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * H i j (t, z))) (hv i j))

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

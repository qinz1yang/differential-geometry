import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletWeakChartCutoff
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.InteriorRegularity

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem IsWeakEvolutionSolution.exists_lp_h1_gradient_chartPullback_mul
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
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
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuN)) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuN) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt EuN (TangentSpace I_hs) α).baseSet))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (k : Fin (Module.finrank ℝ EuN)) :
    ∃ v : Lp (H1ComplDirichlet q) 2 ((timeMeasure T).restrict (Icc t₀ t₁)), ∀ᵐ t ∂(timeMeasure T).restrict (Icc t₀ t₁),
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (u t) z) := by
  let μ := (timeMeasure T).restrict (Icc t₀ t₁)
  have hμle : μ ≤ timeMeasure T := Measure.restrict_le_self
  have hbetween : ∃ Ω₀ : Set EuStd, IsOpen Ω₀ ∧ tsupport η ⊆ Ω₀ ∧ closure Ω₀ ⊆ Ω ∧
      IsCompact (closure Ω₀) :=
    exists_open_between_and_isCompact_closure hηc.isCompact hΩ hηs
  obtain ⟨Ω₀, hΩ₀, hKΩ₀, hΩ₀Ω, hΩ₀c⟩ := hbetween
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  have humem : MemLp u 2 μ := (Lp.memLp u).mono_measure hμle
  let uμ : Lp (H1ComplDirichlet q) 2 μ := humem.toLp u
  let A : H1ComplDirichlet q →L[ℝ] Lp ℝ 2 (volume.restrict Ω₀) :=
    dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k
  let B : H1ComplDirichlet q →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k
  let P : Lp (Lp ℝ 2 (volume.restrict Ω₀)) 2 μ := A.compLpL 2 μ uμ
  have hWe : ∀ i : Fin (Module.finrank ℝ EuN),
      ∃ v : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
        ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i (fun z => v (t, z))
          (B (u t) : EuStd → ℝ) Ω₀ :=
    hu.exists_ae_hasWeakPartialDeriv_localWeakPartial_on hXcont hacont
      α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω k
  choose W hW using hWe
  have hPae : ∀ᵐ t ∂μ, (P t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
      (A (u t) : EuStd → ℝ) :=
    ((A.coeFn_compLpL uμ).and
      (MemLp.coeFn_toLp humem)).mono fun t ht =>
        Filter.Eventually.of_forall fun z =>
          congrArg (fun f : Lp ℝ 2 (volume.restrict Ω₀) => f z)
            (ht.1.trans (congrArg A ht.2))
  have hgrad (t : ℝ) :
      (B (u t) : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
        A (u t) := by
    have ho : DeGiorgi.HasWeakPartialDeriv k (B (u t) : EuStd → ℝ)
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ :=
      DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub
        (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (u t))
    have hi : DeGiorgi.HasWeakPartialDeriv k (A (u t) : EuStd → ℝ)
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ :=
      hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k (u t)
    have hLo : LocallyIntegrable (B (u t) : EuStd → ℝ) (volume.restrict Ω₀) :=
      ((Lp.memLp (B (u t))).mono_measure
        (Measure.restrict_mono hsub le_rfl)).locallyIntegrable (one_le_two : (1 : ℝ≥0∞) ≤ 2)
    have hLi : LocallyIntegrable (A (u t) : EuStd → ℝ) (volume.restrict Ω₀) :=
      (Lp.memLp (A (u t))).locallyIntegrable (one_le_two : (1 : ℝ≥0∞) ≤ 2)
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₀ ho hi hLo hLi
  have hweak : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i (fun z => W i (t,z)) (P t) Ω₀ :=
    fun i =>
      ((hW i).and hPae).mono fun t ht =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae
          hΩ₀ i ((hgrad t).trans ht.2.symm) ht.1
  have hvprod : ∃ v : Lp (H1ComplDirichlet q) 2 μ, ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * P t z) :=
    exists_lp_h1ComplDirichlet_chartPullback_mul_of_weak_partials
      q α hΩ₀ hΩ₀c hΩ₀s hη hηc hKΩ₀ P W hweak
  obtain ⟨v, hv⟩ := hvprod
  refine ⟨v, ?_⟩
  filter_upwards [hv, hPae] with t ht hp
  have hfg : (P t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
      B (u t) := hp.trans (hgrad t).symm
  have hall : ∀ᵐ z ∂volume, z ∈ Ω₀ →
      (P t : EuStd → ℝ) z = (B (u t) : EuStd → ℝ) z :=
    (ae_restrict_iff' hΩ₀.measurableSet).mp hfg
  exact ht.trans
    ((DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback_ae_eq_of_ae_eq q α)
      (show (fun z => η z * (P t : EuStd → ℝ) z) =ᵐ[volume]
          (fun z => η z * (B (u t) : EuStd → ℝ) z) from
        hall.mono fun z hz => by
          by_cases hz' : z ∈ tsupport η
          · exact congrArg (fun r => η z * r) (hz (hKΩ₀ hz'))
          · simp only [image_eq_zero_of_notMem_tsupport hz', zero_mul]))

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

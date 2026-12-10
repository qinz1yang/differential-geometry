module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ClosedInterval
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

open Set Filter
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

private theorem fixed_domain_metric_limit
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M))
    (hS : ∀ i, IsSolutionOn (S i) D)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (g : ℝ → SmoothRiemannianMetric I P.M)
    (hconv : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S (rho i)).metric t) (g t) P.metric < epsilon)
    (htime : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ᶠ i in atTop,
      ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q ((S i).metric s) ((S i).metric t) P.metric x ≤
          L * |s - t|) :
    IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
      ∀ (x : P.M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × P.M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
            (g p.1) x p.2 i j)
          (Icc a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let X : Foundations.PointedFlowSeq (I := I) := {
    D := Analysis.TimeInterval.RealTimeInterval.closed a b hab.le
    term := fun i => {
      M := P.M
      topology := P.topology
      charted := P.charted
      smooth := P.smooth
      sigmaCompact := P.sigmaCompact
      t2 := P.t2
      t2TangentBundle := P.t2TangentBundle
      basepoint := P.basepoint
      S := (S i)
      isSolution := isSolutionOn_timeRestrict (hS i) hslab hreg } }
  let Phi : Foundations.PointedCGHMaps (I := I) X P id := {
    partialDiffeomorph := fun _ => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) P.M
    source_exhausts := ⟨fun _ => isOpen_univ, fun _ => subset_univ _,
      fun _ _ => ⟨0, fun _ _ => subset_univ _⟩⟩
    base_mem := fun _ => mem_univ _
    basepoint_map := fun _ => rfl }
  obtain ⟨bf₀⟩ := Fields.nonempty_bumpFamily Phi
  let bf : Fields.BumpFamily Phi := {
    bf₀ with
    chi := fun _ _ => 1
    chi_smooth := fun _ => contMDiff_const
    chi_mem_Icc := fun _ _ => ⟨zero_le_one, le_rfl⟩
    chi_support := fun _ => subset_univ _
    chi_one := fun _ => ⟨univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩ }
  have hsrc : Fields.SourceIsSigmaCompact Phi := fun _ => isSigmaCompact_univ
  have htgt : Fields.TargetIsSigmaCompact Phi := fun _ => isSigmaCompact_univ
  have hG (i : ℕ) (t : ℝ) : Fields.gSeqExt Phi P.metric bf hsrc i t =
      (S i).metric t := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have h := Fields.gSeqExt_inner_of_mem Phi P.metric bf hsrc i t x (mem_univ _) v w
    change _ = (1 : ℝ) • (Fields.sourceMetric Phi i t).inner ⟨x, mem_univ _⟩ v w +
      (1 - 1 : ℝ) • P.metric.inner x v w at h
    rw [one_smul, sub_self, zero_smul, add_zero] at h
    refine h.trans ((DifferentialGeometry.RicciFlow.Compactness.Fields.pointed_srcMetric_inner_eq_pullback
      Phi hsrc i t x (mem_univ _) v w).trans ?_)
    change ((S i).metric t).inner x (mfderiv I I id x v) (mfderiv I I id x w) = _
    rw [mfderiv_id]
    rfl
  let co : Fields.FlowMetricConvergenceData Phi P.metric bf hsrc a b := {
    φ := rho
    strictMono := hrho
    gInf := g
    convergence := by
      intro K hK p epsilon hepsilon
      obtain ⟨N, hN⟩ := hconv K hK p epsilon hepsilon
      exact ⟨N, fun i hi t ht => by rw [hG]; exact hN i hi t ht⟩
    convergencePt := by
      intro K hK p epsilon hepsilon
      obtain ⟨N, hN⟩ := hconv K hK p epsilon hepsilon
      refine ⟨N, fun i hi t ht q hq x hx => ?_⟩
      rw [hG]
      exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK hq _ _ _ hx).trans_lt (hN i hi t ht) }
  have htime' : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ᶠ i in atTop,
      ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (Fields.gSeqExt Phi P.metric bf hsrc i s)
          (Fields.gSeqExt Phi P.metric bf hsrc i t) P.metric x ≤ L * |s - t| := by
    intro K hK p
    filter_upwards [htime K hK p] with i hi
    obtain ⟨L, hL⟩ := hi
    exact ⟨L, fun s hs t ht q hq x hx => by
      rw [hG, hG]
      exact hL s hs t ht q hq x hx⟩
  refine ⟨co.isSolutionOn_closed (htgt := htgt) hab rfl Subset.rfl htime', ?_⟩
  apply co.gramSmoothIcc (htgt := htgt) (Φ := Phi) hab Subset.rfl Subset.rfl
  apply co.gramJets_of_stage (Φ := Phi)
  intro r p i j C hC hCt
  have hK : IsCompact ((extChartAt I p).symm '' C) :=
    hC.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) p).mono hCt)
  filter_upwards [hrho.tendsto_atTop.eventually (htime' _ hK r)] with k hk
  obtain ⟨L, hL⟩ := hk
  exact DifferentialGeometry.Geometry.Metric.Convergence.Time.chartGram_jets_continuousOn_of_metric_time_lipschitz
    (Fields.gSeqExt Phi P.metric bf hsrc (rho k)) P.metric (Icc a b) p r hC hCt hL i j

theorem isSolutionOn_of_fixed_domain_metric_convergence
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M))
    (hS : ∀ i, IsSolutionOn (S i) D)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (g : ℝ → SmoothRiemannianMetric I P.M)
    (hconv : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S (rho i)).metric t) (g t) P.metric < epsilon)
    (htime : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ᶠ i in atTop,
      ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q ((S i).metric s) ((S i).metric t) P.metric x ≤
          L * |s - t|) :
    IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) :=
  (fixed_domain_metric_limit P S hS hab hslab hreg rho hrho g hconv htime).1

theorem contMDiffOn_chartGramMatrix_of_fixed_domain_metric_convergence
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i, IsSolutionOn (S i) D) (R : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S (rho i)).metric t) (g t) R < epsilon)
    (htime : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ᶠ i in atTop,
      ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q ((S i).metric s) ((S i).metric t) R x ≤ L * |s - t|) :
    ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (g p.1) x p.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  by_cases hM : Nonempty M
  · let _ : Nonempty M := hM
    let P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I) := {
      M := M
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := Classical.choice hM
      metric := R }
    exact (fixed_domain_metric_limit P S hS hab hslab hreg rho hrho g hconv htime).2
  · let _ : IsEmpty M := not_nonempty_iff.mp hM
    intro x
    exact isEmptyElim x

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

end

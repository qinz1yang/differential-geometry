module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.Bounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

open Set Function Filter Bundle Manifold
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem solutionSubsequenceMetricLowerBound_pullback
    (β ψ : ℝ) (gSeq : ℕ → ℝ → SmoothRiemannianMetric I N)
    (gRef : SmoothRiemannianMetric I N)
    (hLow : Compactness.Metric.Solution.SolutionSubsequenceMetricLowerBound (I := I) β ψ gSeq gRef)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    Compactness.Metric.Solution.SolutionSubsequenceMetricLowerBound (I := I) β ψ
      (fun i t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) := by
  intro ρ hρ t ht
  obtain ⟨c, hc, hbound⟩ := hLow ρ hρ t ht
  refine ⟨c, hc, fun k x v => ?_⟩
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  exact hbound k (Φ x) (mfderiv I I (Φ : M → N) x v)


noncomputable def solutionZeroOrderMetricBoundsPullback
    [BoundarylessManifold I M] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [T2Space N]
    (K : Set N) (β ψ : ℝ)
    (gSeq : ℕ → ℝ → SmoothRiemannianMetric I N) (gRef : SmoothRiemannianMetric I N)
    (hData : Compactness.Metric.Solution.SolutionZeroOrderMetricBounds (I := I) K β ψ gSeq gRef)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    Compactness.Metric.Solution.SolutionZeroOrderMetricBounds (I := I) ((Φ : M → N) ⁻¹' K) β ψ
      (fun i t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) where
  uniformDomain := (Φ : M → N) ⁻¹' hData.uniformDomain
  subset_domain := fun _x hx => hData.subset_domain hx
  metricEquivalenceBound := hData.metricEquivalenceBound
  uniform_equivalence := DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOnWindow_pullback (I := I) hData.uniformDomain β ψ gRef gSeq
    hData.metricEquivalenceBound hData.uniform_equivalence Φ (fun _x hx => hx)
  Bmax0 := hData.Bmax0
  one_le_equivalenceBound := hData.one_le_equivalenceBound
  equivalence_le_bound := hData.equivalence_le_bound
  KShi0 := hData.KShi0
  curvatureBound_nonneg := hData.curvatureBound_nonneg
  ricci_bound := fun i t ht x hx => by
    have key :
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ) x 2
            (Bounds.ricCovTower (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ)
              (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ) 0 x)
          = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (gSeq i t) (Φ x) 2
              (Bounds.ricCovTower (I := I) (gSeq i t) (gSeq i t) 0 (Φ x)) :=
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricCovTower_normSq0S_pullback (I := I) (gSeq i t) Φ 0 x
    rw [key]
    exact hData.ricci_bound i t ht (Φ x) hx

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem solutionCovariantDerivativeBounds_pullback
    [BoundarylessManifold I M] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [T2Space N]
    (β ψ t0 : ℝ) (gSeq : ℕ → ℝ → SmoothRiemannianMetric I N)
    (gRef : SmoothRiemannianMetric I N) (D : ℕ → Analysis.TimeInterval.RealTimeInterval)
    (hData : Compactness.Metric.Solution.SolutionCovariantDerivativeBounds (I := I) β ψ t0 gSeq gRef D) (Φ : M ≃ₘ⟮I, I⟯ N) :
    Compactness.Metric.Solution.SolutionCovariantDerivativeBounds (I := I) β ψ t0
      (fun i t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) D where
  pack := by
    intro K' hK' n hn
    obtain ⟨U, hUopen, hK'U, B, Bmax, KShi, initialC, timeRadius,
        hequiv, hBmax1, hBmax, hKShi0, hShi, ht0, hreg, hinitC0, hinitCbound, htime⟩ :=
      hData.pack ((Φ : M → N) '' K') (hK'.image Φ.continuous) n hn
    refine ⟨(Φ : M → N) ⁻¹' U, hUopen.preimage Φ.continuous, ?_, B, Bmax, KShi, initialC,
      timeRadius, ?_, hBmax1, hBmax, hKShi0, ?_, ht0, hreg, hinitC0, ?_, htime⟩
    · exact fun x hx => hK'U ⟨x, hx, rfl⟩
    · exact DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOnWindow_pullback (I := I) U β ψ gRef gSeq B hequiv Φ
        (fun _x hx => hx)
    · intro s hs i t ht x hx
      rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricCovTower_normSq0S_pullback (I := I) (gSeq i t) Φ s x]
      exact hShi s hs i t ht (Φ x) hx
    · intro r hr1 hrn i x hx
      rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_pullback (I := I) r (gSeq i t0) gRef Φ x]
      exact hinitCbound r hr1 hrn i (Φ x) hx

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem solutionMetricLipschitzBounds_pullback
    [NeZero (Module.finrank ℝ E)]
    [BoundarylessManifold I M] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [T2Space N]
    (K : Set N) (β ψ : ℝ) (p : ℕ) (gSeq : ℕ → ℝ → SmoothRiemannianMetric I N)
    (gRef : SmoothRiemannianMetric I N)
    (hData : Compactness.Metric.Solution.SolutionMetricLipschitzBounds (I := I) K β ψ p gSeq gRef) (Φ : M ≃ₘ⟮I, I⟯ N) :
    Compactness.Metric.Solution.SolutionMetricLipschitzBounds (I := I) ((Φ : M → N) ⁻¹' K) β ψ p
      (fun i t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) where
  pack := by
    let _ := (inferInstance : (NeZero (Module.finrank ℝ E)))
    intro a ha1 hap
    obtain ⟨U, hUopen, hKU, B, Bmax, Cg, KShi, CN,
        hequiv, hBmax1, hBmax, hCg, hKShi0, hShi, hCN0, hCN⟩ := hData.pack a ha1 hap
    refine ⟨(Φ : M → N) ⁻¹' U, hUopen.preimage Φ.continuous, fun x hx => hKU hx,
      B, Bmax, Cg, KShi, CN, ?_, hBmax1, hBmax, ?_, hKShi0, ?_, hCN0, ?_⟩
    · exact DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOnWindow_pullback (I := I) U β ψ gRef gSeq B hequiv Φ
        (fun _x hx => hx)
    · intro r hr1 hra
      exact DifferentialGeometry.Geometry.Metric.Convergence.Window.metricCovDerivOrderBoundOnWindow_pullback (I := I) U β ψ gSeq gRef r (Cg r)
        (hCg r hr1 hra) Φ (fun _x hx => hx)
    · intro s hs i t ht x hx
      rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricCovTower_normSq0S_pullback (I := I) (gSeq i t) Φ s x]
      exact hShi s hs i t ht (Φ x) hx
    · exact DifferentialGeometry.Geometry.Metric.Convergence.Window.metricCovDerivOrderBoundOnWindow_pullback (I := I) K β ψ gSeq gRef a CN hCN Φ
        (fun _x hx => hx)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem solutionMetricField_pullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N)
    (r : ℝ) (y : M) (slots : Fin 2 → TangentSpace I y) :
    Compactness.Metric.Solution.solutionMetricField (I := I) (solutionOnPullback (I := I) S Φ) r y slots
      = Compactness.Metric.Solution.solutionMetricField (I := I) S r (Φ y)
          (fun q : Fin 2 => mfderiv I I (Φ : M → N) y (slots q)) := by
  simp only [Compactness.Metric.Solution.solutionMetricField]
  rw [Connection.MetricCompatibility.Tensor.metricTensorField_apply, Connection.MetricCompatibility.Tensor.metricTensorField_apply]
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I) (S.metric r) Φ y (slots 0) (slots 1)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem solutionRicField_pullback
    [BoundarylessManifold I M] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    [T2Space N]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N)
    (t : ℝ) (y : M) (slots : Fin 2 → TangentSpace I y) :
    Compactness.Metric.Solution.solutionRicField (I := I) (solutionOnPullback (I := I) S Φ) t y slots
      = Compactness.Metric.Solution.solutionRicField (I := I) S t (Φ y)
          (fun q : Fin 2 => mfderiv I I (Φ : M → N) y (slots q)) :=
  DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciSection_pullback (I := I) (S.metric t) Φ y slots

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem solutionEvolutionField_pullback
    [BoundarylessManifold I M] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    [T2Space N]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N)
    (t : ℝ) (y : M) (slots : Fin 2 → TangentSpace I y) :
    Compactness.Metric.Solution.solutionEvolutionField (I := I) (solutionOnPullback (I := I) S Φ) t y slots
      = Compactness.Metric.Solution.solutionEvolutionField (I := I) S t (Φ y)
          (fun q : Fin 2 => mfderiv I I (Φ : M → N) y (slots q)) := by
  simp only [Compactness.Metric.Solution.solutionEvolutionField, ContMDiffSection.coe_smul, Pi.smul_apply,
    TensorField.Tensor0SSpace.smul_apply,
    solutionRicField_pullback (I := I) S Φ t y slots]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem solutionTimeDerivativeCommutation_pullback
    [NeZero (Module.finrank ℝ E)]
    [BoundarylessManifold I M] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [T2Space N]
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} (gRef : SmoothRiemannianMetric I N)
    (S : (i : ℕ) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N))
    (hData : Compactness.Metric.Solution.SolutionTimeDerivativeCommutation (I := I) gRef D S) (Φ : M ≃ₘ⟮I, I⟯ N) :
    Compactness.Metric.Solution.SolutionTimeDerivativeCommutation (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) D
      (fun i => solutionOnPullback (I := I) (S i) Φ) := by
  let _ := (inferInstance : (NeZero (Module.finrank ℝ E)))
  intro i n p' hp' V x0 t ht x hx Vdir
  have hfield : ∀ (A0M : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
      (A0N : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2),
      (∀ (y : M) (sl : Fin 2 → TangentSpace I y),
          A0M y sl = A0N (Φ y) (fun q => mfderiv I I (Φ : M → N) y (sl q))) →
      (fun y : M => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ)
            A0M p' y (fun a => V a y))
        = fun y : M => (fun z : N => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A0N p' z
            (fun a => (pushFwdSection (I := I) Φ (V a)) z)) (Φ y) := by
    intro A0M A0N hA0
    funext y
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_pullback (I := I) gRef Φ A0M A0N hA0 p' y (fun a => V a y)]
    congr 1
    funext a
    rw [pushFwdSection_apply_at_image]
  have hMDiff : ∀ (A0N : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2),
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun z : N => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A0N p' z
          (fun a => (pushFwdSection (I := I) Φ (V a)) z)) (Φ x) := by
    intro A0N
    exact (DifferentialGeometry.Geometry.Metric.Convergence.Compactness.covDerivOfField_eval_contMDiff (I := I) gRef A0N p'
      (fun a => pushFwdSection (I := I) Φ (V a))).contMDiffAt.mdifferentiableAt (by simp)
  have hconv : ∀ (A0M : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
      (A0N : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2),
      (∀ (y : M) (sl : Fin 2 → TangentSpace I y),
          A0M y sl = A0N (Φ y) (fun q => mfderiv I I (Φ : M → N) y (sl q))) →
      mvfderiv (I := I)
          (fun y : M => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ)
            A0M p' y (fun a => V a y)) x Vdir
        = mvfderiv (I := I)
            (fun z : N => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A0N p' z
              (fun a => (pushFwdSection (I := I) Φ (V a)) z)) (Φ x)
            (mfderiv I I (Φ : M → N) x Vdir) := by
    intro A0M A0N hA0
    rw [hfield A0M A0N hA0]
    exact mvfderiv_comp_diffeomorph
      (fun z : N => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A0N p' z
        (fun a => (pushFwdSection (I := I) Φ (V a)) z)) Φ x Vdir (hMDiff A0N)
  have hfun : (fun s : ℝ => mvfderiv (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ)
          (Compactness.Metric.Solution.solutionMetricField (I := I) (solutionOnPullback (I := I) (S i) Φ) s) p' y
          (fun a => V a y)) x Vdir)
      = fun s : ℝ => mvfderiv (I := I)
          (fun z : N => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (Compactness.Metric.Solution.solutionMetricField (I := I) (S i) s) p' z
            (fun a => (pushFwdSection (I := I) Φ (V a)) z)) (Φ x)
          (mfderiv I I (Φ : M → N) x Vdir) := by
    funext s
    exact hconv _ _ (fun y sl => solutionMetricField_pullback (I := I) (S i) Φ s y sl)
  rw [hfun, hconv _ _ (fun y sl => solutionEvolutionField_pullback (I := I) (S i) Φ t y sl)]
  exact hData i n p' hp' (fun a => pushFwdSection (I := I) Φ (V a)) (Φ x0) t ht (Φ x)
    (by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx]) (mfderiv I I (Φ : M → N) x Vdir)

noncomputable def solutionWindowCompactnessPullback
    [NeZero (Module.finrank ℝ E)]
    [BoundarylessManifold I M] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [T2Space N]
    (W : Compactness.Metric.Solution.SolutionWindowCompactness (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N) :
    Compactness.Metric.Solution.SolutionWindowCompactness (I := I) (M := M) := by
  cases W with
  | mk K hK beta psiT t0 hbeta p gSeq gRef D S hS hmet hreg H0 hswap Hcov Hlip hlow =>
    refine Compactness.Metric.Solution.SolutionWindowCompactness.mk ((Φ : M → N) ⁻¹' K) ?_ beta psiT t0 hbeta p
      (fun i r => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i r) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) D
      (fun i => solutionOnPullback (I := I) (S i) Φ)
      (fun i => isSolutionOn_pullback (I := I) (S i) (hS i) Φ)
      (fun i r => congrArg (fun g => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) (hmet i r))
      hreg
      (solutionZeroOrderMetricBoundsPullback (I := I) K beta psiT gSeq gRef H0 Φ)
      (solutionTimeDerivativeCommutation_pullback (I := I) gRef S hswap Φ)
      (solutionCovariantDerivativeBounds_pullback (I := I) beta psiT t0 gSeq gRef D Hcov Φ)
      (solutionMetricLipschitzBounds_pullback (I := I) K beta psiT p gSeq gRef Hlip Φ)
      (solutionSubsequenceMetricLowerBound_pullback (I := I) beta psiT gSeq gRef hlow Φ)
    have hset : (Φ : M → N) ⁻¹' K = (Φ.symm : N → M) '' K := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hz
        exact ⟨Φ z, hz, Φ.symm_apply_apply z⟩
      · rintro ⟨k, hk, rfl⟩
        rwa [Φ.apply_symm_apply]
    rw [hset]
    exact hK.image Φ.symm.continuous


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions

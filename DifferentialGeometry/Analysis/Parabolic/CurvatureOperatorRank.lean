module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PositiveSystem
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.RankSpreading
public import DifferentialGeometry.Analysis.Spectral.BundleLowerKyFan
public import DifferentialGeometry.Topology.VectorBundle.HomNorm
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankRigidity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionPositivity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionRegularity
public import DifferentialGeometry.Geometry.Metric.BundleContinuity
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.TerminalKernel

public section

set_option autoImplicit false

noncomputable section

open Bundle Set CovariantDerivative Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature.DimensionThree

private theorem reaction_null
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    PositiveSystem.satisfiesNullEigenvectorCondition
      (fun A : V →L[ℝ] V =>
        (curvatureOperatorReactionEndomorphism3 A.toLinearMap).toContinuousLinearMap) := by
  intro A hA v _
  exact (curvatureOperatorReactionEndomorphism3_isPositive hA.toLinearMap).inner_nonneg_left v

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

local notation "Q" => fun (x : M) (B : V x →L[ℝ] V x) =>
  (@LinearMap.toContinuousLinearMap ℝ _ (V x) _ _ _ _ _ (V x) _ _ _ _ _ _ _
    (VectorBundle.finiteDimensional ℝ F V x))
    (@curvatureOperatorReactionEndomorphism3 (V x) _ _
      (VectorBundle.finiteDimensional ℝ F V x) (ContinuousLinearMap.toLinearMap B))

omit [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem spacetime_endomorphism_contDiffOn_time
    {a b : ℝ}
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hA : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (x : M) : ContDiffOn ℝ 1 (fun t ↦ A t x) (Ioo a b) := by
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let c : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  let _ : TopologicalSpace (TotalSpace F (fun p : ℝ × M => V p.2)) := by
    change TopologicalSpace (TotalSpace F (c *ᵖ V)); infer_instance
  let _ : FiberBundle F (fun p : ℝ × M => V p.2) := by
    change FiberBundle F (c *ᵖ V); infer_instance
  let _ : VectorBundle ℝ F (fun p : ℝ × M => V p.2) := by
    change VectorBundle ℝ F (c *ᵖ V); infer_instance
  let _ : ContMDiffVectorBundle ∞ F (fun p : ℝ × M => V p.2)
      (𝓘(ℝ, ℝ).prod I) := by
    change ContMDiffVectorBundle ∞ F (c *ᵖ V) (𝓘(ℝ, ℝ).prod I); infer_instance
  apply contDiffOn_clm_apply.mpr
  intro v
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞)) x v
  have hwsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun p : ℝ × M => TotalSpace.mk' F p (w p.2) :
        ℝ × M → TotalSpace F (c *ᵖ V)) (Ioo a b ×ˢ (Set.univ : Set M)) := by
    intro p hp
    let e₀ := trivializationAt F V p.2
    let e := e₀.pullback c
    let _ : MemTrivializationAtlas e := ⟨⟨e₀, inferInstance, rfl⟩⟩
    have hpe : p ∈ e.baseSet := mem_baseSet_trivializationAt F V p.2
    apply (e.contMDiffWithinAt_section_iff _ hpe).mpr
    have hwcoord := (e₀.contMDiffAt_section_iff
      (mem_baseSet_trivializationAt F V p.2)).mp (w.contMDiff p.2)
    convert (hwcoord.comp p contMDiffAt_snd).contMDiffWithinAt using 1
    funext y
    rfl
  have hAsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] F) p (A p.1 p.2))
      (Ioo a b ×ˢ (Set.univ : Set M)) := hA
  have happ := hAsmooth.clm_bundle_apply hwsmooth
  have htime := contDiffOn_fixed_spatial_of_contMDiffOn_pullback_section
    (I := I) (F := F) (V := V)
    (w := fun p => A p.1 p.2 (w p.2))
    (isOpen_Ioo.prod isOpen_univ) happ
    (x := x) (fun t (ht : t ∈ Ioo a b) => ⟨ht, mem_univ x⟩)
  simpa only [hw] using htime.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)

private theorem deriv_apply_eq_zero_of_left_kernel
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℝ → W →L[ℝ] W} {a b : ℝ} (hab : a < b)
    (hA : DifferentiableAt ℝ A b) (v : W)
    (hv : ∀ s ∈ Ioo a b, A s v = 0) :
    deriv A b v = 0 := by
  have h := hA.hasDerivAt.clm_apply (hasDerivAt_const b v)
  simp only [map_zero, add_zero] at h
  have hb : A b v = 0 := by
    have hlim : Filter.Tendsto (fun s => A s v) (nhdsWithin b (Ioo a b)) (nhds (A b v)) :=
      (hA.continuousAt.clm_apply continuousAt_const).continuousWithinAt.tendsto
    let _ : (nhdsWithin b (Ioo a b)).NeBot := right_nhdsWithin_Ioo_neBot hab
    exact isClosed_singleton.mem_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hv s hs)
  have hz : HasDerivWithinAt (fun s => A s v) 0 (Ioc a b) b := by
    apply (hasDerivWithinAt_const b (Ioc a b) (0 : W)).congr ?_ hb
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hsb
    · exact hb
    · exact hv s ⟨hs.1, hsb⟩
  exact (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc a b b ⟨hab, le_rfl⟩)).symm.trans
    (hz.derivWithin (uniqueDiffOn_Ioc a b b ⟨hab, le_rfl⟩))

theorem curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (q : ℕ) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t) :
    (∀ t ∈ Ioo a b,
      IsCovariantlyInvariantSubmoduleFamily (cov t)
        (fun x ↦ (A t x).ker)) ∧
      (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
        Q x (A t x) v = 0) ∧
      (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
        deriv (fun s ↦ A s x) t v = 0) := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  have hrigidity := PositiveSystem.kernel_rigidity_of_constant_range_rank
    g cov hcov A hAspace q hrange (fun t ht x => (hApos t ht x).toLinearMap.isSymmetric)
    hApos X (fun _ _ B =>
      (curvatureOperatorReactionEndomorphism3 B.toLinearMap).toContinuousLinearMap)
    (fun _ _ => reaction_null) (fun t ht x => (hevolution t ht x).differentiableAt)
    (fun t ht x => (hevolution t ht x).deriv)
  have hann : ∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
      Q x (A t x) v = 0 := by
    intro t ht x v hv
    exact ((curvatureOperatorReactionEndomorphism3_isPositive
      (hApos t ht x).toLinearMap).inner_apply_self_eq_zero_iff v).mp
        (hrigidity.2.2.1 t ht x v hv)
  refine ⟨hrigidity.2.1, hann, ?_⟩
  intro t ht x v hv
  exact (hrigidity.2.2.2.1 t ht x v hv).trans (hann t ht x v hv)

theorem curvatureOperator_kernel_and_range_eq_of_constant_rank
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (q : ℕ) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {x : M} {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s x).ker = (A t x).ker ∧ (A s x).range = (A t x).range := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  have hrigidity := curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
    g cov hcov A hAspace q hrange hApos X hevolution
  exact PositiveSystem.kernel_time_constant_of_constant_range_rank
    g cov hcov A hAspace (spacetime_endomorphism_contDiffOn_time A hAspace) q hrange
    (fun t ht x => (hApos t ht x).toLinearMap.isSymmetric) hApos X
    (fun _ _ B => (curvatureOperatorReactionEndomorphism3 B.toLinearMap).toContinuousLinearMap)
    (fun _ _ => reaction_null) hrigidity.2.1
    (fun t ht x => (hevolution t ht x).differentiableAt)
    (fun t ht x => (hevolution t ht x).deriv) hs ht

theorem curvatureOperator_finrank_range_le_at_later_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  let _ : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  have hbound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {K : Set M}, IsCompact K →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ K, ‖A q z‖ ≤ R := by
    intro s t hs hst ht K hK
    obtain ⟨R, -, hR⟩ := (isCompact_Icc.prod hK).exists_hom_bundle_opNorm_bound
      (hAcont.mono fun p hp => ⟨⟨hs.trans hp.1.1, hp.1.2.trans ht⟩, mem_univ p.2⟩)
    exact ⟨R, fun q hq z hz => hR (q, z) ⟨hq, hz⟩⟩
  have hdim : ∀ x, Module.finrank ℝ (V x) = Module.finrank ℝ F :=
    fun x => VectorBundle.finrank_eq ℝ F V x
  have hlip (R : ℝ) := curvatureOperatorReactionEndomorphism3_exists_uniform_lipschitzOn_closedBall
    V (Module.finrank ℝ F) hdim (2 * R)
  apply PositiveSystem.finrank_range_le_at_later_time_of_metricFamilySmoothOn
    G cov hcov hT A hAsymm hApos
    (fun k hk => hAcont.lowerKyFanSum_bundle (fun p => hAsymm p.1 p.2) hk)
    hbound X (fun _ _ B =>
      (curvatureOperatorReactionEndomorphism3 B.toLinearMap).toContinuousLinearMap)
    (fun _ _ => reaction_null) ?_ hG hreg hX hGconn
    (fun t ht x => (hevolution t ht x).differentiableAt)
    (fun t ht x => (hevolution t ht x).deriv) hs hst ht x y
  intro s t hs hst ht K hK R
  obtain ⟨L, hL⟩ := hlip R
  refine ⟨L, fun q hq z hz => (hL z).mono ?_⟩
  intro B hB
  exact mem_closedBall_zero_iff.mpr hB.2

theorem curvatureOperator_rank_spatially_constant_and_locally_constant_from_left
    [I.Boundaryless] [ConnectedSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range = Module.finrank ℝ (A t y).range) ∧
      (∀ x, MonotoneOn (fun t ↦ Module.finrank ℝ (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank ℝ (A s x).range = Module.finrank ℝ (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : ℕ, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank ℝ (A t x).range = q := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  apply rank_spatially_constant_and_locally_constant_from_left_of_spreading
    (rank := fun t x => Module.finrank ℝ (A t x).range) hT
  · intro t ht x
    exact (hevolution t ht x).differentiableAt.continuousAt.eventually_finrank_range_ge
      |>.filter_mono inf_le_left
  · intro s t hs hst ht x y
    exact curvatureOperator_finrank_range_le_at_later_time G cov hcov hT A hAsymm hApos
      hAcont X hG hreg hX hGconn hevolution hs hst ht x y

theorem curvatureOperator_kernel_and_range_locally_constant_from_left
    [I.Boundaryless] [ConnectedSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t, ∀ x,
      (A s x).ker = (A t x).ker ∧ (A s x).range = (A t x).range := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  have hrank := curvatureOperator_rank_spatially_constant_and_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont X hG hreg hX hGconn hevolution
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨ε, hε, hrankε⟩ := hrank.2.2.1 t ht x₀
  have hεsub : Ioo (t - ε) t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨by linarith [hε.2, hs.1], hs.2.trans_le ht.2⟩
  have hεT : Ioo (t - ε) t ⊆ Ioc 0 T :=
    fun _ hs => ⟨(hεsub hs).1, (hεsub hs).2.le⟩
  have hspace := hAspace.mono (Set.prod_mono hεsub Set.Subset.rfl)
  let q := Module.finrank ℝ (A t x₀).range
  have hrange : ∀ s ∈ Ioo (t - ε) t, ∀ y,
      Module.finrank ℝ (A s y).range = q := by
    intro s hs y
    exact (hrank.1 s (hεT hs) y x₀).trans (hrankε s ⟨hs.1, hs.2.le⟩)
  have hpos : ∀ s ∈ Ioo (t - ε) t, ∀ y, (A s y).IsPositive :=
    fun s hs y => hApos s ⟨(hεT hs).1.le, (hεT hs).2⟩ y
  have hevol := fun s (hs : s ∈ Ioo (t - ε) t) y => hevolution s (hεT hs) y
  refine ⟨ε, hε, ?_⟩
  intro s hs x
  rcases hs.2.eq_or_lt with rfl | hst
  · exact ⟨rfl, rfl⟩
  have hs' : s ∈ Ioo (t - ε) t := ⟨hs.1, hst⟩
  have hK : ∀ r ∈ Ioo (t - ε) t, (A r x).ker = (A s x).ker := by
    intro r hr
    exact (curvatureOperator_kernel_and_range_eq_of_constant_rank
      G.metric cov hcov A hspace q hrange hpos X hevol hr hs').1
  have hfin : Module.finrank ℝ (A s x).ker = Module.finrank ℝ (A t x).ker := by
    have hsums := (A s x).toLinearMap.finrank_range_add_finrank_ker
    have hsumt := (A t x).toLinearMap.finrank_range_add_finrank_ker
    have hranks := hrange s hs' x
    have hrankt := hrank.1 t ht x x₀
    dsimp only [q] at hranks
    omega
  have hk := continuousLinearMap_kernel_eq_of_constant_on_left
    (show t - ε < t by linarith [hε.1])
    (hevolution t ht x).differentiableAt.continuousAt hK hfin
  refine ⟨hk, ?_⟩
  have horth : (A s x).rangeᗮ = (A t x).rangeᗮ := by
    rw [(hAsymm s x).orthogonal_range,
      (hAsymm t x).orthogonal_range]
    exact hk
  have horthorth := congrArg (fun K : Submodule ℝ (V x) => Kᗮ) horth
  simpa using horthorth

theorem curvatureOperator_deriv_annihilates_kernel_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) (v : V x) (hv : A t x v = 0) :
    deriv (fun s => A s x) t v = 0 := by
  obtain ⟨ε, hε, hker⟩ := curvatureOperator_kernel_and_range_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn hevolution ht
  apply deriv_apply_eq_zero_of_left_kernel (show t - ε < t by linarith [hε.1])
    (hevolution t ht x).differentiableAt v
  intro s hs
  apply LinearMap.mem_ker.mp
  rw [(hker s ⟨hs.1, hs.2.le⟩ x).1]
  exact LinearMap.mem_ker.mpr hv

theorem curvatureOperator_kernel_parallel_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IsCovariantlyInvariantSubmoduleFamily (cov t) (fun x => (A t x).ker) := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  apply PositiveSystem.kernel_isCovariantlyInvariant_of_deriv_inner_eq_zero
    (G.metric t) (cov t) (hcov t) A (hApos t ⟨ht.1.le, ht.2⟩)
    (X t) (fun x => Q x (A t x)) ?_ ?_ (fun x => (hevolution t ht x).deriv)
  · intro x v hv
    rw [curvatureOperator_deriv_annihilates_kernel_at_positive_time
      G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn hevolution
      ht x v hv, inner_zero_left]
  · intro x v hv
    exact reaction_null (A t x) (hApos t ⟨ht.1.le, ht.2⟩ x) v hv

theorem curvatureOperator_reaction_annihilates_kernel_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) (v : V x) (hv : A t x v = 0) :
    Q x (A t x) v = 0 := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  obtain ⟨ε, hε, hker⟩ := curvatureOperator_kernel_and_range_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn hevolution ht
  have hεsub : Ioo (t - ε) t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨by linarith [hε.2, hs.1], hs.2.trans_le ht.2⟩
  have hεT : Ioo (t - ε) t ⊆ Ioc 0 T :=
    fun _ hs => ⟨(hεsub hs).1, (hεsub hs).2.le⟩
  have hrank := curvatureOperator_rank_spatially_constant_and_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont X hG hreg hX hGconn hevolution
  let q := Module.finrank ℝ (A t x).range
  have hrange : ∀ s ∈ Ioo (t - ε) t, ∀ y,
      Module.finrank ℝ (A s y).range = q := by
    intro s hs y
    change Module.finrank ℝ (A s y).range = Module.finrank ℝ (A t x).range
    rw [(hker s ⟨hs.1, hs.2.le⟩ y).2]
    exact hrank.1 t ht y x
  have hpos : ∀ s ∈ Ioo (t - ε) t, ∀ y, (A s y).IsPositive :=
    fun s hs y => hApos s ⟨(hεT hs).1.le, (hεT hs).2⟩ y
  have hrigidity := curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
    G.metric cov hcov A (hAspace.mono (Set.prod_mono hεsub Set.Subset.rfl)) q hrange hpos X
    (fun s hs y => hevolution s (hεT hs) y)
  have hcont := (hevolution t ht x).differentiableAt.continuousAt
  have hQcont : ContinuousAt (fun s => Q x (A s x)) t :=
    curvatureOperatorReactionEndomorphism3_contDiff.continuous.continuousAt.comp hcont
  exact continuousLinearMap_kernel_annihilation_of_constant_on_left
    (show t - ε < t by linarith [hε.1]) hcont hQcont
    (fun s hs => (hker s ⟨hs.1, hs.2.le⟩ x).1) rfl
    (fun s hs w hw => hrigidity.2.1 s hs x w (LinearMap.mem_ker.mp hw)) v
    (LinearMap.mem_ker.mpr hv)

theorem curvatureOperator_finrank_range_trichotomy_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (hF : Module.finrank ℝ F = 3)
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) :
    Module.finrank ℝ (A t x).range = 0 ∨
      Module.finrank ℝ (A t x).range = 1 ∨
        Module.finrank ℝ (A t x).range = 3 := by
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have hdim : Module.finrank ℝ (V x) = 3 :=
    (VectorBundle.finrank_eq ℝ F V x).trans hF
  apply curvatureOperatorEndomorphism_finrank_range_trichotomy
    hdim (A t x).toLinearMap (hApos t ⟨ht.1.le, ht.2⟩ x).toLinearMap
  intro v hv
  exact curvatureOperator_reaction_annihilates_kernel_at_positive_time
    G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn
    hevolution ht x v hv

private theorem finrank_ker_eq_sub_of_finrank_range_eq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : W →L[ℝ] W) (q d : ℕ) (hrange : Module.finrank ℝ A.range = q)
    (hdim : Module.finrank ℝ W = d) : Module.finrank ℝ A.ker = d - q := by
  have hsum : Module.finrank ℝ A.range + Module.finrank ℝ A.ker = Module.finrank ℝ W :=
    A.toLinearMap.finrank_range_add_finrank_ker
  omega

theorem curvatureOperator_smooth_parallel_kernel_at_right_endpoint
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ} (hab : a < b)
    (q : ℕ) (hrange : ∀ t ∈ Ioc a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hApos : ∀ t ∈ Ioc a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (hevolution : ∀ t ∈ Ioc a b, ∀ x,
      HasDerivWithinAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) (Ioc a b) t) :
    ∃ K : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞),
      (∀ x, K.fiber x = (A b x).ker) ∧
      IsCovariantlyInvariantSubmoduleFamily (cov b) K.fiber ∧
      ∀ x v, v ∈ K.fiber x → Q x (A b x) v = 0 := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b :=
    ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hcb : c < b := by dsimp [c]; linarith
  have hb : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  have hApos' : ∀ t ∈ Icc c b, ∀ x, (A t x).IsPositive := by
    intro t ht x
    exact hApos t ⟨lt_of_lt_of_le hc.1 ht.1, ht.2⟩ x
  have hevolution' : ∀ x, HasDerivWithinAt (fun t ↦ A t x)
      (rawBundleEndomorphismConnLap (I := I) (g b) (cov b)
          (fun y ↦ A b y) x +
        HomBundle.General.homBundleCovariantDerivativeGen
          I M F V F V (cov b) (cov b) (fun y ↦ A b y) x (X b x) +
        Q x (A b x)) (Iic b) b := by
    intro x
    have hmem : Ioc a b ∈ 𝓝[Iic b] b := by
      rw [← nhdsWithin_Ioc_eq_nhdsLE hab]
      exact self_mem_nhdsWithin
    exact (hevolution b hb x).mono_of_mem_nhdsWithin hmem
  let k := Module.finrank ℝ F - q
  have hker : ∀ x, Module.finrank ℝ (A b x).ker = k := by
    intro x
    exact finrank_ker_eq_sub_of_finrank_range_eq (A b x) q (Module.finrank ℝ F)
      (hrange b hb x) (VectorBundle.finrank_eq ℝ F V x)
  have hB : ∀ (x : M) (v : V x), A b x v = 0 →
      0 ≤ inner ℝ (Q x (A b x) v) v := by
    intro x v _
    exact (curvatureOperatorReactionEndomorphism3_isPositive
      (hApos b hb x).toLinearMap).inner_nonneg_left v
  obtain ⟨K, -, hK, hinv, -, hinner⟩ :=
    PositiveSystem.exists_parallel_kernel_at_right_endpoint_of_constant_rank
      (g b) (cov b) (hcov b) A hcb hApos' (fun x ↦ X b x)
      (fun x ↦ Q x (A b x)) hB hevolution' k hker
  refine ⟨K, hK, hinv, ?_⟩
  intro x v hv
  have hvker : A b x v = 0 := LinearMap.mem_ker.mp (hK x ▸ hv)
  have hzero : inner ℝ (Q x (A b x) v) v = 0 := hinner x v hvker
  exact (curvatureOperatorReactionEndomorphism3_isPositive
    (hApos b hb x).toLinearMap).inner_apply_self_eq_zero_iff v |>.mp hzero

end DifferentialGeometry.Analysis.Parabolic

noncomputable section

set_option autoImplicit false

noncomputable section

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open CovariantDerivative
open PositiveSystem
open scoped ContDiff _root_.Manifold InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

universe uE uH uM uF uV

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace Real (V x)]
  [∀ x, FiniteDimensional Real (V x)]
  [FiberBundle F V] [VectorBundle Real F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [CompleteSpace E] in
theorem positive_time_rank_spreading
    [I.Boundaryless] [ConnectedSpace M] [Nonempty M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : Real} (hT : 0 < T)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M => V x →L[Real] V x)⟯)
    (hAsymm : ∀ t x,
      ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank Real F →
      ContinuousOn (fun p : Real × M =>
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Set.prod (Icc 0 T) (Set.univ : Set M)))
    (hA_bound : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : Real → (x : M) → TangentSpace I x)
    (reaction : Real → (x : M) →
      (V x →L[Real] V x) → V x →L[Real] V x)
    (hreactionNull : ∀ t x, satisfiesNullEigenvectorCondition (reaction t x))
    (hreactionLip : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[Real] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hdirichlet : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        IsConnected (interior Kset) →
        HasLocalScalarDirichletSolution (I := I) G T X s t Kset)
    (hGconn : ∀ q ∈ Ioc 0 T,
      G.connection q = DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric q))
    (hAt : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableAt Real (fun s => A s x) t)
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y => A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y => A t y) x (X t x) +
          reaction t x (A t x)) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank Real (A t x).range =
        Module.finrank Real (A t y).range) ∧
      (∀ x, MonotoneOn
        (fun t => Module.finrank Real (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank Real (A s x).range =
            Module.finrank Real (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank Real (A t x).range = q := by
  exact PositiveSystem.finrank_range_spatially_constant_and_locally_constant_of_local_dirichlet_solution_exists
    (I := I) G cov hcov hT A hAsymm hApos hphiCont hA_bound X reaction
    hreactionNull hreactionLip hdirichlet hGconn hAt hevolution

omit [CompleteSpace E] [∀ x, FiniteDimensional Real (V x)] in
theorem positive_time_kernel_rigidity
    (g : Real → SmoothRiemannianMetric I M)
    (cov : Real → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M => V x →L[Real] V x)⟯)
    {a b : Real}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x => A t x) (Set.prod (Ioo a b) (Set.univ : Set M)))
    (q : Nat) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank Real (A t x).range = q)
    (hAsymm : ∀ t ∈ Ioo a b, ∀ x,
      ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : Real → (x : M) → TangentSpace I x)
    (reaction : Real → (x : M) →
      (V x →L[Real] V x) → V x →L[Real] V x)
    (hreactionNull : ∀ t x, satisfiesNullEigenvectorCondition (reaction t x))
    (hAt : ∀ t ∈ Ioo a b, ∀ x,
      DifferentiableAt Real (fun s => A s x) t)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y => A t y) x +
          HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y => A t y) x (X t x) +
          reaction t x (A t x)) :
    And
      (∀ p ∈ Set.prod (Ioo a b) (Set.univ : Set M),
        ∃ (U : Set (Real × M)) (w : Fin (Module.finrank Real F - q) →
          (p : Real × M) → V p.2),
          And (IsOpen U)
            (And (p ∈ U)
              (And (U ⊆ Set.prod (Ioo a b) (Set.univ : Set M))
                (And (∀ z ∈ U, LinearIndependent Real (w · z))
                  (And (∀ z ∈ U,
                    Submodule.span Real (Set.range (w · z)) = (A z.1 z.2).ker)
                    (∀ i, ContMDiffOn (𝓘(Real, Real).prod I)
                      ((𝓘(Real, Real).prod I).prod 𝓘(Real, F)) ∞
                      (fun z => TotalSpace.mk' F z (w i z) : Real × M →
                        TotalSpace F ((ContMDiffMap.snd :
                          C^∞⟮𝓘(Real, Real).prod I, Real × M; I, M⟯) *ᵖ V)) U))))))
      (And
        (∀ t ∈ Ioo a b,
          IsCovariantlyInvariantSubmoduleFamily (cov t)
            (fun x => (A t x).ker))
        (And
          (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
            inner Real (reaction t x (A t x) v) v = 0)
          (And
            (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
              deriv (fun s => A s x) t v = reaction t x (A t x) v)
            (∀ t ∈ Ioo a b,
              ∀ (w : (p : Real × M) → V p.2) {U : Set (Real × M)},
                IsOpen U → ∀ {x}, (t, x) ∈ U →
                ContMDiffOn (𝓘(Real, Real).prod I)
                  ((𝓘(Real, Real).prod I).prod 𝓘(Real, F)) ∞
                  (fun p => TotalSpace.mk' F p (w p) : Real × M →
                    TotalSpace F ((ContMDiffMap.snd :
                      C^∞⟮𝓘(Real, Real).prod I, Real × M; I, M⟯) *ᵖ V)) U →
                (∀ p ∈ U, A p.1 p.2 (w p) = 0) →
                And (A t x (deriv (fun s => w (s, x)) t) =
                    -reaction t x (A t x) (w (t, x)))
                  (deriv (fun s => A s x) t (w (t, x)) =
                    reaction t x (A t x) (w (t, x))))))) := by
  exact PositiveSystem.kernel_rigidity_of_constant_range_rank
    (I := I) g cov hcov A hAspace q hrange hAsymm hApos X reaction
      hreactionNull hAt hevolution

end DifferentialGeometry.Analysis.Parabolic

end

end

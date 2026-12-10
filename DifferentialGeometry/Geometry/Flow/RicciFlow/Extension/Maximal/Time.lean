module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]

def SolutionAgreesOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Shat : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U : Set Real) : Prop :=
  forall t : Real, t ∈ U ->
    S.metric t = Shat.metric t ∧
      S.connection t = Shat.connection t ∧
        S.ricci t = Shat.ricci t

def extendsPastTerminalTime
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (alpha omega : Real) :
        Prop :=
  ∃ eps : Real, 0 < eps ∧
    ∃ hwide : alpha < omega + eps,
      ∃ Shat : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M),
        IsSolutionOn (I := I) Shat (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha (omega + eps)
          hwide) ∧
          SolutionAgreesOn (I := I) S Shat (Set.Ico alpha omega)

def isMaximalAtTerminalTime
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (alpha omega : Real) :
        Prop :=
  ¬ extendsPastTerminalTime (I := I) S alpha omega

def Rm04RealizesSolutionConnectionOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)) :
      Prop :=
  forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D,
    DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I)
      (S.metric (t : Real)) (S.connection (t : Real))
      (Rm04 (t : Real))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] in
theorem rm04Realizes_metric
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Rm04RealizesSolutionConnectionOn (I := I) S D S.rm04 := by
  intro t
  simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
    metricCov, metricRm04] using
    (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes (I := I) (M := M)
      (S.metric (t : Real))
      (metricCov (I := I) (M := M) (S.metric (t : Real)))
      (metricCov_smooth (I := I) (M := M) (S.metric (t : Real))))

def curvatureNormSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)) :
    Real -> M -> Real :=
  fun t x =>
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 ((Rm04 t) x)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] in
omit [CompleteSpace E] [IsManifold I 1 M] in
@[simp] theorem curvatureNormSq_apply
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (t : Real) (x : M) :
    curvatureNormSq (I := I) S Rm04 t x =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 ((Rm04 t) x) := by
  rfl

def Rm04NormSqUnboundedAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (alpha omega : Real)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)) :
      Prop :=
  forall K : Real, ∃ t : Real, ∃ x : M,
    alpha <= t ∧ t < omega ∧ K < curvatureNormSq (I := I) S Rm04 t x

def Rm04NormSqBoundedAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (alpha omega : Real)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)) :
      Prop :=
  ∃ K : Real, forall t : Real, forall x : M,
    alpha <= t -> t < omega ->
      curvatureNormSq (I := I) S Rm04 t x <= K

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] in
omit [CompleteSpace E] [IsManifold I 1 M] in
theorem rmBounded_of_not_unbounded
    {alpha omega : Real}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)}
    (hnot : ¬ Rm04NormSqUnboundedAt (I := I) S alpha omega Rm04) :
    Rm04NormSqBoundedAt (I := I) S alpha omega Rm04 := by
  classical
  unfold Rm04NormSqUnboundedAt at hnot
  simp only [not_forall, not_exists, not_and, not_lt] at hnot
  rcases hnot with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro t x ht hT
  exact hK t x ht hT

theorem extends_of_rmBounded
    {alpha omega : Real} {hαω : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)}
    (hdim : Module.finrank ℝ E = 3)
    (_hS : IsSolutionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω))
    (_hRm : Rm04RealizesSolutionConnectionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω) Rm04)
    (_hbound : Rm04NormSqBoundedAt (I := I) S alpha omega Rm04) :
    extendsPastTerminalTime (I := I) S alpha omega := by
  let g_fam := S.metric
  have hleft := ricciFlowPDE_Ici_of_solution (I := I) _hS
  obtain ⟨K', hK'bound⟩ := _hbound
  have hbound_raw : ∀ t : ℝ, ∀ x : M, alpha ≤ t → t < omega →
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 ((Rm04 t) x) ≤ K' := by
    intro t x ht1 ht2
    have h := hK'bound t x ht1 ht2
    simpa [curvatureNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using h
  have hRmRaw : ∀ t ∈ Set.Ico alpha omega,
      rm04RealizesConnection (I := I) (S.metric t)
        (metricCov (I := I) (M := M) (S.metric t)) (Rm04 t) := by
    intro t ht
    have h := _hRm ⟨t, ht⟩
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using h
  have hric := DifferentialGeometry.Geometry.Metric.Family.ric_quad_le_of_solution (I := I) hRmRaw hbound_raw
  have hbound_can := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.canonical_curvature_norm_sq_bounded_of_realization
    (I := I) Rm04 hRmRaw ⟨K', hbound_raw⟩
  obtain ⟨hell, hcov⟩ := exists_metric_equivalence_and_covariant_derivative_bounds_of_solution (I := I) hdim _hS
    (K := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K') (by positivity) hric hbound_can
  obtain ⟨t_star, ht_star, TT, hreach, rr, hrr0, hrr_smooth, hrr_cont, hrr_pde⟩ :=
    ricci_flow_interior_restart (I := I) hdim g_fam hαω hell hcov
  have ht0 : alpha < t_star := ht_star.1
  have ht1 : alpha ≤ t_star := ht_star.1.le
  have ht2 : t_star < omega := ht_star.2
  have hsmooth_left := fun (x₀ : M) (i j : Fin (Module.finrank ℝ E)) =>
    chartGram_smooth_of_solution (I := I) _hS x₀ i j
  have hcont_left := fun (x₀ : M) (i j : Fin (Module.finrank ℝ E)) =>
    chartGram_cont_of_solution (I := I) _hS x₀ i j
  have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => ((p.1 - t_star, p.2) : ℝ × M)) :=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  have h2smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (rr (p.1 - t_star)) x₀ p.2 i j)
        (Set.Ico t_star omega ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro x₀ i j
    have hmaps : Set.MapsTo (fun q : ℝ × M => ((q.1 - t_star, q.2) : ℝ × M))
        (Set.Ico t_star omega ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Set.Ico (0 : ℝ) TT ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
      fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2, hreach]⟩, hq.2⟩
    have h := (hrr_smooth x₀ i j).comp hshift.contMDiffOn hmaps
    exact h
  have h2pde : ∀ t ∈ Set.Ico t_star omega, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (rr (s - t_star)).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (rr (t - t_star)) x v w) (Set.Ici t_star) t := by
    intro t ht x v w
    have hmem : t - t_star ∈ Set.Ico (0 : ℝ) TT :=
      ⟨by linarith [ht.1], by linarith [ht.2, hreach]⟩
    have hd := hrr_pde (t - t_star) hmem x v w
    have hφ : HasDerivWithinAt (fun s : ℝ => s - t_star) 1 (Set.Ici t_star) t :=
      (hasDerivWithinAt_id t (Set.Ici t_star)).sub_const t_star
    have hmapsφ : Set.MapsTo (fun s : ℝ => s - t_star) (Set.Ici t_star) (Set.Ici 0) :=
      fun s hs => by simp only [Set.mem_Ici] at hs ⊢; linarith
    have hchain := hd.comp t hφ hmapsφ
    change HasDerivWithinAt
      ((fun u : ℝ => (rr u).inner x v w) ∘ fun s : ℝ => s - t_star)
      ((-2 : ℝ) * ricciTensor (I := I) (rr (t - t_star)) x v w)
      (Set.Ici t_star) t
    simpa only [mul_one] using hchain
  have h1pde : ∀ t ∈ Set.Ico t_star omega, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v w) (Set.Ici t_star) t :=
    fun t ht x v w =>
      (hleft t ⟨le_trans ht1 ht.1, ht.2⟩ x v w).mono (Set.Ici_subset_Ici.mpr ht1)
  have h1smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) x₀ p.2 i j)
        (Set.Ico t_star omega ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => (hsmooth_left x₀ i j).mono
      (Set.prod_mono (fun s hs => ⟨lt_of_lt_of_le ht0 hs.1, hs.2⟩) (le_refl _))
  have h0 : g_fam t_star = (fun t : ℝ => rr (t - t_star)) t_star := by
    simp only [sub_self]; exact hrr0.symm
  have hagree_overlap : ∀ s ∈ Set.Ico t_star omega, rr (s - t_star) = g_fam s :=
    fun s hs =>
      (ricci_flow_forward_unique (I := I) g_fam (fun t => rr (t - t_star)) ht2
        h1smooth h2smooth h1pde h2pde h0 s hs).symm
  obtain ⟨ε, hε, g_ext, hagree, _hsmooth, _hcont, hpde⟩ :=
    extend_construction_of_restart (I := I) g_fam hleft hsmooth_left hcont_left
      ht1 ht2 hreach rr
      (fun x₀ i j => (hrr_smooth x₀ i j).mono
        (Set.prod_mono Set.Ioo_subset_Ico_self (le_refl _)))
      hrr_cont hrr_pde hagree_overlap
  have hwide : alpha < omega + ε := by linarith
  let Shat : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
    { metric := g_ext }
  refine ⟨ε, hε, hwide, Shat, ?_, ?_⟩
  · exact DifferentialGeometry.RicciFlow.isSolutionOn_of_metric_extension
      hwide hαω g_ext S _hS hagree _hsmooth _hcont hpde
  · intro t ht
    have htlt : t < omega := ht.2
    have hteq : g_ext t = g_fam t := hagree t htlt
    refine ⟨?_, ?_, ?_⟩
    · show S.metric t = Shat.metric t
      change S.metric t = g_ext t
      exact hteq.symm
    · change S.connection t = Shat.connection t
      change S.connection t = (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection { metric := g_ext }) t
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection]
      congr 1; exact hteq.symm
    · show S.ricci t = Shat.ricci t
      change S.ricci t = DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci { metric := g_ext } t
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci]
      congr 1; exact hteq.symm

theorem rmUnbounded_of_maximal
    {alpha omega : Real} {hαω : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)}
    (hdim : Module.finrank ℝ E = 3)
    (hS : IsSolutionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω))
    (hmax : isMaximalAtTerminalTime (I := I) S alpha omega)
    (hRm : Rm04RealizesSolutionConnectionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω) Rm04) :
    Rm04NormSqUnboundedAt (I := I) S alpha omega Rm04 := by
  by_contra hnot
  exact hmax (extends_of_rmBounded (I := I) hdim hS hRm
    (rmBounded_of_not_unbounded (I := I) hnot))

def FormsSingularityAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {alpha omega : Real} (hαω : alpha < omega) :
        Prop :=
  ∃ Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M),
    Rm04RealizesSolutionConnectionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω) Rm04 ∧
      Rm04NormSqUnboundedAt (I := I) S alpha omega Rm04

theorem formsSing_of_maximal
    {alpha omega : Real} {hαω : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hdim : Module.finrank ℝ E = 3)
    (hS : IsSolutionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω))
    (hmax : isMaximalAtTerminalTime (I := I) S alpha omega)
    (hRmEx :
      ∃ Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M),
        Rm04RealizesSolutionConnectionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω) Rm04) :
    FormsSingularityAt (I := I) S hαω := by
  rcases hRmEx with ⟨Rm04, hRm⟩
  exact ⟨Rm04, hRm, rmUnbounded_of_maximal (I := I) hdim hS hmax hRm⟩

def singularIffMaximalAtTerminalTime
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {alpha omega : Real} (hαω : alpha < omega) :
        Prop :=
  FormsSingularityAt (I := I) S hαω ↔
    isMaximalAtTerminalTime (I := I) S alpha omega

end DifferentialGeometry.RicciFlow

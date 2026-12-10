module

public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
public import DifferentialGeometry.Analysis.Calculus.ContDiff.AnisotropicJoint
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Families

@[expose] public section

open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Regularity

open Bundle
open scoped Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators Pointwise
open DifferentialGeometry.Geometry.Metric.DeTurck
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection


variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def JointChartGramSmooth (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j)
      (Set.Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem jointScalar_manifold_to_euclidean
    (F : ℝ → M → ℝ) (α : M) (T : ℝ)
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2)
      (Set.Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => F q.1 ((extChartAt I α).symm q.2))
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (interior (extChartAt I α).target) :=
    (contMDiffOn_extChartAt_symm α).mono interior_subset
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
      (Prod.map (id : ℝ → ℝ) (extChartAt I α).symm)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
    (contMDiffOn_id (I := 𝓘(ℝ, ℝ))).prodMap hsymm
  have hmapsTo : Set.MapsTo
      (Prod.map (id : ℝ → ℝ) (extChartAt I α).symm)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target)
      (Set.Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    refine ⟨ht, ?_⟩
    have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target (interior_subset hy)
    rw [extChartAt_source (I := I)] at hsource
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hsource
  have hcomp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      ((fun p : ℝ × M => F p.1 p.2) ∘ Prod.map (id : ℝ → ℝ) (extChartAt I α).symm)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
    h.comp hΨ hmapsTo
  have hfun : (fun p : ℝ × M => F p.1 p.2) ∘ Prod.map (id : ℝ → ℝ) (extChartAt I α).symm =
      fun q : ℝ × E => F q.1 ((extChartAt I α).symm q.2) := by
    funext q; simp [Prod.map]
  rw [hfun] at hcomp
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hcomp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem param_spatial_jet_continuity_closed
    (G : ℝ × E → ℝ) (T : ℝ) (V : Set E) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G (Set.Icc 0 T ×ˢ V)) (k : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ k (fun y => G (q.1, y)) q.2)
      (Set.Icc 0 T ×ˢ V) :=
  DifferentialGeometry.Analysis.Calculus.IteratedDerivative.continuousOn_iteratedFDeriv_spatial_Icc hV hG k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem deTurckChartGramOnE_iteratedFDeriv_jointContinuousOn_of_jointChartGram
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) :
    ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ),
      ContinuousOn
        (fun q : ℝ × M => iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)
          (extChartAt I α q.2))
        (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  classical
  intro α i j k
  set V : Set E := interior ((extChartAt I α).target : Set E) with hV_def
  have hVopen : IsOpen V := isOpen_interior
  set G : ℝ × E → ℝ :=
    fun q : ℝ × E =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α ((extChartAt I α).symm q.2) i j
    with hG_def
  have hG_smooth : ContDiffOn ℝ ∞ G (Set.Icc 0 T ×ˢ V) :=
    jointScalar_manifold_to_euclidean
      (fun t x => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α x i j) α T (hJ α i j)
  have hjet :
      ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ k (fun y => G (q.1, y)) q.2)
        (Set.Icc 0 T ×ˢ V) :=
    param_spatial_jet_continuity_closed G T V hVopen hG_smooth k
  have hslice_eq : ∀ t : ℝ, (fun y : E => G (t, y)) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j := by
    intro t; funext y; rfl
  have hΨ_cont : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I α q.2))
      (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    refine ContinuousOn.prodMk continuousOn_fst ?_
    refine (continuousOn_extChartAt α).comp continuousOn_snd ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    exact chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  have hΨ_maps : Set.MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2))
      (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α)
      (Set.Icc 0 T ×ˢ V) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx⟩
  have hcomp := hjet.comp hΨ_cont hΨ_maps
  refine hcomp.congr ?_
  rintro ⟨t, x⟩ _
  simp only [Function.comp, hslice_eq]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointGramEntry_euclidean_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (l j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α ((extChartAt I α).symm q.2) l j)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
  jointScalar_manifold_to_euclidean
    (fun t x => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α x l j) α T (hJ α l j)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma hasFDerivAt_prodMk_const_left (t : ℝ) (y : E) :
    HasFDerivAt (𝕜 := ℝ) (fun y' : E => (t, y'))
      (ContinuousLinearMap.inr ℝ ℝ E) y := by
  have heq : (fun y' : E => (t, y')) =
      fun y' => (ContinuousLinearMap.inr ℝ ℝ E y') + ((t, 0) : ℝ × E) := by
    ext y' <;> simp [ContinuousLinearMap.inr_apply]
  rw [heq]
  have h := (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt (x := y) |>.add
    (hasFDerivAt_const ((t, 0) : ℝ × E) y)
  simp only [add_zero] at h
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fderivWithin_spatial_slice_eq
    (G : ℝ × E → ℝ) (t : ℝ) (y : E)
    {V : Set E} (hVopen : IsOpen V) (hy : y ∈ V)
    {S : Set (ℝ × E)} (hmaps : ∀ y' ∈ V, (t, y') ∈ S)
    (hG : DifferentiableWithinAt ℝ G S (t, y)) (v : E) :
    fderivWithin ℝ (fun y' => G (t, y')) V y v =
      fderivWithin ℝ G S (t, y) (ContinuousLinearMap.inr ℝ ℝ E v) := by
  have hι_hfd := hasFDerivAt_prodMk_const_left (E := E) t y
  rw [show (fun y' => G (t, y')) = G ∘ (fun y' => (t, y')) from rfl]
  rw [fderivWithin_comp y hG hι_hfd.differentiableAt.differentiableWithinAt hmaps
      (hVopen.uniqueDiffOn y hy)]
  simp [hι_hfd.hasFDerivWithinAt.fderivWithin (hVopen.uniqueDiffOn y hy),
        ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointGramDet_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
          ((extChartAt I α).symm q.2)).det)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.contDiffOn_chartGramDet_of_chartGram (g := g_DT) (S := Set.Icc 0 T) (α := α)
    (fun i j => jointGramEntry_euclidean_contDiffOn T g_DT hJ α i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointGramAdjugate_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
          ((extChartAt I α).symm q.2)).adjugate a b)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.contDiffOn_chartGramAdjugate_of_chartGram (g := g_DT) (S := Set.Icc 0 T) (α := α)
    (fun i j => jointGramEntry_euclidean_contDiffOn T g_DT hJ α i j) a b

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma gramOnE_partialDeriv_joint_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (m l j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α l j) q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  classical
  set V := interior ((extChartAt I α).target : Set E) with hV_def
  set S := Set.Icc (0 : ℝ) T ×ˢ V with hS_def
  set G : ℝ × E → ℝ :=
    fun q => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
      ((extChartAt I α).symm q.2) l j with hG_def
  have hGV : ContDiffOn ℝ ∞ G S := jointGramEntry_euclidean_contDiffOn T g_DT hJ α l j
  have hVopen : IsOpen V := isOpen_interior
  have hfun : ∀ t : ℝ, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l j =
      fun y' => G (t,
        y') := fun t => by funext y'; simp [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE,
        G]
  suffices h : ContDiffOn ℝ ∞
      (fun q : ℝ × E => fderiv ℝ (fun y' => G (q.1, y')) q.2 (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m)) S from
    h.congr (fun ⟨t, y⟩ _ => by rw [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, hfun t])
  rcases lt_trichotomy T 0 with hT | rfl | hT_pos
  · have hSempty : S = ∅ := by
      rw [hS_def, Set.Icc_eq_empty (not_le.mpr hT), Set.empty_prod]
    rw [hSempty]; exact contDiffOn_empty
  · have hslice0 : ContDiffOn ℝ ∞ (fun y => G (0, y)) V :=
      hGV.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn
        (fun y hy => Set.mk_mem_prod (Set.left_mem_Icc.mpr (le_refl 0)) hy)
    exact ((hslice0.fderiv_of_isOpen hVopen (by exact_mod_cast le_top)).clm_apply
        (contDiffOn_const (c := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m))).comp
      contDiffOn_snd Set.mapsTo_snd_prod |>.congr
      (fun ⟨t, y⟩ ⟨ht, _⟩ => by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; rfl)
  · have hUD : UniqueDiffOn ℝ S :=
      UniqueDiffOn.prod (uniqueDiffOn_Icc hT_pos) hVopen.uniqueDiffOn
    exact ((hGV.fderivWithin hUD (by exact_mod_cast le_top)).clm_apply
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m)))).congr
      (fun ⟨t, y⟩ ⟨ht, hy⟩ => by
        rw [← fderivWithin_of_isOpen (𝕜 := ℝ) hVopen hy]
        exact fderivWithin_spatial_slice_eq G t y hVopen hy
          (fun y' hy' => Set.mk_mem_prod ht hy')
          (hGV.differentiableOn (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (t, y) ⟨ht, hy⟩) _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma invGramOnE_joint_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I) (g_DT q.1) α a b q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.contDiffOn_chartInvGramOnE_of_chartGram (g := g_DT) (S := Set.Icc 0 T) (α := α)
    (fun i j => jointGramEntry_euclidean_contDiffOn T g_DT hJ α i j) a b

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChristoffel_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α i j k q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.contDiffOn_chartChristoffel_of_chartGram (g := g_DT) (S := Set.Icc 0 T) (α := α)
    (fun i j => jointGramEntry_euclidean_contDiffOn T g_DT hJ α i j) i j k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointDeTurckVFComp_contDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hexp : (fun q : ℝ × E =>
        Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2) =
      fun q : ℝ × E => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I) (g_DT q.1) α a b q.2 *
          (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α a b k q.2 -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k q.2) := by
    funext q
    rw [Coordinates.chartDeTurckVFComp_def]
  rw [hexp]
  refine ContDiffOn.sum (fun a _ => ContDiffOn.sum (fun b _ => ?_))
  refine (invGramOnE_joint_contDiffOn T g_DT hJ α a b).mul ?_
  refine (jointChristoffel_contDiffOn T g_DT hJ α a b k).sub ?_
  have hbg : ContDiffOn ℝ ∞ (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)
      (interior (extChartAt I α).target) :=
    chartChristoffel_contDiffOn_interior (I := I) g_bg α a b k
  exact (hbg.comp contDiffOn_snd (fun q hq => hq.2))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointDeTurckVFComp_alongChart_contMDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (k : Fin (Module.finrank ℝ E)) {s : Set ℝ} (hs : s ⊆ Set.Icc 0 T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M =>
        Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k
          (extChartAt I α q.2))
      (s ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  set G : ℝ × E → ℝ :=
    fun q : ℝ × E => Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2
    with hG_def
  have hGEuclid : ContDiffOn ℝ ∞ G (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
    jointDeTurckVFComp_contDiffOn g_bg T g_DT hJ α k
  set f : ℝ × M → ℝ × E := fun q : ℝ × M => (q.1, extChartAt I α q.2) with hf_def
  have hf_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ f
      (s ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    refine ContMDiffOn.prodMk_space contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).comp contMDiffOn_snd ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    exact chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hx
  have hmaps : Set.MapsTo f (s ×ˢ chartLeviCivitaGoodSet (I := I) α)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨hs ht, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx⟩
  intro q hq
  have hGf : ContDiffWithinAt ℝ ∞ G (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) (f q) :=
    hGEuclid.contDiffWithinAt (hmaps hq)
  exact hGf.comp_contMDiffWithinAt (hf_smooth q hq) hmaps

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma deTurckVF_jointContMDiffOn_goodSet
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    {s : Set ℝ} (hs : s ⊆ Set.Icc 0 T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (s ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  classical
  set f : ℝ × M → TangentBundle I M :=
    fun q => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
      : TangentBundle I M) with hf
  have hmaps : Set.MapsTo f (s ×ˢ chartLeviCivitaGoodSet (I := I) α)
      (trivializationAt E (TangentSpace I) α).source := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
      chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
    rw [TangentBundle.trivializationAt_source]
    rwa [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I)] at hbase
  rw [(trivializationAt E (TangentSpace I) α).contMDiffOn_iff
    (IM := 𝓘(ℝ, ℝ).prod I) (n := ∞) hmaps]
  refine ⟨?_, ?_⟩
  · refine contMDiffOn_snd.congr ?_
    rintro ⟨t, x⟩ _; rfl
  · have hread_eq : ∀ q ∈ s ×ˢ chartLeviCivitaGoodSet (I := I) α,
        ((trivializationAt E (TangentSpace I) α) (f q)).2 =
          ∑ k : Fin (Module.finrank ℝ E),
            Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k
                (extChartAt I α q.2) •
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k : E) := by
      rintro ⟨t, x⟩ ⟨_, hx⟩
      have hrepr : ((trivializationAt E (TangentSpace I) α) (f (t, x))).2 =
          ∑ k : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
                ((trivializationAt E (TangentSpace I) α) (f (t, x))).2 k •
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k : E) :=
        (Module.Basis.sum_repr (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
          ((trivializationAt E (TangentSpace I) α) (f (t, x))).2).symm
      rw [hrepr]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1
      have hcoeff := chartCoeff_deTurckVF_eq_chartDeTurckVFComp (I := I) (g_DT t) g_bg α k hx
      rw [← hcoeff]
      rfl
    have hsummand : ∀ k : Fin (Module.finrank ℝ E),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, E)) ∞
          (fun q : ℝ × M =>
            Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k
                (extChartAt I α q.2) •
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k : E))
          (s ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      intro k
      exact (jointDeTurckVFComp_alongChart_contMDiffOn g_bg T g_DT hJ α k hs).smul
        contMDiffOn_const
    refine ContMDiffOn.congr ?_ hread_eq
    exact contMDiffOn_finsetSum (fun k _ => hsummand k)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckVF_jointContMDiffOn_of_jointChartGram
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT)
    {s : Set ℝ} (hs : s ⊆ Set.Icc 0 T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (s ×ˢ Set.univ) := by
  refine contMDiffOn_of_locally_contMDiffOn ?_
  rintro ⟨t, x⟩ _
  refine ⟨Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) x,
    isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) x),
    ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) (α := x)⟩, ?_⟩
  have hset : (s ×ˢ (Set.univ : Set M)) ∩
      (Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) x) =
      s ×ˢ chartLeviCivitaGoodSet (I := I) x := by
    ext ⟨u, y⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, and_true]
  rw [hset]
  exact deTurckVF_jointContMDiffOn_goodSet g_bg T g_DT hJ x hs

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicci_chartRegularity_of_jointChartGramSmooth
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun q : ℝ × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j
              (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ (chartAt H α).source)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact deTurckVF_jointContMDiffOn_of_jointChartGram (I := I) g_bg T g_DT hJ
      (Set.Ioo_subset_Icc_self)
  · exact deTurckVF_jointContMDiffOn_of_jointChartGram (I := I) g_bg T g_DT hJ
      (subset_refl _)
  · intro x₀ i j
    exact (hJ x₀ i j).mono
      (Set.prod_mono Set.Ioo_subset_Icc_self (subset_refl _))
  · intro x₀ i j
    exact ((hJ x₀ i j).mono
      (Set.prod_mono Set.Ico_subset_Icc_self (subset_refl _))).continuousOn
  · intro α i j
    have hcont : ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j)
        (Set.Icc 0 T ×ˢ (chartAt H α).source) := by
      have hbase : (chartAt H α).source ⊆ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source]
      exact (hJ α i j).continuousOn.mono (Set.prod_mono (subset_refl _) hbase)
    refine hcont.congr ?_
    intro q hq
    have hsrc : q.2 ∈ (chartAt H α).source := hq.2
    have hsrc' : q.2 ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact hsrc
    change DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j
          (extChartAt I α q.2)
        = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α q.2 i j
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, (extChartAt I α).left_inv hsrc']
  · intro α i j k _hk
    exact deTurckChartGramOnE_iteratedFDeriv_jointContinuousOn_of_jointChartGram
      (I := I) T g_DT hJ α i j k

omit [NeZero (Module.finrank ℝ E)] in
private lemma param_spatial_partialDeriv_contDiffOn
    (G : ℝ × E → ℝ) (T : ℝ) (V : Set E) (hVopen : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G (Set.Icc 0 T ×ˢ V)) (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (fun y => G (q.1, y)) q.2)
      (Set.Icc 0 T ×ˢ V) := by
  classical
  set S := Set.Icc (0 : ℝ) T ×ˢ V with hS_def
  suffices h : ContDiffOn ℝ ∞
      (fun q : ℝ × E => fderiv ℝ (fun y' => G (q.1, y')) q.2 (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m)) S from
    h.congr (fun ⟨t, y⟩ _ => by rw [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv])
  rcases lt_trichotomy T 0 with hT | rfl | hT_pos
  · have hSempty : S = ∅ := by
      rw [hS_def, Set.Icc_eq_empty (not_le.mpr hT), Set.empty_prod]
    rw [hSempty]; exact contDiffOn_empty
  · have hslice0 : ContDiffOn ℝ ∞ (fun y => G (0, y)) V :=
      hG.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn
        (fun y hy => Set.mk_mem_prod (Set.left_mem_Icc.mpr (le_refl 0)) hy)
    exact ((hslice0.fderiv_of_isOpen hVopen (by exact_mod_cast le_top)).clm_apply
        (contDiffOn_const (c := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m))).comp
      contDiffOn_snd Set.mapsTo_snd_prod |>.congr
      (fun ⟨t, y⟩ ⟨ht, _⟩ => by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; rfl)
  · have hUD : UniqueDiffOn ℝ S :=
      UniqueDiffOn.prod (uniqueDiffOn_Icc hT_pos) hVopen.uniqueDiffOn
    exact ((hG.fderivWithin hUD (by exact_mod_cast le_top)).clm_apply
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m)))).congr
      (fun ⟨t, y⟩ ⟨ht, hy⟩ => by
        rw [← fderivWithin_of_isOpen (𝕜 := ℝ) hVopen hy]
        exact fderivWithin_spatial_slice_eq G t y hVopen hy
          (fun y' hy' => Set.mk_mem_prod ht hy')
          (hG.differentiableOn (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (t, y) ⟨ht, hy⟩) _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartChristoffel_partialDeriv_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (m i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α i j k) q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  have hbase := jointChristoffel_contDiffOn T g_DT hJ α i j k
  exact (param_spatial_partialDeriv_contDiffOn
    (fun q : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α i j k q.2)
    T (interior (extChartAt I α).target) isOpen_interior hbase m).congr
    (fun ⟨t, y⟩ _ => rfl)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartRiemann_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        DifferentialGeometry.Geometry.Curvature.chartRiemannTensor (I := I) (g_DT q.1) α i j k l q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.contDiffOn_chartRiemannTensor_of_chartGram (g := g_DT) (S := Set.Icc 0 T) (α := α)
    (fun i j => jointGramEntry_euclidean_contDiffOn T g_DT hJ α i j) i j k l

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartRicci_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        DifferentialGeometry.Geometry.Curvature.chartRicciTensor (I := I) (g_DT q.1) α i k q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.contDiffOn_chartRicciTensor_of_chartGram (g := g_DT) (S := Set.Icc 0 T) (α := α)
    (fun i j => jointGramEntry_euclidean_contDiffOn T g_DT hJ α i j) i k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartGramOnE_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
  (jointGramEntry_euclidean_contDiffOn T g_DT hJ α i j).congr
    (fun ⟨t, y⟩ _ => by rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def])

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartDeTurckVFComp_partialDeriv_contDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (m k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k) q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  have hbase := jointDeTurckVFComp_contDiffOn g_bg T g_DT hJ α k
  exact (param_spatial_partialDeriv_contDiffOn
    (fun q : ℝ × E => Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2)
    T (interior (extChartAt I α).target) isOpen_interior hbase m).congr
    (fun ⟨t, y⟩ _ => rfl)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartGramOnE_partialDeriv_contDiffOn
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (m i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j) q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
  gramOnE_partialDeriv_joint_contDiffOn T g_DT hJ α m i j

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartLieDeTurckComp_contDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp (I := I)
          (g_DT q.1) g_bg α i j
          q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hexp : (fun q : ℝ × E =>
        DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp
          (I := I) (g_DT q.1) g_bg α i j q.2) =
      fun q : ℝ × E =>
        (∑ k : Fin (Module.finrank ℝ E),
            Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2 *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j) q.2)
        + (∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α k j q.2 *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k) q.2)
        + (∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i k q.2 *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k) q.2) := by
    funext q
    rw [DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp_def]
  rw [hexp]
  refine ((ContDiffOn.sum (fun k _ => ?_)).add (ContDiffOn.sum (fun k _ => ?_))).add
    (ContDiffOn.sum (fun k _ => ?_))
  · exact (jointDeTurckVFComp_contDiffOn g_bg T g_DT hJ α k).mul
      (jointChartGramOnE_partialDeriv_contDiffOn T g_DT hJ α k i j)
  · exact (jointChartGramOnE_contDiffOn T g_DT hJ α k j).mul
      (jointChartDeTurckVFComp_partialDeriv_contDiffOn g_bg T g_DT hJ α i k)
  · exact (jointChartGramOnE_contDiffOn T g_DT hJ α i k).mul
      (jointChartDeTurckVFComp_partialDeriv_contDiffOn g_bg T g_DT hJ α j k)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartDeTurckRicciRHS_contDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS
          (I := I) (g_DT q.1) g_bg α i k q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hexp : (fun q : ℝ × E =>
        DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS
          (I := I) (g_DT q.1) g_bg α i k q.2) =
      fun q : ℝ × E =>
        -2 * DifferentialGeometry.Geometry.Curvature.chartRicciTensor (I := I) (g_DT q.1) α i k q.2 +
          DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp
            (I := I) (g_DT q.1) g_bg α i k q.2 := by
    funext q
    rw [DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS_def]
  rw [hexp]
  exact (contDiffOn_const.mul (jointChartRicci_contDiffOn T g_DT hJ α i k)).add
    (jointChartLieDeTurckComp_contDiffOn g_bg T g_DT hJ α i k)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem jointChartDeTurckRicciRHS_alongChart_contMDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M =>
        DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS (I := I)
          (g_DT q.1) g_bg α i k
          (extChartAt I α q.2))
      (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  set G : ℝ × E → ℝ :=
    fun q : ℝ × E =>
      DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS (I := I)
        (g_DT q.1) g_bg α i k q.2
    with hG_def
  have hGEuclid : ContDiffOn ℝ ∞ G (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
    jointChartDeTurckRicciRHS_contDiffOn g_bg T g_DT hJ α i k
  set f : ℝ × M → ℝ × E := fun q : ℝ × M => (q.1, extChartAt I α q.2) with hf_def
  have hf_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ f
      (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    refine ContMDiffOn.prodMk_space contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).comp contMDiffOn_snd ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    exact chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hx
  have hmaps : Set.MapsTo f (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx⟩
  intro q hq
  have hGf : ContDiffWithinAt ℝ ∞ G (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) (f q) :=
    hGEuclid.contDiffWithinAt (hmaps hq)
  exact hGf.comp_contMDiffWithinAt (hf_smooth q hq) hmaps

end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Regularity

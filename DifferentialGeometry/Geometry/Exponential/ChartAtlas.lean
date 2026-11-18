module

public import DifferentialGeometry.Geometry.Exponential.Trivialization
public import DifferentialGeometry.Analysis.Calculus.PerturbedIdentity
public import DifferentialGeometry.Geometry.Exponential.ScaledFamily
public import DifferentialGeometry.Geometry.Exponential.TransferIsotopyInverse

@[expose] public section



open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false
open scoped Manifold ContDiff Topology ENNReal
open Set Function Bundle Filter Metric
noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Exponential (contMDiff_scaledExp)
open DifferentialGeometry.Analysis.Calculus (calc_C1_small)
open DifferentialGeometry.Geometry.Riemannian.Exponential (tanLen tanLen_smul exists_pos_le_finset)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Complete
variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

def chartExp (c : M) (z : M × E) : M :=
  expMapIntrinsic g hEnorm z.1 ((trivializationAt E (TangentSpace I) c).symmL ℝ z.1 z.2)

def chartPsi (c : M) (z : E × E) : E :=
  extChartAt I c (chartExp g hEnorm c ((extChartAt I c).symm z.1, z.2))

def chartDom (c : M) : Set (E × E) :=
  {z | z.1 ∈ (extChartAt I c).target ∧
    chartExp g hEnorm c ((extChartAt I c).symm z.1, z.2) ∈ (extChartAt I c).source}

theorem chartExp_contMDiffOn (c : M) :
    ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ (chartExp g hEnorm c)
      (trivializationAt E (TangentSpace I) c).target :=
  contMDiffOn_expMapIntrinsic_trivialization g hEnorm _

theorem chartExp_zero (c : M) (y : M) :
    chartExp g hEnorm c (y, 0) = y := by
  simp only [chartExp, map_zero]
  exact expMapIntrinsic_zero g hEnorm y

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem baseSet_eq_source (c : M) :
    (trivializationAt E (TangentSpace I) c).baseSet = (extChartAt I c).source := by
  rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem chartLift_contMDiffOn (c : M) :
    ContMDiffOn 𝓘(ℝ, E × E) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : E × E => ((extChartAt I c).symm z.1, z.2)) ((extChartAt I c).target ×ˢ univ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, E × E) I ∞ (fun z : E × E => (extChartAt I c).symm z.1)
      ((extChartAt I c).target ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm c).comp (contDiff_fst.contMDiff.contMDiffOn)
      (fun z hz => hz.1)
  exact h1.prodMk (contDiff_snd.contMDiff.contMDiffOn)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem chartLift_mapsTo (c : M) :
    MapsTo (fun z : E × E => ((extChartAt I c).symm z.1, z.2)) ((extChartAt I c).target ×ˢ univ)
      (trivializationAt E (TangentSpace I) c).target := by
  intro z hz
  rw [Bundle.Trivialization.target_eq, baseSet_eq_source]
  exact ⟨(extChartAt I c).map_target hz.1, trivial⟩

theorem chartDom_isOpen (c : M) : IsOpen (chartDom g hEnorm (I := I) c) := by
  have hc : ContinuousOn (fun z : E × E =>
      chartExp g hEnorm c ((extChartAt I c).symm z.1, z.2))
      ((extChartAt I c).target ×ˢ univ) :=
    ((chartExp_contMDiffOn g hEnorm c).comp (chartLift_contMDiffOn c)
      (chartLift_mapsTo c)).continuousOn
  have := hc.isOpen_inter_preimage ((isOpen_extChartAt_target (I := I) c).prod isOpen_univ)
    (isOpen_extChartAt_source (I := I) c)
  convert this using 1
  ext z
  simp only [chartDom, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage]

theorem chartPsi_contDiffOn (c : M) :
    ContDiffOn ℝ ∞ (chartPsi g hEnorm c) (chartDom g hEnorm (I := I) c) := by
  have h1 : ContMDiffOn 𝓘(ℝ, E × E) I ∞ (fun z : E × E =>
      chartExp g hEnorm c ((extChartAt I c).symm z.1, z.2))
      ((extChartAt I c).target ×ˢ univ) :=
    (chartExp_contMDiffOn g hEnorm c).comp (chartLift_contMDiffOn c)
      (chartLift_mapsTo c)
  have h2 : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (chartPsi g hEnorm c)
      (chartDom g hEnorm (I := I) c) := by
    have hext : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I c) (extChartAt I c).source :=
      by rw [extChartAt_source]; exact contMDiffOn_extChartAt
    refine hext.comp (h1.mono ?_) ?_
    · intro z hz; exact ⟨hz.1, trivial⟩
    · intro z hz; simpa [extChartAt_source] using hz.2
  exact contMDiffOn_iff_contDiffOn.mp h2

theorem chartPsi_zero (c : M) {x : E} (hx : x ∈ (extChartAt I c).target) :
    chartPsi g hEnorm c (x, 0) = x := by
  simp only [chartPsi, chartExp_zero]
  exact (extChartAt I c).right_inv hx

theorem chartDom_zero (c : M) {x : E} (hx : x ∈ (extChartAt I c).target) :
    (x, (0 : E)) ∈ chartDom g hEnorm (I := I) c := by
  refine ⟨hx, ?_⟩
  rw [chartExp_zero]
  exact (extChartAt I c).map_target hx

def secBundle (X : ∀ y : M, TangentSpace I y) : M → TangentBundle I M := fun y => ⟨y, X y⟩

def coordSec (c : M) (X : ∀ y : M, TangentSpace I y) : E → E := fun x =>
  ((trivializationAt E (TangentSpace I) c) (secBundle X ((extChartAt I c).symm x))).2

def scaledExp (X : ∀ y : M, TangentSpace I y) (μ : ℝ) : M → M :=
  fun y => expMapIntrinsic g hEnorm y (μ • X y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem coordSec_contDiffOn (c : M) (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (secBundle X)) :
    ContDiffOn ℝ ∞ (coordSec c X) (extChartAt I c).target := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞
      (fun x : E => secBundle X ((extChartAt I c).symm x)) (extChartAt I c).target :=
    hX.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)
  have he : ContMDiffOn I.tangent (I.prod 𝓘(ℝ, E)) ∞ (trivializationAt E (TangentSpace I) c)
      (trivializationAt E (TangentSpace I) c).source :=
    (trivializationAt E (TangentSpace I) c).contMDiffOn
  have h2 := he.comp h1 (fun x hx => by
    refine ((trivializationAt E (TangentSpace I) c).mem_source).mpr ?_
    rw [baseSet_eq_source]
    exact (extChartAt I c).map_target hx)
  have h3 := contMDiff_snd.comp_contMDiffOn h2
  exact contMDiffOn_iff_contDiffOn.mp h3

theorem scaledExp_coord (c : M) (X : ∀ y : M, TangentSpace I y) (μ : ℝ) {x : E}
    (hx : x ∈ (extChartAt I c).target) :
    scaledExp g hEnorm X μ ((extChartAt I c).symm x) =
      chartExp g hEnorm c ((extChartAt I c).symm x, μ • coordSec c X x) := by
  set p := (extChartAt I c).symm x with hp
  have hpb : p ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    rw [baseSet_eq_source]; exact (extChartAt I c).map_target hx
  have hcoord : coordSec c X x = (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p (X p) := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ (trivializationAt E (TangentSpace I) c) hpb]; rfl
  simp only [chartExp, scaledExp]
  rw [hcoord, ← map_smul, Bundle.Trivialization.symmL_continuousLinearMapAt _ hpb]

theorem scaledExp_ext (c : M) (X : ∀ y : M, TangentSpace I y) (μ : ℝ) {x : E}
    (hx : x ∈ (extChartAt I c).target) :
    extChartAt I c (scaledExp g hEnorm X μ ((extChartAt I c).symm x)) =
      chartPsi g hEnorm c (x, μ • coordSec c X x) := by
  rw [scaledExp_coord g hEnorm c X μ hx]; rfl

theorem contMDiff_scaledExp_fam (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (secBundle X)) (μ : ℝ) :
    ContMDiff I I ∞ (scaledExp g hEnorm X μ) :=
  contMDiff_scaledExp g hEnorm (secBundle X) (fun _ => μ) hX contMDiff_const

omit [NeZero (Module.finrank ℝ E)] in
theorem fderiv_injective_of_close {L : E →L[ℝ] E}
    (hLb : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) : Function.Injective L := by
  have hnorm : ‖ContinuousLinearMap.id ℝ E - L‖ < 1 := by
    rw [norm_sub_rev]
    exact lt_of_le_of_lt hLb (by norm_num)
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hnorm
  have huL : (↑u : E →L[ℝ] E) = L := by
    simpa only [ContinuousLinearMap.one_def, sub_sub_cancel] using hu
  have hleft : Function.LeftInverse (fun v : E => (↑u⁻¹ : E →L[ℝ] E) v) L := by
    intro v
    have h : (↑u⁻¹ : E →L[ℝ] E) * L = 1 := by
      rw [← huL]
      exact u.inv_mul
    have hv := congrArg (fun f : E →L[ℝ] E => f v) h
    simpa using hv
  exact hleft.injective

theorem scaledExp_immersion (c : M) (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (secBundle X)) (μ : ℝ) {x : E}
    (hx : x ∈ (extChartAt I c).target) {L : E →L[ℝ] E}
    (hL : HasFDerivAt (fun y => chartPsi g hEnorm c (y, μ • coordSec c X y)) L x)
    (hLb : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    (hq : scaledExp g hEnorm X μ ((extChartAt I c).symm x) ∈ (extChartAt I c).source) :
    Function.Injective (mfderiv I I (scaledExp g hEnorm X μ) ((extChartAt I c).symm x)) := by
  set p := (extChartAt I c).symm x with hp
  set F := scaledExp g hEnorm X μ with hF
  have hpS : p ∈ (extChartAt I c).source := (extChartAt I c).map_target hx
  have hFd : MDifferentiableAt I I F p :=
    ((contMDiff_scaledExp_fam g hEnorm X hX μ) p).mdifferentiableAt (by simp)
  have hqS : F p ∈ (chartAt H c).source := by rwa [extChartAt_source] at hq
  have hpS' : p ∈ (chartAt H c).source := by rwa [extChartAt_source] at hpS
  have hextq : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I c) (F p) := mdifferentiableAt_extChartAt hqS
  have hextp : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I c) p := mdifferentiableAt_extChartAt hpS'
  set G : E → E := fun y => chartPsi g hEnorm c (y, μ • coordSec c X y) with hG
  have hextpx : extChartAt I c p = x := (extChartAt I c).right_inv hx
  have hLd : HasFDerivAt G L (extChartAt I c p) := by rw [hextpx]; exact hL
  have hGd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) G (extChartAt I c p) := hLd.differentiableAt.mdifferentiableAt
  have h1 : mfderiv I 𝓘(ℝ, E) (fun y => extChartAt I c (F y)) p =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I c) (F p)).comp (mfderiv I I F p) :=
    mfderiv_comp p hextq hFd
  have hev : (fun y => extChartAt I c (F y)) =ᶠ[𝓝 p] (G ∘ extChartAt I c) := by
    filter_upwards [(isOpen_extChartAt_source (I := I) c).mem_nhds hpS] with y hy
    have := scaledExp_ext g hEnorm c X μ (x := extChartAt I c y) ((extChartAt I c).map_source hy)
    rw [(extChartAt I c).left_inv hy] at this
    exact this
  have h2 : mfderiv I 𝓘(ℝ, E) (fun y => extChartAt I c (F y)) p =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G (extChartAt I c p)).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I c) p) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp p hGd hextp
  have hGm : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G (extChartAt I c p) = L := by
    rw [mfderiv_eq_fderiv]; exact hLd.fderiv
  have hinj1 : Function.Injective (mfderiv I 𝓘(ℝ, E) (extChartAt I c) p) :=
    (isInvertible_mfderiv_extChartAt hpS).bijective.1
  have hinj2 : Function.Injective
      ((mfderiv I 𝓘(ℝ, E) (extChartAt I c) (F p)).comp (mfderiv I I F p)) := by
    rw [h1.symm.trans h2, hGm]
    exact (fderiv_injective_of_close hLb).comp hinj1
  exact Function.Injective.of_comp hinj2

end Complete

structure CkAtlas (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  n : ℕ
  ctr : Fin n → M
  rad : Fin n → ℝ
  closedBall_sub : ∀ i, closedBall (extChartAt I (ctr i) (ctr i)) (rad i) ⊆
    (extChartAt I (ctr i)).target

def CkAtlas.U {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (A : CkAtlas I M) (i : Fin A.n) : Set M :=
  (extChartAt I (A.ctr i)).source ∩
    extChartAt I (A.ctr i) ⁻¹' ball (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i)

def CkAtlas.cover {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (A : CkAtlas I M) : Set M := ⋃ i, A.U i

omit [FiniteDimensional ℝ E] in
theorem CkAtlas.isOpen_U {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (A : CkAtlas I M) (i : Fin A.n) : IsOpen (A.U i) :=
  by
    unfold DifferentialGeometry.Geometry.Riemannian.Exponential.CkAtlas.U
    rw [extChartAt_source]
    exact isOpen_extChartAt_preimage (I := I) (A.ctr i) isOpen_ball

omit [FiniteDimensional ℝ E] in
theorem CkAtlas.exists_cover_of_isCompact {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M} (hK : IsCompact K) :
    ∃ A : CkAtlas I M, K ⊆ A.cover := by
  have hr : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target := by
    intro x
    obtain ⟨r, hr, hsub⟩ :=
      Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) x) _ (mem_extChartAt_target (I := I) x)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  choose r hr0 hrsub using hr
  let U : M → Set M := fun x =>
    (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (r x)
  have hUo : ∀ x, IsOpen (U x) := fun x => isOpen_extChartAt_preimage' x isOpen_ball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo
    (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source (I := I) x, mem_ball_self (hr0 x)⟩)
  refine ⟨⟨t.card, fun i => (t.equivFin.symm i : M), fun i => r (t.equivFin.symm i : M),
    fun i => hrsub _⟩, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  refine mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩
  simpa [CkAtlas.U, U] using hyx

section Complete2
variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

def CkSmall (A : CkAtlas I M) (X : ∀ y : M, TangentSpace I y) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ i, ∀ x ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i),
    tanLen g (secBundle X ((extChartAt I (A.ctr i)).symm x)) < ε ∧
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j (coordSec (A.ctr i) X) x‖ < ε

omit [LocallyCompactSpace M] in
theorem edist_scaledExp_le (X : ∀ y : M, TangentSpace I y) (μ : ℝ) (p : M) :
    Manifold.riemannianEDist I p (scaledExp g hEnorm X μ p) ≤
      ENNReal.ofReal (|μ| * tanLen g (secBundle X p)) := by
  have h := intrinsicGeodesic_riemannianEDist_le_radius (I := I) g hEnorm p (μ • X p)
    (t := 1) zero_le_one
  have h2 : tanLen g (⟨p, μ • X p⟩ : TangentBundle I M) =
      |μ| * tanLen g (secBundle X p) := tanLen_smul g p μ (X p)
  rw [mul_one] at h
  simp only [scaledExp, expMapIntrinsic_def]
  refine h.trans (le_of_eq ?_)
  rw [← h2]; rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [LocallyCompactSpace M] in
theorem lebesgue_riemannian [RegularSpace M] {ι : Type*} {D : Set M} (hD : IsCompact D)
    {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hDU : D ⊆ ⋃ i, U i) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ p ∈ D, ∀ q : M, Manifold.riemannianEDist I p q < δ →
      ∃ i, p ∈ U i ∧ q ∈ U i := by
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : EMetricSpace M := EMetricSpace.ofT0PseudoEMetricSpace M
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_emetric (γ := M) hD hU hDU
  refine ⟨δ, hδ, ?_⟩
  intro p hp q hpq
  obtain ⟨i, hi⟩ := hleb p hp
  refine ⟨i, hi ?_, hi ?_⟩
  · exact Metric.mem_eball_self hδ
  · rw [Metric.mem_eball, edist_comm]
    exact hpq

theorem exists_pos_forall_le_fin (n : ℕ) (e : Fin n → ℝ) (he : ∀ i, 0 < e i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ e i := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_le_finset (Finset.univ : Finset (Fin n)) e he
  exact ⟨ρ, hρ, fun i => h i (Finset.mem_univ i)⟩

theorem transfer_family_good (A : CkAtlas I M) {D : Set M} (hD : IsCompact D)
    (hDA : D ⊆ A.cover) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : (∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (secBundle X) → CkSmall g A X 1 ε →
      ∀ μ : ℝ, |μ| ≤ 2 →
        (∀ p ∈ A.cover, Function.Injective (mfderiv I I (scaledExp g hEnorm X μ) p)) ∧
        InjOn (scaledExp g hEnorm X μ) D := by
  have hcalc : ∀ i : Fin A.n, ∃ e : ℝ, 0 < e ∧ ∀ cc : E → E,
      ContDiffOn ℝ 1 cc (extChartAt I (A.ctr i)).target →
      (∀ x ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i),
        ‖cc x‖ ≤ e ∧ ‖fderiv ℝ cc x‖ ≤ e) → ∀ μ : ℝ, |μ| ≤ 2 →
      (∀ x ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i),
        (x, μ • cc x) ∈ chartDom g hEnorm (I := I) (A.ctr i)) ∧
      (∀ x ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i), ∃ L : E →L[ℝ] E,
        HasFDerivAt (fun y => chartPsi g hEnorm (A.ctr i) (y, μ • cc y)) L x ∧
          ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) ∧
      (∀ x ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i),
        ∀ y ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i),
        ‖x - y‖ ≤ 2 * ‖chartPsi g hEnorm (A.ctr i) (x, μ • cc x) -
          chartPsi g hEnorm (A.ctr i) (y, μ • cc y)‖) := fun i =>
    calc_C1_small (chartDom_isOpen g hEnorm (A.ctr i)) (isOpen_extChartAt_target (A.ctr i))
      ((chartPsi_contDiffOn g hEnorm (A.ctr i)).of_le (by exact_mod_cast le_top))
      (A.closedBall_sub i) (fun x hx => chartPsi_zero g hEnorm (A.ctr i) hx)
      (fun x hx => chartDom_zero g hEnorm (A.ctr i) hx)
  choose e he hcalc using hcalc
  obtain ⟨ε0, hε0, hε0le⟩ := exists_pos_forall_le_fin A.n e he
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_riemannian (I := I) hD (fun i => A.isOpen_U i)
    (by simpa [DifferentialGeometry.Geometry.Riemannian.Exponential.CkAtlas.cover] using hDA)
  obtain ⟨δ0, hδ0, hδ0le⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ ENNReal.ofReal δ0 ≤ δ := by
    rcases eq_top_or_lt_top δ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h.ne, by rw [ENNReal.ofReal_toReal h.ne]⟩
  refine ⟨min ε0 (δ0 / 8), lt_min hε0 (by linarith), ?_⟩
  intro X hX hsmall μ hμ
  set ε := min ε0 (δ0 / 8) with hε
  have hεpos : 0 < ε := lt_min hε0 (by linarith)
  have hε1 : ε ≤ ε0 := min_le_left _ _
  have hε2 : ε ≤ δ0 / 8 := min_le_right _ _
  have hcoord : ∀ i, ∀ x ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i),
      ‖coordSec (A.ctr i) X x‖ ≤ e i ∧ ‖fderiv ℝ (coordSec (A.ctr i) X) x‖ ≤ e i := by
    intro i x hx
    have h0 := (hsmall i x hx).2 0 (by norm_num)
    have h1 := (hsmall i x hx).2 1 le_rfl
    rw [norm_iteratedFDeriv_zero] at h0
    have h1' : ‖fderiv ℝ (coordSec (A.ctr i) X) x‖ < ε := by
      have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := coordSec (A.ctr i) X) (x := x) (n := 0)
      rw [norm_iteratedFDeriv_zero] at this
      rw [this]; exact h1
    exact ⟨(h0.trans_le (hε1.trans (hε0le i))).le, (h1'.trans_le (hε1.trans (hε0le i))).le⟩
  have hres := fun i => hcalc i (coordSec (A.ctr i) X)
    ((coordSec_contDiffOn (A.ctr i) X hX).of_le (by exact_mod_cast le_top)) (hcoord i) μ hμ
  constructor
  · intro p hp
    obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
    have hpS : p ∈ (extChartAt I (A.ctr i)).source := hpi.1
    set x := extChartAt I (A.ctr i) p with hx
    have hxb : x ∈ closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i) :=
      ball_subset_closedBall hpi.2
    have hxT : x ∈ (extChartAt I (A.ctr i)).target := (extChartAt I (A.ctr i)).map_source hpS
    have hpx : (extChartAt I (A.ctr i)).symm x = p := (extChartAt I (A.ctr i)).left_inv hpS
    obtain ⟨L, hL, hLb⟩ := (hres i).2.1 x hxb
    have hq : scaledExp g hEnorm X μ ((extChartAt I (A.ctr i)).symm x) ∈
        (extChartAt I (A.ctr i)).source := by
      rw [scaledExp_coord g hEnorm _ X μ hxT]
      exact ((hres i).1 x hxb).2
    have := scaledExp_immersion g hEnorm (A.ctr i) X hX μ hxT hL hLb hq
    rwa [hpx] at this
  · intro p hpD q hqD hpq
    have hpA := hDA hpD
    obtain ⟨j, hpj⟩ := mem_iUnion.mp hpA
    have hqA := hDA hqD
    obtain ⟨j2, hqj2⟩ := mem_iUnion.mp hqA
    have hlen : ∀ (k : Fin A.n) (y : M), y ∈ A.U k →
        Manifold.riemannianEDist I y (scaledExp g hEnorm X μ y) ≤ ENNReal.ofReal (2 * ε) := by
      intro k y hyk
      have hxb : extChartAt I (A.ctr k) y ∈
          closedBall (extChartAt I (A.ctr k) (A.ctr k)) (A.rad k) :=
        ball_subset_closedBall hyk.2
      have h1 := (hsmall k _ hxb).1
      have hli := (extChartAt I (A.ctr k)).left_inv hyk.1
      rw [hli] at h1
      have hm : |μ| * tanLen g (secBundle X y) ≤ 2 * ε :=
        mul_le_mul hμ h1.le (Real.sqrt_nonneg _) (by norm_num)
      exact (edist_scaledExp_le g hEnorm X μ y).trans (ENNReal.ofReal_le_ofReal hm)
    have hd : Manifold.riemannianEDist I p q < δ := by
      have h4 : Manifold.riemannianEDist I p q ≤ ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * ε) := by
        have htri : Manifold.riemannianEDist I p q ≤
            Manifold.riemannianEDist I p (scaledExp g hEnorm X μ p) +
              Manifold.riemannianEDist I (scaledExp g hEnorm X μ p) q :=
          Manifold.riemannianEDist_triangle
        refine htri.trans ?_
        refine add_le_add (hlen j p hpj) ?_
        rw [hpq, Manifold.riemannianEDist_comm]
        exact hlen j2 q hqj2
      have h5 : ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * ε) = ENNReal.ofReal (4 * ε) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      rw [h5] at h4
      exact lt_of_le_of_lt h4 (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ0).mpr (by linarith)) hδ0le)
    obtain ⟨i, hpi, hqi⟩ := hleb p hpD q hd
    have hxp := ball_subset_closedBall hpi.2
    have hxq := ball_subset_closedBall hqi.2
    have hTp : extChartAt I (A.ctr i) p ∈ (extChartAt I (A.ctr i)).target :=
      (extChartAt I (A.ctr i)).map_source hpi.1
    have hTq : extChartAt I (A.ctr i) q ∈ (extChartAt I (A.ctr i)).target :=
      (extChartAt I (A.ctr i)).map_source hqi.1
    have hep := scaledExp_ext g hEnorm (A.ctr i) X μ hTp
    have heq2 := scaledExp_ext g hEnorm (A.ctr i) X μ hTq
    have hli1 := (extChartAt I (A.ctr i)).left_inv hpi.1
    have hli2 := (extChartAt I (A.ctr i)).left_inv hqi.1
    rw [hli1] at hep
    rw [hli2] at heq2
    have hGeq : chartPsi g hEnorm (A.ctr i)
          (extChartAt I (A.ctr i) p, μ • coordSec (A.ctr i) X (extChartAt I (A.ctr i) p)) =
        chartPsi g hEnorm (A.ctr i)
          (extChartAt I (A.ctr i) q, μ • coordSec (A.ctr i) X (extChartAt I (A.ctr i) q)) := by
      rw [← hep, ← heq2, hpq]
    have hb := (hres i).2.2 _ hxp _ hxq
    rw [hGeq, sub_self, norm_zero, mul_zero] at hb
    have hxe : extChartAt I (A.ctr i) p = extChartAt I (A.ctr i) q :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hb)
    have hpq' := congrArg (extChartAt I (A.ctr i)).symm hxe
    rw [hli1, hli2] at hpq'
    exact hpq'

end Complete2

theorem exists_pos_le_forall_le_nat (k : ℕ) (η : (j : ℕ) → j ≤ k → ℝ)
    (hη : ∀ j hj, 0 < η j hj) : ∃ θ : ℝ, 0 < θ ∧ ∀ j (hj : j ≤ k), θ ≤ η j hj := by
  have key : ∀ m, m ≤ k → ∃ θ : ℝ, 0 < θ ∧ ∀ j (hj : j ≤ k), j ≤ m → θ ≤ η j hj := by
    intro m
    induction m with
    | zero =>
      intro h0
      refine ⟨η 0 h0, hη 0 h0, fun j hj hjm => ?_⟩
      obtain rfl : j = 0 := by omega
      exact le_rfl
    | succ m ih =>
      intro hm
      obtain ⟨θ, hθ, h⟩ := ih (by omega)
      refine ⟨min θ (η (m + 1) hm), lt_min hθ (hη _ _), fun j hj hjm => ?_⟩
      rcases Nat.lt_or_ge j (m + 1) with h1 | h1
      · exact (min_le_left _ _).trans (h j hj (by omega))
      · obtain rfl : j = m + 1 := by omega
        exact min_le_right _ _
  obtain ⟨θ, hθ, h⟩ := key k le_rfl
  exact ⟨θ, hθ, fun j hj => h j hj hj⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential

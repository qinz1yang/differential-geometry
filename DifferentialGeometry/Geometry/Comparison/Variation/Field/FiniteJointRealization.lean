module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.RadialBump
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth
public import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
public import DifferentialGeometry.Geometry.Bundle.Hom.Pointwise
public import DifferentialGeometry.Geometry.Comparison.Variation.Field.ParameterVariationCorrection
public import DifferentialGeometry.Geometry.Exponential.Defs
public import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative
public import DifferentialGeometry.Geometry.Geodesic.Maximal.Uniqueness
public import DifferentialGeometry.Geometry.Manifold.IntegralCurve.Connected
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Variation.Field

section CompactExponential

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_compact_exponential
    (g : SmoothRiemannianMetric I M) (C : Set M) (hC : IsCompact C) :
    ∃ (F : TangentBundle I M → M) (U : Set (TangentBundle I M)),
      ContMDiff I.tangent I ∞ F ∧ IsOpen U ∧
      (∀ p, F (⟨p, (0 : E)⟩ : TangentBundle I M) = p) ∧
      (∀ p ∈ C, (⟨p, (0 : E)⟩ : TangentBundle I M) ∈ U) ∧
      ∀ z ∈ U, z.snd ∈ expDomain (I := I) g z.proj ∧
        F z = expMap (I := I) g z.proj z.snd := by
  classical
  let zero : M → TangentBundle I M := fun p => ⟨p, (0 : E)⟩
  have hzero : ContMDiff I I.tangent ∞ zero :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  let K : Set (TangentBundle I M) := zero '' C
  have hK : IsCompact K := hC.image hzero.continuous
  obtain ⟨χ, hχ, hχc, hχone⟩ := exists_bump_nhds (I := I.tangent) hK
  change {z : TangentBundle I M | χ z = 1} ∈ 𝓝ˢ K at hχone
  obtain ⟨O, hOopen, hKO, hOχ⟩ := mem_nhdsSet_iff_exists.mp hχone
  let X : (z : TangentBundle I M) → TangentSpace I.tangent z :=
    fun z => χ z • geodesicVectorField (I := I) g z
  have hX : ContMDiff I.tangent I.tangent.tangent ∞
      (fun z : TangentBundle I M =>
        (⟨z, X z⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
    hχ.smul_section (Geodesic.Flow.contMDiff_geodesicVectorField (I := I) g)
  have hXc : IsCompact (tsupport X) := by
    change HasCompactSupport (χ • geodesicVectorField (I := I) g)
    exact hχc.smul_right
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let hcomplete : ∀ z : TangentBundle I M,
      ∃ c : ℝ → TangentBundle I M, c 0 = z ∧ IsMIntegralCurve c X :=
    exists_globalIntegralCurve_of_compactSupport
      (I := I.tangent) (M := TangentBundle I M) X hX hXc
  have hflow : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun z : ℝ × TangentBundle I M => curveAt X hcomplete z.2 z.1) :=
    contMDiff_curveAt X hX hcomplete
  have hstationary (p : M) (s : ℝ) :
      curveAt X hcomplete (zero p) s = zero p := by
    have hXzero : X (zero p) = 0 := by
      simp only [X, zero, geodesicVectorField_zero_section]
      exact smul_zero _
    have hconst : IsMIntegralCurve (fun _ : ℝ => zero p) X := by
      intro t
      rw [hXzero, ContinuousLinearMap.smulRight_zero]
      exact hasMFDerivAt_const (c := zero p) (x := t)
        (I := 𝓘(ℝ, ℝ)) (I' := I.tangent)
    have heq := integralCurve_eq_of_agree_zero X (hX.of_le (by norm_num))
      (curveAt_integralCurve X hcomplete (zero p)) hconst (by rw [curveAt_zero])
    exact congrFun heq s
  let W : Set (ℝ × TangentBundle I M) :=
    (fun z : ℝ × TangentBundle I M => curveAt X hcomplete z.2 z.1) ⁻¹' O
  have hWopen : IsOpen W := hOopen.preimage hflow.continuous
  have hslice : Icc (-1 : ℝ) 2 ×ˢ K ⊆ W := by
    rintro ⟨s, z⟩ ⟨_, ⟨p, hp, rfl⟩⟩
    change curveAt X hcomplete (zero p) s ∈ O
    rw [hstationary]
    exact hKO ⟨p, hp, rfl⟩
  obtain ⟨A, U, _hAopen, hUopen, hsegA, hKU, hAU⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 2))
      hK hWopen hslice
  let F : TangentBundle I M → M := fun z => (curveAt X hcomplete z 1).proj
  have hF : ContMDiff I.tangent I ∞ F :=
    (contMDiff_proj (TangentSpace I)).comp
      (hflow.comp (contMDiff_const.prodMk contMDiff_id))
  refine ⟨F, U, hF, hUopen, ?_, ?_, ?_⟩
  · intro p
    change (curveAt X hcomplete (zero p) 1).proj = p
    rw [hstationary]
  · intro p hp
    exact hKU ⟨p, hp, rfl⟩
  · intro z hz
    let c : ℝ → TangentBundle I M := curveAt X hcomplete z
    have hc : IsMIntegralCurveOn c (geodesicVectorField (I := I) g)
        (Ioo (-1 : ℝ) 2) := by
      intro s hs
      have hcsO : c s ∈ O := by
        change (s, z) ∈ W
        exact hAU ⟨hsegA (Ioo_subset_Icc_self hs), hz⟩
      have hχs : χ (c s) = 1 := hOχ hcsO
      have hd := (curveAt_integralCurve X hcomplete z).isMIntegralCurveOn
        (Ioo (-1 : ℝ) 2) s hs
      simpa only [c, X, hχs, one_smul] using hd
    have hgeo : Geodesic.Maximal.IsGeodesicOnWithInitial (I := I) g
        (Geodesic.Local.projectCurve (I := I) c) (Ioo (-1 : ℝ) 2) z.proj z.snd := by
      refine ⟨c, (fun _ => rfl), ?_, hc⟩
      simp only [c, curveAt_zero]
    have hdom : z.snd ∈ expDomain (I := I) g z.proj := by
      change Geodesic.Maximal.HasGeodesicAt (I := I) g z.proj z.snd 1
      exact ⟨Geodesic.Local.projectCurve (I := I) c, Ioo (-1 : ℝ) 2, isOpen_Ioo,
        isPreconnected_Ioo, by norm_num, by norm_num, hgeo⟩
    have heq := Geodesic.Maximal.maximalGeodesic_eqOn (I := I) g isOpen_Ioo isPreconnected_Ioo
      (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) hgeo
    refine ⟨hdom, ?_⟩
    change (c 1).proj = Geodesic.Maximal.maximalGeodesic g z.proj z.snd 1
    exact (heq (by norm_num : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2)).symm

end CompactExponential

section JointRealization

open DifferentialGeometry.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

theorem exists_joint_variation_of_linear_fields
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (A : (t : ℝ) → P →L[ℝ] TangentSpace I (gamma t)) (a b : ℝ)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) gamma)
    (hA : ∀ z : P, ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨gamma t, A t z⟩ : TangentBundle I M))) :
    ∃ (f : P × ℝ → M) (U : Set (P × ℝ)),
      ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) f ∧
      IsOpen U ∧
      (∀ t ∈ uIcc a b, ((0 : P), t) ∈ U) ∧
      (∀ t, f (0, t) = gamma t) ∧
      (∀ t ∈ uIcc a b,
        (mfderiv 𝓘(ℝ, P) I (fun z => f (z, t)) 0 : P →L[ℝ] E) = A t) ∧
      (∀ t, A t = 0 → ∀ z, f (z, t) = gamma t) ∧
      ∀ z ∈ U, A z.2 z.1 ∈ expDomain (I := I) g (gamma z.2) ∧
        f z = expMap (I := I) g (gamma z.2) (A z.2 z.1) := by
  classical
  let C : Set M := gamma '' uIcc a b
  have hC : IsCompact C := isCompact_uIcc.image hgamma.continuous
  obtain ⟨F, W, hF, hWopen, hFzero, hzeroW, hexp⟩ :=
    exists_compact_exponential g C hC
  let launch : P × ℝ → TangentBundle I M :=
    fun z => ⟨gamma z.2, A z.2 z.1⟩
  have hlaunch : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I.tangent (8 : ℕ) launch := by
    have h := ContinuousLinearMap.contMDiff_bundle_apply_of_pointwise hA
    exact h.comp (contMDiff_snd.prodMk contMDiff_fst)
  let f : P × ℝ → M := F ∘ launch
  let U : Set (P × ℝ) := launch ⁻¹' W
  have hf : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) f :=
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp hlaunch
  have hUopen : IsOpen U := hWopen.preimage hlaunch.continuous
  have hzeroU (t : ℝ) (ht : t ∈ uIcc a b) : ((0 : P), t) ∈ U := by
    change (⟨gamma t, A t 0⟩ : TangentBundle I M) ∈ W
    rw [map_zero]
    exact hzeroW (gamma t) ⟨t, ht, rfl⟩
  have hfzero (t : ℝ) : f (0, t) = gamma t := by
    change F (⟨gamma t, A t 0⟩ : TangentBundle I M) = gamma t
    rw [map_zero]
    exact hFzero (gamma t)
  have hjet (t : ℝ) (ht : t ∈ uIcc a b) :
      (mfderiv 𝓘(ℝ, P) I (fun z => f (z, t)) 0 : P →L[ℝ] E) = A t := by
    let G : E → M := fun w => F (⟨gamma t, w⟩ : TangentBundle I M)
    have hG : ContMDiff 𝓘(ℝ, E) I ∞ G :=
      hF.comp (contMDiff_tangentFiber (I := I) (gamma t))
    have hGexp : G =ᶠ[𝓝 (0 : E)]
        (fun w : E => expMap (I := I) g (gamma t)
          (show TangentSpace I (gamma t) from w)) := by
      have hmem := (contMDiff_tangentFiber (I := I) (n := ∞)
        (gamma t)).continuous.continuousAt.eventually
          (hWopen.mem_nhds (hzeroW (gamma t) ⟨t, ht, rfl⟩))
      filter_upwards [hmem] with w hw
      exact (hexp (⟨gamma t, w⟩ : TangentBundle I M) hw).2
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have hGderiv : mfderiv 𝓘(ℝ, E) I G 0 = ContinuousLinearMap.id ℝ E := by
      rw [hGexp.mfderiv_eq]
      exact Smoothness.AtZero.mfderiv_expMap_at_zero g (gamma t)
    let At : P →L[ℝ] E := A t
    have hlin : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, E) At 0 :=
      At.differentiableAt.mdifferentiableAt
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, P)) (I' := 𝓘(ℝ, E)) (I'' := I)
      (0 : P) (by simpa only [map_zero] using
        hG.contMDiffAt.mdifferentiableAt (by simp)) hlin
    change mfderiv 𝓘(ℝ, P) I (fun z => f (z, t)) 0 =
      (mfderiv 𝓘(ℝ, E) I G (At 0)).comp
        (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) At 0) at hcomp
    rw [map_zero, hGderiv, mfderiv_eq_fderiv, At.fderiv] at hcomp
    refine hcomp.trans ?_
    ext z
    rfl
  refine ⟨f, U, hf, hUopen, hzeroU, hfzero, hjet, ?_, ?_⟩
  · intro t ht z
    change F (⟨gamma t, A t z⟩ : TangentBundle I M) = gamma t
    rw [ht, zero_apply]
    exact hFzero (gamma t)
  · intro z hz
    exact hexp (launch z) hz

end JointRealization

section LocalJointRealization

open DifferentialGeometry.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

theorem exists_joint_variation_of_linear_fields_on
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (A : (t : ℝ) → P →L[ℝ] TangentSpace I (gamma t))
    {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : IsOpen J)
    (hseg : Icc a b ⊆ J)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) gamma J)
    (hA : ∀ z : P, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨gamma t, A t z⟩ : TangentBundle I M)) J) :
    ∃ f : P × ℝ → M,
      ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) f ∧
      (∀ t ∈ Icc a b, (fun r => f (0, r)) =ᶠ[𝓝 t] gamma) ∧
      (∀ t ∈ Icc a b,
        Filter.EventuallyEq (β := P →L[ℝ] E) (𝓝 t)
          (fun r => (mfderiv 𝓘(ℝ, P) I (fun z => f (z, r)) 0 : P →L[ℝ] E))
          (fun r => (A r : P →L[ℝ] E))) ∧
      (∀ t ∈ Icc a b, A t = 0 → ∀ z, f (z, t) = gamma t) ∧
      ∀ t ∈ Icc a b, ∀ᶠ z in 𝓝 ((0 : P), t),
        A z.2 z.1 ∈ expDomain (I := I) g (gamma z.2) ∧
          f z = expMap (I := I) g (gamma z.2) (A z.2 z.1) := by
  obtain ⟨rho, lo, hi, hlo, hhi, hrho, hrhoId, _hrhoDeriv, hrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset hJ hab hseg
  let gamma' : ℝ → M := gamma ∘ rho
  let A' : (t : ℝ) → P →L[ℝ] TangentSpace I (gamma' t) := fun t => A (rho t)
  have hrho8 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (8 : ℕ) rho :=
    (hrho.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiff
  have hgamma' : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) gamma' :=
    hgamma.comp_contMDiff hrho8 hrange
  have hA' (z : P) : ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨gamma' t, A' t z⟩ : TangentBundle I M)) :=
    (hA z).comp_contMDiff hrho8 hrange
  obtain ⟨f, U, hf, hUopen, hUzero, hfzero, hjet, hfix, hexp⟩ :=
    exists_joint_variation_of_linear_fields g gamma' A' lo hi hgamma' hA'
  have hlohi : lo ≤ hi := (hlo.trans (hab.trans hhi)).le
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo lo hi :=
    ⟨hlo.trans_le ht.1, ht.2.trans_lt hhi⟩
  have hrhoGerm (t : ℝ) (ht : t ∈ Icc a b) : rho =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds (hmem t ht)] with r hr
    exact hrhoId (Ioo_subset_Icc_self hr)
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro t ht
    filter_upwards [hrhoGerm t ht] with r hr
    rw [hfzero]
    change gamma (rho r) = gamma r
    simpa only [id_eq] using congrArg gamma hr
  · intro t ht
    filter_upwards [isOpen_Ioo.mem_nhds (hmem t ht)] with r hr
    have hr' : r ∈ uIcc lo hi := by
      rw [uIcc_of_le hlohi]
      exact Ioo_subset_Icc_self hr
    rw [hjet r hr']
    change (A (rho r) : P →L[ℝ] E) = (A r : P →L[ℝ] E)
    let Amodel : ℝ → P →L[ℝ] E := fun s => A s
    exact congrArg Amodel (show rho r = r from hrhoId (Ioo_subset_Icc_self hr))
  · intro t ht hAt z
    have hrhot : rho t = t := (hrhoGerm t ht).self_of_nhds
    have hA't : A' t = 0 := by
      change A (rho t) = 0
      rw [hrhot]
      exact hAt
    rw [hfix t hA't z]
    change gamma (rho t) = gamma t
    rw [hrhot]
  · intro t ht
    have ht' : t ∈ uIcc lo hi := by
      rw [uIcc_of_le hlohi]
      exact Ioo_subset_Icc_self (hmem t ht)
    have hId := (hrhoGerm t ht).comp_tendsto
      (continuous_snd.continuousAt : ContinuousAt (Prod.snd : P × ℝ → ℝ) (0, t))
    filter_upwards [hUopen.mem_nhds (hUzero t ht'), hId] with z hz hr
    have hh := hexp z hz
    have hrho : rho z.2 = z.2 := hr
    let Pclock : ℝ → Prop := fun r =>
      A r z.1 ∈ expDomain (I := I) g (gamma r) ∧
        f z = expMap (I := I) g (gamma r) (A r z.1)
    have hh' : Pclock (rho z.2) := hh
    exact (congrArg Pclock hrho).mp hh'

end LocalJointRealization

section FiniteJointRealization

open DifferentialGeometry.Geometry.Exponential

universe uM uE uH uP

theorem exists_compatible_joint_variation_of_linear_fields
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : (i : Fin (n + 1)) → SmoothRiemannianMetric I (M i))
    (alpha : (i : Fin (n + 1)) → ℝ → M i)
    (A : (i : Fin (n + 1)) → (t : ℝ) → P →L[ℝ] TangentSpace I (alpha i t))
    (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i < b i)
    (J : Fin (n + 1) → Set ℝ) (hJ : ∀ i, IsOpen (J i))
    (hseg : ∀ i, Icc (a i) (b i) ⊆ J i)
    (halpha : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) (alpha i) (J i))
    (hA : ∀ i z, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨alpha i t, A i t z⟩ : TangentBundle I (M i))) (J i))
    (Phi : (i : Fin n) → M i.castSucc → M i.succ)
    (U : (i : Fin n) → Set (M i.castSucc)) (hUopen : ∀ i, IsOpen (U i))
    (hPhi : ∀ i, ContMDiffOn I I (8 : ℕ) (Phi i) (U i))
    (hsource : ∀ i, alpha i.castSucc (b i.castSucc) ∈ U i)
    (hpoint : ∀ i, Phi i (alpha i.castSucc (b i.castSucc)) = alpha i.succ (a i.succ))
    (hfield : ∀ i,
      (mfderiv I I (Phi i) (alpha i.castSucc (b i.castSucc)) : E →L[ℝ] E).comp
        (A i.castSucc (b i.castSucc)) = A i.succ (a i.succ))
    (hfirst : A 0 (a 0) = 0) :
    ∃ f : (i : Fin (n + 1)) → P × ℝ → M i,
      (∀ i, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) (f i)) ∧
      (∀ i t, t ∈ Icc (a i) (b i) →
        (fun r => f i (0, r)) =ᶠ[𝓝 t] alpha i) ∧
      (∀ i t, t ∈ Icc (a i) (b i) →
        Filter.EventuallyEq (β := P →L[ℝ] E) (𝓝 t)
          (fun r => (mfderiv 𝓘(ℝ, P) I (fun z => f i (z, r)) 0 : P →L[ℝ] E))
          (fun r => (A i r : P →L[ℝ] E))) ∧
      (∀ z, f 0 (z, a 0) = alpha 0 (a 0)) ∧
      (∀ z i, f i.castSucc (z, b i.castSucc) ∈ U i ∧
        Phi i (f i.castSucc (z, b i.castSucc)) = f i.succ (z, a i.succ)) ∧
      (fun z => f (Fin.last n) (z, b (Fin.last n))) =ᶠ[𝓝 (0 : P)]
        (fun z => expMap (I := I) (g (Fin.last n))
          (alpha (Fin.last n) (b (Fin.last n))) (A (Fin.last n) (b (Fin.last n)) z)) := by
  classical
  have hex (i : Fin (n + 1)) := exists_joint_variation_of_linear_fields_on
    (g i) (alpha i) (A i) (hab i) (hJ i) (hseg i) (halpha i) (hA i)
  choose f0 hf0 hcenter hderiv _hfix hexp using hex
  let beta : (i : Fin (n + 1)) → P → M i := fun i z => f0 i (z, b i)
  have hbeta (i : Fin (n + 1)) : ContMDiff 𝓘(ℝ, P) I (8 : ℕ) (beta i) :=
    (hf0 i).comp (contMDiff_id.prodMk contMDiff_const)
  have hbeta0 (i : Fin (n + 1)) : beta i 0 = alpha i (b i) :=
    (hcenter i (b i) ⟨(hab i).le, le_rfl⟩).self_of_nhds
  have hbetav (i : Fin (n + 1)) :
      (mfderiv 𝓘(ℝ, P) I (beta i) 0 : P →L[ℝ] E) = A i (b i) :=
    (hderiv i (b i) ⟨(hab i).le, le_rfl⟩).self_of_nhds
  let Q : Set P := ⋂ i : Fin n, beta i.castSucc ⁻¹' U i
  have hQopen : IsOpen Q := isOpen_iInter_of_finite fun i =>
    (hUopen i).preimage (hbeta i.castSucc).continuous
  have h0Q : (0 : P) ∈ Q := by
    apply mem_iInter.mpr
    intro i
    change beta i.castSucc 0 ∈ U i
    rw [hbeta0]
    exact hsource i
  have hbetaSource (i : Fin n) {z : P} (hz : z ∈ Q) : beta i.castSucc z ∈ U i :=
    mem_iInter.mp hz i
  let betaA : (i : Fin (n + 1)) → P → M i :=
    Fin.cases (motive := fun i => P → M i) (fun _ => alpha 0 (a 0))
      (fun i z => Phi i (beta i.castSucc z))
  have hbetaA (i : Fin (n + 1)) :
      ContMDiffOn 𝓘(ℝ, P) I (8 : ℕ) (betaA i) Q := by
    cases i using Fin.cases with
    | zero => simpa only [betaA, Fin.cases_zero] using
        (contMDiff_const : ContMDiff 𝓘(ℝ, P) I (8 : ℕ)
          (fun _ : P => alpha 0 (a 0))).contMDiffOn
    | succ i =>
      simpa only [betaA, Fin.cases_succ, Function.comp_def] using
        (hPhi i).comp (hbeta i.castSucc).contMDiffOn (fun _ hz => hbetaSource i hz)
  have hbetaA0 (i : Fin (n + 1)) : betaA i 0 = alpha i (a i) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simpa only [betaA, Fin.cases_succ, hbeta0] using hpoint i
  have hbetaAv (i : Fin (n + 1)) :
      (mfderiv 𝓘(ℝ, P) I (betaA i) 0 : P →L[ℝ] E) = A i (a i) := by
    cases i using Fin.cases with
    | zero =>
      simp only [betaA, Fin.cases_zero, mfderiv_const, hfirst]
      rfl
    | succ i =>
      have hchain := mfderiv_comp (I := 𝓘(ℝ, P)) (I' := I) (I'' := I) (0 : P)
        (((hPhi i _ (hbetaSource i h0Q)).contMDiffAt
          ((hUopen i).mem_nhds (hbetaSource i h0Q))).mdifferentiableAt (by norm_num))
        ((hbeta i.castSucc).mdifferentiableAt (by norm_num))
      change (mfderiv 𝓘(ℝ, P) I (betaA i.succ) 0 : P →L[ℝ] E) =
        (mfderiv I I (Phi i) (beta i.castSucc 0)).comp
          (mfderiv 𝓘(ℝ, P) I (beta i.castSucc) 0) at hchain
      rw [hbeta0, hbetav] at hchain
      exact hchain.trans (hfield i)
  have hcorrect (i : Fin (n + 1)) :
      ∃ V : Set P, IsOpen V ∧ (0 : P) ∈ V ∧ V ⊆ Q ∧
        ∃ G : P × ℝ → M i,
          ContMDiffOn 𝓘(ℝ, P × ℝ) I (8 : ℕ) G (V ×ˢ univ) ∧
          (∀ t, G (0, t) = f0 i (0, t)) ∧
          (∀ t, (mfderiv 𝓘(ℝ, P) I (fun z => G (z, t)) 0 : P →L[ℝ] E) =
            mfderiv 𝓘(ℝ, P) I (fun z => f0 i (z, t)) 0) ∧
          (∀ z ∈ V, G (z, a i) = betaA i z) ∧
          (∀ z ∈ V, G (z, b i) = beta i z) := by
    have hfs : ContMDiff 𝓘(ℝ, P × ℝ) I (8 : ℕ) (f0 i) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hf0 i
    apply exists_variation_eq_field_at_parameter_of_deriv_eq (f0 i) hQopen h0Q hfs.contMDiffOn
      (betaA i) (hbetaA i) (a i) (b i) (hab i).ne
    · exact (hbetaA0 i).trans
        (hcenter i (a i) ⟨le_rfl, (hab i).le⟩).self_of_nhds.symm
    · exact (hbetaAv i).trans
        (hderiv i (a i) ⟨le_rfl, (hab i).le⟩).self_of_nhds.symm
  choose V hVopen h0V hVQ G hG hG0 hGv hGa hGb using hcorrect
  let V0 : Set P := ⋂ i, V i
  have hV0open : IsOpen V0 := isOpen_iInter_of_finite hVopen
  have h0V0 : (0 : P) ∈ V0 := mem_iInter.mpr h0V
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hV0open 0 h0V0
  let cut : ContDiffBump (0 : P) :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  let sigma : P → P := cut.radial
  have hsigma : ContDiff ℝ ∞ sigma := cut.radial_contDiff
  have hsigmaRange (z : P) (i : Fin (n + 1)) : sigma z ∈ V i :=
    mem_iInter.mp (hball (cut.radial_mapsTo (mem_univ z))) i
  have hsigmaId : sigma =ᶠ[𝓝 (0 : P)] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : P) cut.rIn_pos] with z hz
    exact cut.radial_eq_self (Metric.ball_subset_closedBall hz)
  have hsigma0 : sigma 0 = 0 := hsigmaId.self_of_nhds
  let f : (i : Fin (n + 1)) → P × ℝ → M i := fun i z => G i (sigma z.1, z.2)
  have hf (i : Fin (n + 1)) :
      ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) (f i) := by
    have hh : ContMDiff 𝓘(ℝ, P × ℝ) I (8 : ℕ) (f i) :=
      (hG i).comp_contMDiff
        (((hsigma.comp contDiff_fst).prodMk contDiff_snd).of_le
          (WithTop.coe_le_coe.mpr le_top)).contMDiff
        (fun z => ⟨hsigmaRange z.1 i, mem_univ _⟩)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hh
    exact hh
  have hfinal0 (i : Fin (n + 1)) (t : ℝ) : f i (0, t) = f0 i (0, t) := by
    change G i (sigma 0, t) = f0 i (0, t)
    rw [hsigma0, hG0]
  have hfinalv (i : Fin (n + 1)) (t : ℝ) :
      (mfderiv 𝓘(ℝ, P) I (fun z => f i (z, t)) 0 : P →L[ℝ] E) =
        mfderiv 𝓘(ℝ, P) I (fun z => f0 i (z, t)) 0 := by
    have heq : (fun z => f i (z, t)) =ᶠ[𝓝 (0 : P)] (fun z => G i (z, t)) := by
      filter_upwards [hsigmaId] with z hz
      change G i (sigma z, t) = G i (z, t)
      rw [hz]
      rfl
    exact heq.mfderiv_eq.trans (hGv i t)
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    filter_upwards [hcenter i t ht] with r hr
    exact (hfinal0 i r).trans hr
  · intro i t ht
    filter_upwards [hderiv i t ht] with r hr
    exact (hfinalv i r).trans hr
  · intro z
    exact hGa 0 (sigma z) (hsigmaRange z 0)
  · intro z i
    have hzQ : sigma z ∈ Q := hVQ i.castSucc (hsigmaRange z i.castSucc)
    change G i.castSucc (sigma z, b i.castSucc) ∈ U i ∧
      Phi i (G i.castSucc (sigma z, b i.castSucc)) = G i.succ (sigma z, a i.succ)
    rw [hGb i.castSucc (sigma z) (hsigmaRange z i.castSucc),
      hGa i.succ (sigma z) (hsigmaRange z i.succ)]
    exact ⟨hbetaSource i hzQ, rfl⟩
  · have hpair : Tendsto (fun z : P => (z, b (Fin.last n)))
        (𝓝 0) (𝓝 (0, b (Fin.last n))) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have he := hpair.eventually
      (hexp (Fin.last n) (b (Fin.last n)) ⟨(hab (Fin.last n)).le, le_rfl⟩)
    filter_upwards [hsigmaId, he] with z hz hez
    change G (Fin.last n) (sigma z, b (Fin.last n)) = _
    rw [hGb (Fin.last n) (sigma z) (hsigmaRange z (Fin.last n))]
    change f0 (Fin.last n) (sigma z, b (Fin.last n)) = _
    rw [hz]
    exact hez.2

end FiniteJointRealization

end DifferentialGeometry.Geometry.Comparison.Variation.Field

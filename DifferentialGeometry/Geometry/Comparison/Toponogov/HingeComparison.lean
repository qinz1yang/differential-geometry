/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngleOrder
public import DifferentialGeometry.Geometry.Comparison.Toponogov.SquaredDistanceDefectConvexity
public import DifferentialGeometry.Geometry.Metric.TangentAngle

open DifferentialGeometry.Geometry.Comparison.HopfRinow

@[expose] public section
section
open _root_.Manifold

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Toponogov

theorem comparisonAngle_le_of_hinge_sq
    {a b c θ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hreverse : |a - b| ≤ c) (htriangle : c ≤ a + b)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hhinge : c ^ 2 ≤
      a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ) :
    comparisonAngle a b c ≤ θ := by
  exact (comparisonAngle_le_iff_sq_le_cos ha hb hreverse htriangle
    hθ.1 hθ.2).2 hhinge

theorem metricComparisonAngle_le_of_hinge_sq
    {X : Type*} [MetricSpace X] {x o y : X} {θ : ℝ}
    (hxo : x ≠ o) (hyo : y ≠ o)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hhinge : dist x y ^ 2 ≤
      dist o x ^ 2 + dist o y ^ 2 -
        2 * dist o x * dist o y * Real.cos θ) :
    metricComparisonAngle x o y ≤ θ := by
  have hx : 0 < dist o x := dist_pos.mpr hxo.symm
  have hy : 0 < dist o y := dist_pos.mpr hyo.symm
  have hside := Geometry.Comparison.Toponogov.metricComparisonAngle_sideInequalities x o y
  exact comparisonAngle_le_of_hinge_sq hx hy hside.1 hside.2 hθ hhinge

theorem equalArm_le_two_mul_sin_half_of_sq_le
    {a c θ : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hhinge : c ^ 2 ≤ 2 * a ^ 2 * (1 - Real.cos θ)) :
    c ≤ 2 * a * Real.sin (θ / 2) := by
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hθ.1 zero_le_two)
      ((div_le_iff₀ two_pos).mpr
        (le_trans hθ.2 (le_mul_of_one_le_right Real.pi_pos.le one_le_two)))
  have hrhs : 0 ≤ 2 * a * Real.sin (θ / 2) :=
    mul_nonneg (mul_nonneg zero_le_two ha) hsin
  have hhalf : 2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [h]
    ring
  exact (sq_le_sq₀ hc hrhs).mp (hhinge.trans (le_of_eq (by rw [← hhalf]; ring)))

section TangentAngle

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem comparisonAngle_le_tangentAngle_of_unit_hinge
    (g : SmoothRiemannianMetric I M) {x : M}
    {v w : TangentSpace I x}
    (hv : IsUnitTangent g v) (hw : IsUnitTangent g w)
    {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hreverse : |a - b| ≤ c) (htriangle : c ≤ a + b)
    (hhinge : c ^ 2 ≤
      a ^ 2 + b ^ 2 - 2 * a * b * g.inner x v w) :
    comparisonAngle a b c ≤ tangentAngle g v w := by
  exact comparisonAngle_le_of_hinge_sq ha hb hreverse htriangle
    (tangentAngle_mem_Icc g v w)
    (by rw [cos_tangentAngle_of_unit g hv hw]; exact hhinge)

theorem equalArm_le_two_mul_sin_half_tangentAngle_of_unit
    (g : SmoothRiemannianMetric I M) {x : M}
    {v w : TangentSpace I x}
    (hv : IsUnitTangent g v) (hw : IsUnitTangent g w)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hhinge : c ^ 2 ≤ 2 * a ^ 2 * (1 - g.inner x v w)) :
    c ≤ 2 * a * Real.sin (tangentAngle g v w / 2) := by
  exact equalArm_le_two_mul_sin_half_of_sq_le ha hc
    (tangentAngle_mem_Icc g v w)
    (by rw [cos_tangentAngle_of_unit g hv hw]; exact hhinge)

end TangentAngle

section Regression

end Regression

end DifferentialGeometry.Toponogov
end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Toponogov

open DifferentialGeometry
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.HopfRinow
open DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem isGeodesicAt_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) {gamma : ℝ → M} {t : ℝ}
    (h : IsGeodesicAt (I := I) g gamma t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t := by
  obtain ⟨alpha, f, hproj, _halpha, hf⟩ := h
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent f t :=
    hf.hasMFDerivAt.mdifferentiableAt
  have hpd : MDifferentiableAt I.tangent I
      (Bundle.TotalSpace.proj : TangentBundle I M → M) (f t) :=
    (Bundle.contMDiffAt_proj (E := (TangentSpace I : M → Type _))
      (n := 1)).mdifferentiableAt (by norm_num)
  have hcomp := hpd.comp t hfd
  have heq : (fun s : ℝ ↦ (f s).proj) = gamma := funext hproj
  rw [← heq]
  simpa only [Function.comp_def] using hcomp

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem UnitSpeedGeodesicOn.mdifferentiableAt
    (g : SmoothRiemannianMetric I M) {gamma : ℝ → M} {J : Set ℝ}
    (hgamma : UnitSpeedGeodesicOn (I := I) g gamma J)
    {t : ℝ} (ht : t ∈ J) : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t := by
  let shifted : ℝ → M := fun s ↦ gamma (t + s)
  have hshifted : MDifferentiableAt 𝓘(ℝ, ℝ) I shifted 0 :=
    isGeodesicAt_mdifferentiableAt (I := I) g (hgamma.geodesicAt_shift t ht)
  let phi : ℝ → ℝ := (fun _ : ℝ ↦ -t) + id
  have haffDeriv : HasDerivAt phi 1 t := by
    simpa only [phi, zero_add] using
      (hasDerivAt_const (x := t) (-t)).add (hasDerivAt_id t)
  have haff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      phi t :=
    haffDeriv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hshifted' : MDifferentiableAt 𝓘(ℝ, ℝ) I shifted (phi t) := by
    simpa only [phi, Pi.add_apply, id_eq, neg_add_cancel] using hshifted
  have hcomp := hshifted'.comp t haff
  have heq : shifted ∘ phi = gamma := by
    funext s
    simp only [shifted, phi, Function.comp_apply, Pi.add_apply, id_eq]
    congr 1
    ring
  rw [heq] at hcomp
  exact hcomp

omit [NeZero (Module.finrank ℝ E)] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem UnitSpeedGeodesicOn.isGeodesicOn
    (g : SmoothRiemannianMetric I M) {gamma : ℝ → M} {J : Set ℝ}
    (hgamma : UnitSpeedGeodesicOn (I := I) g gamma J) :
    IsGeodesicOn (I := I) g gamma J := by
  intro t ht
  have hshift :=
    (hgamma.geodesicAt_shift t ht).hasGeodesicEquationAt g
  have hshift' : HasGeodesicEquationAt (I := I) g
      (fun s : ℝ ↦ gamma (t + s)) (1 * t + -t) := by
    simpa only [one_mul, add_neg_cancel] using hshift
  have hback := hasGeodesicEquationAt_comp_affine (I := I)
    (c := (1 : ℝ)) (d := -t) (t := t) hshift'
  have heq : (fun s : ℝ ↦ gamma (t + (1 * s + -t))) =ᶠ[nhds t] gamma :=
    Filter.Eventually.of_forall (fun s ↦ by
      ring_nf)
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
    heq.symm.self_of_nhds heq.symm hback

private structure SmoothArmRepresentative
    (g : SmoothRiemannianMetric I M) (sigma : ℝ → M) (a : ℝ) where
  curve : ℝ → M
  smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ curve
  agrees : Set.EqOn curve sigma (Icc 0 a)
  geodesicOn : IsGeodesicOn (I := I) g curve (Icc 0 a)

omit [T2Space (TangentBundle I M)] [BoundarylessManifold I M] in
private theorem exists_smoothArmRepresentative
    (g : SmoothRiemannianMetric I M) {sigma : ℝ → M} {a : ℝ}
    (ha : 0 < a)
    (hsigma : UnitSpeedGeodesicOn (I := I) g sigma (Icc 0 a)) :
    Nonempty (SmoothArmRepresentative (I := I) g sigma a) := by
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 sigma (Ioo 0 a) := by
    have h := hsigma.smoothOn_interior.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    simpa [interior_Icc, ha.ne'] using h
  have hgeo : IsGeodesicOn (I := I) g sigma (Ioo 0 a) :=
    (hsigma.isGeodesicOn g).mono Ioo_subset_Icc_self
  let sigmaRev : ℝ → M := fun t ↦ sigma (-t)
  have hrevSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 sigmaRev (Ioo (-a) 0) := by
    exact hsmooth.comp contDiff_neg.contMDiff.contMDiffOn (by
      intro t ht
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
  have hrevUnit : ∀ t ∈ Ioo (-a) 0,
      g.inner (sigmaRev t) (mfderiv 𝓘(ℝ, ℝ) I sigmaRev t 1)
        (mfderiv 𝓘(ℝ, ℝ) I sigmaRev t 1) = 1 := by
    intro t ht
    apply unitSpeed_comp_neg g hsmooth
      (fun s hs ↦ hsigma.unitSpeed s ⟨hs.1.le, hs.2.le⟩)
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hrevGeo : IsGeodesicOn (I := I) g sigmaRev (Ioo (-a) 0) := by
    have h := isGeodesicOn_comp_neg (I := I) hgeo
    exact h.mono (by
      intro t ht
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
  have hrevContClosed : ContinuousOn sigmaRev (Icc (-a) 0) := by
    exact hsigma.continuousOn.comp continuous_neg.continuousOn (by
      intro t ht
      constructor <;> linarith only [ht.1, ht.2])
  have hrevLim : Tendsto sigmaRev (nhdsWithin 0 (Iio 0)) (nhds (sigmaRev 0)) := by
    have hc := hrevContClosed 0 ⟨by linarith only [ha], le_rfl⟩
    apply hc.mono_left
    intro s hs
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs ⊢
    obtain ⟨u, hu, hus⟩ := hs
    refine ⟨u ∩ Ioi (-a), inter_mem hu (Ioi_mem_nhds (by linarith only [ha])), ?_⟩
    intro t ht
    exact hus ⟨ht.1.1, ⟨ht.1.2.le, ht.2.le⟩⟩
  have hleftEndpoint : hasGeodesicExtension (I := I) g sigmaRev 0 :=
    hasEndpointContinuation_of_unitSpeed g (sigmaRev 0) (by linarith only [ha])
      hrevSmooth hrevUnit hrevGeo hrevLim
  obtain ⟨sigmaRevExt, bLeft, hbLeft, hrevExtGeo, hrevExtCont,
      hrevExtAgree⟩ :=
    isGeodesicOn_Ioo_extend (I := I) g (by linarith only [ha] : -a < (0 : ℝ))
      hrevGeo hrevSmooth.continuousOn hleftEndpoint
  let sigmaLeft : ℝ → M := fun t ↦ sigmaRevExt (-t)
  have hleftGeo : IsGeodesicOn (I := I) g sigmaLeft (Ioo (-bLeft) a) := by
    have h := isGeodesicOn_comp_neg (I := I) hrevExtGeo
    exact h.mono (by
      intro t ht
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
  have hleftCont : ContinuousOn sigmaLeft (Ioo (-bLeft) a) := by
    exact hrevExtCont.comp continuous_neg.continuousOn (by
      intro t ht
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
  have hleftAgree : Set.EqOn sigmaLeft sigma (Ioo 0 a) := by
    intro t ht
    have hagree := hrevExtAgree (-t) (by linarith only [ht.1])
    simpa only [sigmaLeft, sigmaRev, neg_neg] using hagree
  have hrightLim : Tendsto sigma (nhdsWithin a (Iio a)) (nhds (sigma a)) := by
    have hc := hsigma.continuousOn a ⟨ha.le, le_rfl⟩
    apply hc.mono_left
    intro s hs
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs ⊢
    obtain ⟨u, hu, hus⟩ := hs
    refine ⟨u ∩ Ioi 0, inter_mem hu (Ioi_mem_nhds ha), ?_⟩
    intro t ht
    exact hus ⟨ht.1.1, ⟨ht.1.2.le, ht.2.le⟩⟩
  have hrightEndpoint : hasGeodesicExtension (I := I) g sigma a :=
    hasEndpointContinuation_of_unitSpeed g (sigma a) ha hsmooth
      (fun t ht ↦ hsigma.unitSpeed t ⟨ht.1.le, ht.2.le⟩)
      hgeo hrightLim
  have hleftEventually :
      sigmaLeft =ᶠ[nhdsWithin a (Iio a)] sigma := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact hleftAgree ht
  have hrightForLeft : hasGeodesicExtension (I := I) g sigmaLeft a :=
    hasEndpointContinuation_congr_left g hrightEndpoint hleftEventually
  obtain ⟨sigmaFinal, bRight, hbRight, hfinalGeo, hfinalCont,
      hfinalAgreeLeft⟩ :=
    isGeodesicOn_Ioo_extend (I := I) g (by linarith only [hbLeft, ha] : -bLeft < a)
      hleftGeo hleftCont hrightForLeft
  have hfinalAgreeOpen : Set.EqOn sigmaFinal sigma (Ioo 0 a) := by
    intro t ht
    exact (hfinalAgreeLeft t ht.2).trans (hleftAgree ht)
  have hIccSubset : Icc (0 : ℝ) a ⊆ Ioo (-bLeft) bRight := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2, hbLeft, hbRight]
  have hfinalAgreeClosed : Set.EqOn sigmaFinal sigma (Icc 0 a) := by
    apply hfinalAgreeOpen.of_subset_closure
      (hfinalCont.mono hIccSubset) hsigma.continuousOn
      (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    calc
      Icc (0 : ℝ) a = closure (Ioo 0 a) := (closure_Ioo ha.ne).symm
      _ ⊆ closure (Ioo 0 a) := subset_rfl
  have hfinalSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ sigmaFinal
      (Ioo (-bLeft) bRight) :=
    Geodesic.Chart.isGeodesicOn_contMDiffOn_infty (I := I) g isOpen_Ioo hfinalGeo hfinalCont
  let margin : ℝ := min bLeft (bRight - a)
  have hmargin : 0 < margin := lt_min hbLeft (sub_pos.mpr hbRight)
  let A : ℝ := -margin / 2
  let D : ℝ := a + margin / 2
  let epsilon : ℝ := margin / 4
  have hAD : A < D := by
    dsimp only [A, D]
    linarith only [ha, hmargin]
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    linarith only [hmargin]
  obtain ⟨rho, hrhoSmooth, hrhoId, _hrhoDeriv, hrhoRange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp A D epsilon hAD hepsilon
  have hrhoRange' : ∀ t : ℝ, rho t ∈ Ioo (-bLeft) bRight := by
    intro t
    have ht := hrhoRange t
    dsimp only [A, D, epsilon, margin] at ht
    constructor
    · linarith only [ht.1, hmargin, min_le_left bLeft (bRight - a)]
    · linarith only [ht.2, hmargin, min_le_right bLeft (bRight - a)]
  let gamma : ℝ → M := sigmaFinal ∘ rho
  have hgammaSmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    hfinalSmooth.comp_contMDiff hrhoSmooth.contMDiff hrhoRange'
  have hgammaAgree : Set.EqOn gamma sigma (Icc 0 a) := by
    intro t ht
    have htAD : t ∈ Icc A D := by
      dsimp only [A, D]
      constructor <;> linarith only [ht.1, ht.2, hmargin]
    change sigmaFinal (rho t) = sigma t
    rw [hrhoId t htAD]
    exact hfinalAgreeClosed ht
  have hgammaGeo : IsGeodesicOn (I := I) g gamma (Icc 0 a) := by
    intro t ht
    have htAD : t ∈ Ioo A D := by
      dsimp only [A, D]
      constructor <;> linarith only [ht.1, ht.2, hmargin]
    have heq : gamma =ᶠ[nhds t] sigmaFinal := by
      filter_upwards [isOpen_Ioo.mem_nhds htAD] with s hs
      change sigmaFinal (rho s) = sigmaFinal s
      rw [hrhoId s ⟨hs.1.le, hs.2.le⟩]
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
      heq.self_of_nhds heq (hfinalGeo t (hIccSubset ht))
  exact ⟨⟨gamma, hgammaSmooth, hgammaAgree, hgammaGeo⟩⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem mfderiv_eq_of_eqOn_Icc
    {f gamma : ℝ → M} {a t : ℝ} (ha : 0 < a)
    (heq : Set.EqOn f gamma (Icc 0 a))
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f t)
    (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t)
    (ht : t ∈ Icc (0 : ℝ) a) :
    mfderiv 𝓘(ℝ, ℝ) I f t = mfderiv 𝓘(ℝ, ℝ) I gamma t := by
  have hu := (uniqueDiffOn_Icc ha t ht).uniqueMDiffWithinAt
  rw [← mfderivWithin_eq_mfderiv hu hf,
    ← mfderivWithin_eq_mfderiv hu hgamma]
  exact mfderivWithin_congr_of_mem heq ht

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem SmoothArmRepresentative.unitSpeed
    (g : SmoothRiemannianMetric I M) {sigma : ℝ → M} {a t : ℝ}
    (r : SmoothArmRepresentative (I := I) g sigma a) (ha : 0 < a)
    (hsigma : UnitSpeedGeodesicOn (I := I) g sigma (Icc 0 a))
    (ht : t ∈ Icc (0 : ℝ) a) :
    g.inner (r.curve t) (mfderiv 𝓘(ℝ, ℝ) I r.curve t 1)
      (mfderiv 𝓘(ℝ, ℝ) I r.curve t 1) = 1 := by
  have hderiv := mfderiv_eq_of_eqOn_Icc (I := I) ha r.agrees
    (r.smooth.mdifferentiableAt (by norm_num))
    (hsigma.mdifferentiableAt g ht) ht
  rw [r.agrees ht, hderiv]
  exact hsigma.unitSpeed t ht

omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem mfderiv_comp_reverse_apply_one
    {gamma : ℝ → M} {L t : ℝ}
    (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma (L - t)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ gamma (L - s)) t (1 : ℝ) =
      -(mfderiv 𝓘(ℝ, ℝ) I gamma (L - t) (1 : ℝ)) := by
  have haff : HasDerivAt (fun s : ℝ ↦ L - s) (-1) t :=
    (hasDerivAt_id t).const_sub L
  have hcomp := hgamma.hasMFDerivAt.comp t haff.hasFDerivAt.hasMFDerivAt
  have happly := congrArg (fun D ↦ D (1 : ℝ)) hcomp.mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ gamma (L - s)) t (1 : ℝ) =
    mfderiv 𝓘(ℝ, ℝ) I gamma (L - t)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)) 1) at happly
  rw [happly]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) I gamma (L - t)) (1 : ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
theorem riemannianEDistOf_ne_top_of_distance_pos
    (g : SmoothRiemannianMetric I M) {x y : M}
    (h : 0 < riemannianDistance (I := I) g x y) :
    riemannianEDistOf (I := I) g x y ≠ ⊤ := by
  intro htop
  unfold riemannianDistance at h
  rw [htop] at h
  norm_num at h

omit [T2Space (TangentBundle I M)] in
theorem hingeComparison_of_realizedConnectors
    (g : SmoothRiemannianMetric I M)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {o : M} (sigma tau : ℝ → M)
    (hsigma : UnitSpeedGeodesicOn (I := I) g sigma (Icc 0 a))
    (htau : UnitSpeedGeodesicOn (I := I) g tau (Icc 0 b))
    (hsigma0 : sigma 0 = o) (htau0 : tau 0 = o)
    (hfirst : riemannianDistance (I := I) g o (sigma a) = a)
    (hconnectors : RealizedConnectors (I := I) g (sigma a) tau (Icc 0 b)) :
    riemannianDistance (I := I) g (sigma a) (tau b) ^ 2 ≤
      a ^ 2 + b ^ 2 -
        2 * a * b * Real.cos
          (tangentAngle g
            (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ))) := by
  let F := squaredRiemannianDistanceDefect (I := I) g (sigma a) tau
  have hconvex : ConvexOn ℝ (Icc 0 b) F :=
    squaredDistanceDefect_convexOn_of_realizedConnectors
      (I := I) g hsec (sigma a) tau (Icc 0 b)
        (convex_Icc (0 : ℝ) b) htau hconnectors
  let rep := Classical.choice
    (exists_smoothArmRepresentative (I := I) g ha hsigma)
  let gamma : ℝ → M := fun s ↦ rep.curve (a - s)
  have hgammaSmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma := by
    exact rep.smooth.comp
      (contDiff_const.sub contDiff_id).contMDiff
  have hgammaGeo : IsGeodesicOn (I := I) g gamma (Icc 0 a) := by
    have h := isGeodesicOn_comp_affine (I := I)
      (c := (-1 : ℝ)) (d := a) rep.geodesicOn
    have h' := h.mono (by
      intro (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a)
      change -1 * t + a ∈ Icc (0 : ℝ) a
      simp only [neg_one_mul, neg_add_eq_sub]
      exact ⟨sub_nonneg.mpr ht.2, sub_le_self a ht.1⟩)
    intro t ht
    have heqt : gamma =ᶠ[nhds t]
        (fun s : ℝ ↦ rep.curve (-1 * s + a)) :=
      Filter.Eventually.of_forall (fun s ↦ by
        change rep.curve (a - s) = rep.curve (-1 * s + a)
        congr 1
        ring)
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
      heqt.self_of_nhds heqt (h' t ht)
  have hgammaUnit : ∀ t ∈ Icc (0 : ℝ) a,
      g.inner (gamma t) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) = 1 := by
    intro t ht
    have htime : a - t ∈ Icc (0 : ℝ) a := by
      exact ⟨sub_nonneg.mpr ht.2, sub_le_self a ht.1⟩
    have hderiv := mfderiv_comp_reverse_apply_one (I := I)
      (gamma := rep.curve) (L := a) (t := t)
      (rep.smooth.mdifferentiableAt (by norm_num))
    dsimp only [gamma]
    calc
      g.inner (rep.curve (a - t))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ rep.curve (a - s)) t 1)
          (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ rep.curve (a - s)) t 1) =
        g.inner (rep.curve (a - t))
          (-(mfderiv 𝓘(ℝ, ℝ) I rep.curve (a - t) 1))
          (-(mfderiv 𝓘(ℝ, ℝ) I rep.curve (a - t) 1)) := by
            exact congrArg₂
              (fun u v ↦ g.inner (rep.curve (a - t)) u v) hderiv hderiv
      _ = 1 := by
        simpa only [map_neg, neg_apply, neg_neg] using
          rep.unitSpeed g ha hsigma htime
  have hgamma0 : gamma 0 = sigma a := by
    dsimp only [gamma]
    simpa only [sub_zero] using rep.agrees ⟨ha.le, le_rfl⟩
  have hgammaa : gamma a = tau 0 := by
    dsimp only [gamma]
    rw [sub_self, rep.agrees ⟨le_rfl, ha.le⟩, hsigma0, htau0]
  have hdist : riemannianDistance (I := I) g (sigma a) (tau 0) = a := by
    rw [htau0, riemannianDistance_comm (I := I), hfirst]
  let w : TangentSpace I (gamma a) :=
    (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ) : E)
  have hw : g.inner (gamma a) w w = 1 := by
    rw [hgammaa]
    exact htau.unitSpeed 0 ⟨le_rfl, hb.le⟩
  have htauVel :
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ tau (0 + s)) 0 (1 : ℝ) : E) = w := by
    have heq : (fun s : ℝ ↦ tau (0 + s)) = tau := by
      funext s
      rw [zero_add]
    rw [heq]
    rfl
  obtain ⟨S, hSderiv, _hC2⟩ :=
    exists_squaredDistanceLowerSupport_of_positive
      (I := I) g hsec (sigma a) tau gamma Set.univ 0 a
      (by simp) ha hgammaSmooth hgammaGeo hgammaUnit hgamma0 hgammaa
      hdist w hw (htau.geodesicAt_shift 0 ⟨le_rfl, hb.le⟩) htauVel
  have hrepDeriv0 :
      mfderiv 𝓘(ℝ, ℝ) I rep.curve 0 =
        mfderiv 𝓘(ℝ, ℝ) I sigma 0 :=
    mfderiv_eq_of_eqOn_Icc (I := I) ha rep.agrees
      (rep.smooth.mdifferentiableAt (by norm_num))
      (hsigma.mdifferentiableAt g ⟨le_rfl, ha.le⟩) ⟨le_rfl, ha.le⟩
  have hgammaDerivA :
      mfderiv 𝓘(ℝ, ℝ) I gamma a (1 : ℝ) =
        -(mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ)) := by
    rw [mfderiv_comp_reverse_apply_one (I := I)
      (rep.smooth.mdifferentiableAt (by norm_num)), sub_self, hrepDeriv0]
    rfl
  have hvSigma : IsUnitTangent g
      (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ)) := by
    unfold IsUnitTangent
    exact hsigma.unitSpeed 0 ⟨le_rfl, ha.le⟩
  have hvTau : IsUnitTangent g
      (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)) := by
    unfold IsUnitTangent
    exact htau.unitSpeed 0 ⟨le_rfl, hb.le⟩
  have hvTauAtSigma : IsUnitTangent (x := sigma 0) g
      (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)) := by
    unfold IsUnitTangent at hvTau ⊢
    rw [hsigma0, ← htau0]
    exact hvTau
  have hSderiv' :
      S.supportDeriv 0 =
        2 * a * g.inner (sigma 0)
          (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)) := by
    calc
      S.supportDeriv 0 =
          2 * 0 - 2 * a * g.inner (gamma a)
            (mfderiv 𝓘(ℝ, ℝ) I gamma a (1 : ℝ)) w := hSderiv
      _ = 2 * a * g.inner (sigma 0)
          (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)) := by
        have hbase : gamma a = sigma 0 := hgammaa.trans (htau0.trans hsigma0.symm)
        rw [hgammaDerivA, hbase]
        dsimp only [w]
        have hinnerNeg (x : M) (u v : TangentSpace I x) :
            g.inner x (-u) v = -g.inner x u v := by
          calc
            g.inner x (-u) v = g.inner x v (-u) := g.symm x (-u) v
            _ = -g.inner x v u := map_neg (g.inner x v) u
            _ = -g.inner x u v := congrArg Neg.neg (g.symm x v u)
        rw [hinnerNeg (sigma 0)
          (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ))]
        ring
  obtain ⟨delta, hdelta, hdeltaSub⟩ :=
    Metric.mem_nhds_iff.mp S.domain_mem_nhds
  let epsilon : ℝ := min delta b / 2
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    exact half_pos (lt_min hdelta hb)
  have hepsilonB : epsilon ≤ b := by
    dsimp only [epsilon]
    linarith only [min_le_right delta b, hb]
  have hsupport : ∀ r ∈ Ico (0 : ℝ) epsilon, S.support r ≤ F r := by
    intro r hr
    apply S.support_le r
    apply hdeltaSub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    have hepsDelta : epsilon < delta := by
      dsimp only [epsilon]
      linarith only [min_le_left delta b, hdelta]
    exact hr.2.trans hepsDelta
  have hzeroDomain : 0 ∈ S.domain := mem_of_mem_nhds S.domain_mem_nhds
  have hendpoint := convex_endpoint_ge_of_lower_support hb hepsilon hepsilonB
    hconvex hsupport S.support_eq
      (S.hasDerivAt_support 0 hzeroDomain).hasDerivWithinAt
  rw [hSderiv'] at hendpoint
  have hcos := cos_tangentAngle_of_unit g hvSigma hvTauAtSigma
  change
    riemannianDistance (I := I) g (sigma a) (tau b) ^ 2 ≤
      a ^ 2 + b ^ 2 -
        2 * a * b * Real.cos
          (tangentAngle g
            (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)))
  unfold F squaredRiemannianDistanceDefect at hendpoint
  rw [htau0, riemannianDistance_comm (I := I), hfirst] at hendpoint
  rw [hcos]
  have endpointAlgebra (d A B c : ℝ)
      (h : 0 ^ 2 - A ^ 2 + B * (2 * A * c) ≤ B ^ 2 - d ^ 2) :
      d ^ 2 ≤ A ^ 2 + B ^ 2 - 2 * A * B * c := by
    nlinarith only [h]
  exact endpointAlgebra
    (riemannianDistance (I := I) g (sigma a) (tau b)) a b
    (g.inner (sigma 0)
      (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ))) hendpoint

theorem hingeComparison_of_complete
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {o : M} (sigma tau : ℝ → M)
    (hsigma : UnitSpeedGeodesicOn (I := I) g sigma (Icc 0 a))
    (htau : UnitSpeedGeodesicOn (I := I) g tau (Icc 0 b))
    (hsigma0 : sigma 0 = o) (htau0 : tau 0 = o)
    (hfirst : riemannianDistance (I := I) g o (sigma a) = a) :
    riemannianDistance (I := I) g (sigma a) (tau b) ^ 2 ≤
      a ^ 2 + b ^ 2 -
        2 * a * b * Real.cos
          (tangentAngle g
            (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ))) := by
  exact hingeComparison_of_realizedConnectors
    (I := I) g hsec ha hb sigma tau hsigma htau hsigma0 htau0 hfirst
      (realizedConnectors_of_complete
        (I := I) g hcomplete (sigma a) tau (Icc 0 b))

theorem equalArmEndpointEstimate_of_complete
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    {a : ℝ} (ha : 0 < a)
    {o : M} (sigma tau : ℝ → M)
    (hsigma : UnitSpeedGeodesicOn (I := I) g sigma (Icc 0 a))
    (htau : UnitSpeedGeodesicOn (I := I) g tau (Icc 0 a))
    (hsigma0 : sigma 0 = o) (htau0 : tau 0 = o)
    (hfirst : riemannianDistance (I := I) g o (sigma a) = a) :
    riemannianDistance (I := I) g (sigma a) (tau a) ≤
      2 * a * Real.sin
        (tangentAngle g
          (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)) / 2) := by
  let theta : ℝ :=
    tangentAngle g
      (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ))
  have hhinge := hingeComparison_of_complete
    (I := I) g hcomplete hsec ha ha sigma tau hsigma htau
      hsigma0 htau0 hfirst
  apply equalArm_le_two_mul_sin_half_of_sq_le ha.le
    (ENNReal.toReal_nonneg) (tangentAngle_mem_Icc g _ _)
  change riemannianDistance (I := I) g (sigma a) (tau a) ^ 2 ≤
    2 * a ^ 2 * (1 - Real.cos theta)
  change riemannianDistance (I := I) g (sigma a) (tau a) ^ 2 ≤
    a ^ 2 + a ^ 2 - 2 * a * a * Real.cos theta at hhinge
  calc
    riemannianDistance (I := I) g (sigma a) (tau a) ^ 2 ≤
        a ^ 2 + a ^ 2 - 2 * a * a * Real.cos theta := hhinge
    _ = 2 * a ^ 2 * (1 - Real.cos theta) := by ring

omit [T2Space (TangentBundle I M)] in
theorem riemannianComparisonAngle_le_tangentAngle_of_realizedConnectors
    (g : SmoothRiemannianMetric I M)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    {x o y : M} (hxo : x ≠ o) (hyo : y ≠ o)
    (sigma tau : ℝ → M)
    (hsigma : UnitSpeedGeodesicOn (I := I) g sigma
      (Icc 0 (riemannianDistance (I := I) g o x)))
    (htau : UnitSpeedGeodesicOn (I := I) g tau
      (Icc 0 (riemannianDistance (I := I) g o y)))
    (hsigma0 : sigma 0 = o)
    (hsigmaEnd :
      sigma (riemannianDistance (I := I) g o x) = x)
    (htau0 : tau 0 = o)
    (htauEnd :
      tau (riemannianDistance (I := I) g o y) = y)
    (hconnectors : RealizedConnectors (I := I) g x tau
      (Icc 0 (riemannianDistance (I := I) g o y))) :
    riemannianComparisonAngle (I := I) g x o y ≤
      tangentAngle g
        (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)) := by
  let a := riemannianDistance (I := I) g o x
  let b := riemannianDistance (I := I) g o y
  change UnitSpeedGeodesicOn (I := I) g sigma (Icc 0 a) at hsigma
  change UnitSpeedGeodesicOn (I := I) g tau (Icc 0 b) at htau
  change sigma a = x at hsigmaEnd
  change tau b = y at htauEnd
  change RealizedConnectors (I := I) g x tau (Icc 0 b) at hconnectors
  have haNonneg : 0 ≤ a := ENNReal.toReal_nonneg
  have hbNonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have ha : 0 < a := by
    rcases haNonneg.eq_or_lt with hzero | hpos
    · exfalso
      apply hxo
      rw [← hsigmaEnd]
      rw [← hzero, hsigma0]
    · exact hpos
  have hb : 0 < b := by
    rcases hbNonneg.eq_or_lt with hzero | hpos
    · exfalso
      apply hyo
      rw [← htauEnd]
      rw [← hzero, htau0]
    · exact hpos
  have hhinge := hingeComparison_of_realizedConnectors
    (I := I) g hsec ha hb sigma tau hsigma htau hsigma0 htau0
      (by
        rw [hsigmaEnd])
      (by
        rw [hsigmaEnd]
        exact hconnectors)
  have hhinge' :
      riemannianDistance (I := I) g x y ^ 2 ≤
        a ^ 2 + b ^ 2 -
          2 * a * b * Real.cos
            (tangentAngle g
              (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ))) := by
    rw [hsigmaEnd, htauEnd] at hhinge
    exact hhinge
  have hoxFinite : riemannianEDistOf (I := I) g o x ≠ ⊤ :=
    riemannianEDistOf_ne_top_of_distance_pos (I := I) g ha
  have hoyFinite : riemannianEDistOf (I := I) g o y ≠ ⊤ :=
    riemannianEDistOf_ne_top_of_distance_pos (I := I) g hb
  have hxyFinite : riemannianEDistOf (I := I) g x y ≠ ⊤ := by
    obtain ⟨c⟩ := hconnectors b ⟨hb.le, le_rfl⟩
    rw [htauEnd] at c
    rw [c.realizes]
    exact ENNReal.ofReal_ne_top
  have hsides :=
    riemannianComparisonAngle_sideInequalities
      (I := I) g x o y hoxFinite hoyFinite hxyFinite
  unfold riemannianComparisonAngle
  exact comparisonAngle_le_of_hinge_sq ha hb hsides.1 hsides.2
    (tangentAngle_mem_Icc g _ _) hhinge'

theorem riemannianComparisonAngle_le_tangentAngle_of_complete
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    {x o y : M} (hxo : x ≠ o) (hyo : y ≠ o)
    (sigma tau : ℝ → M)
    (hsigma : UnitSpeedGeodesicOn (I := I) g sigma
      (Icc 0 (riemannianDistance (I := I) g o x)))
    (htau : UnitSpeedGeodesicOn (I := I) g tau
      (Icc 0 (riemannianDistance (I := I) g o y)))
    (hsigma0 : sigma 0 = o)
    (hsigmaEnd :
      sigma (riemannianDistance (I := I) g o x) = x)
    (htau0 : tau 0 = o)
    (htauEnd :
      tau (riemannianDistance (I := I) g o y) = y) :
    riemannianComparisonAngle (I := I) g x o y ≤
      tangentAngle g
        (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I tau 0 (1 : ℝ)) := by
  exact riemannianComparisonAngle_le_tangentAngle_of_realizedConnectors
    (I := I) g hsec hxo hyo sigma tau hsigma htau
      hsigma0 hsigmaEnd htau0 htauEnd
      (realizedConnectors_of_complete
        (I := I) g hcomplete x tau
          (Icc 0 (riemannianDistance (I := I) g o y)))

end DifferentialGeometry.Toponogov

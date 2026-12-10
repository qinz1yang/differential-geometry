module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Approximation.Density
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.C1Representative
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.StrongConvergence
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound
public import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
public import DifferentialGeometry.Analysis.Integration.WeightedEndpointBound

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set intervalIntegral
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Variation

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

universe u uE uH


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem weight_integrable
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    {L : Real} (hL : 0 < L)
    (hgamma : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc 0 L))
    (e : Fin (Module.finrank Real E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I) gamma (e i).toFun t) t)
    (hpar : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      covDerivAlong (I := I) g gamma (e i).toFun t = 0)
    (c : Real → Real) (hc : ContDiff Real ∞ c) :
    ∀ i, IntervalIntegrable
      (fun t ↦ SecondVariation.indexFormIntegrand (I := I) g gamma
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun t) volume 0 L := by
  intro i
  have hL0 : (0 : Real) ≤ L := hL.le
  have hc' : Continuous (deriv c) := hc.continuous_deriv (by simp)
  have heTotal : ContinuousOn
      (fun t : Real ↦
        (TotalSpace.mk' E (gamma t) ((e i).toFun t) : TangentBundle I M))
      (Icc 0 L) :=
    ParallelTransport.Derivative.sectionAlongCurve_continuousOn_totalSpace_of_contMDiffOn
      (I := I) gamma (e i).toFun hgamma (fun t ht ↦ heDiff i t ht)
  have hA : ContinuousOn
      (fun t : Real ↦ g.inner (gamma t) ((e i).toFun t) ((e i).toFun t))
      (Icc 0 L) :=
    SecondVariation.continuousOn_g_inner_along_curve (I := I) (M := M) g heTotal heTotal
  have hUnique : UniqueMDiffOn 𝓘(Real, Real) (Icc (0 : Real) L) := by
    intro t ht
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact (uniqueDiffOn_Icc hL) t ht
  have hTan := hgamma.continuousOn_tangentMapWithin (le_refl 1) hUnique
  have hLift : Continuous
      (fun t : Real ↦ (⟨t, (1 : Real)⟩ : TangentBundle 𝓘(Real, Real) Real)) := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(Real, Real)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hMaps : MapsTo
      (fun t : Real ↦ (⟨t, (1 : Real)⟩ : TangentBundle 𝓘(Real, Real) Real))
      (Icc (0 : Real) L) (TotalSpace.proj ⁻¹' Icc (0 : Real) L) := by
    intro t ht
    simpa using ht
  have hVel : ContinuousOn
      (fun t : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (gamma t)
          (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1) :
            TangentBundle I M)) (Icc (0 : Real) L) := by
    exact (hTan.comp hLift.continuousOn hMaps).congr (fun _ _ ↦ rfl)
  have hRiem : ContinuousOn
      (fun t : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (gamma t)
          (riemannOp (leviCivitaConnection (I := I) g) (gamma t) ((e i).toFun t)
            (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1)
            (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1))))
      (Icc 0 L) :=
    SecondVariation.riemannOp_along_curve_continuousOn (I := I) g hgamma.continuousOn
      heTotal hVel hVel
  have hB : ContinuousOn
      (fun t : Real ↦ g.inner (gamma t)
        (riemannOp (leviCivitaConnection (I := I) g) (gamma t) ((e i).toFun t)
          (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1)
          (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1))
        ((e i).toFun t)) (Icc 0 L) :=
    SecondVariation.continuousOn_g_inner_along_curve (I := I) (M := M) g hRiem heTotal
  have hInt : IntervalIntegrable
      (fun t : Real ↦
        (deriv c t * deriv c t) *
            g.inner (gamma t) ((e i).toFun t) ((e i).toFun t) -
          (c t * c t) * g.inner (gamma t)
            (riemannOp (leviCivitaConnection (I := I) g) (gamma t) ((e i).toFun t)
              (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1)
              (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1))
            ((e i).toFun t)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL0]
    exact ((hc'.mul hc').continuousOn.mul hA).sub
      ((hc.continuous.mul hc.continuous).continuousOn.mul hB)
  refine hInt.congr_ae ?_
  have hmem : ∀ᵐ t ∂(volume.restrict (uIoc (0 : Real) L)), t ∈ Ioo (0 : Real) L := by
    rw [uIoc_of_le hL0, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with t ht
  have ht' : t ∈ Icc (0 : Real) L := ⟨ht.1.le, ht.2.le⟩
  have hnhds : Icc (0 : Real) L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [mfderivWithin_of_mem_nhds hnhds]
  have hnabla : covDerivAlong (I := I) g gamma
      (SectionAlongCurve.smulFun c (e i)).toFun t =
      deriv c t • (e i).toFun t := by
    have hkey := ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g gamma c (e i).toFun t
      (hc.differentiable (by simp) t) (heDiff i t ht')
    rwa [hpar i t ht', smul_zero, add_zero] at hkey
  unfold SecondVariation.indexFormIntegrand
  simp only [SectionAlongCurve.smulFun_toFun]
  rw [hnabla]
  let B : E →L[Real] E →L[Real] Real := g.inner (gamma t)
  let R : E →L[Real] E →L[Real] E →L[Real] E := riemannOp (leviCivitaConnection (I := I) g) (gamma t)
  let w : E := (e i).toFun t
  let v : E := mfderiv 𝓘(Real, Real) I gamma t 1
  change (deriv c t * deriv c t) * B w w - (c t * c t) * B (R w v v) w =
    B (deriv c t • w) (deriv c t • w) - B (R (c t • w) v v) (c t • w)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem sum_index_weight
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    {L : Real} (uPrime : Real → E)
    (huPrime : ∀ t ∈ Icc (0 : Real) L,
      (mfderiv 𝓘(Real, Real) I gamma t 1 : E) = uPrime t)
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank Real E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I) gamma (e i).toFun t) t)
    (hpar : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      covDerivAlong (I := I) g gamma (e i).toFun t = 0)
    (hON : ∀ t ∈ Icc (0 : Real) L, ∀ i j,
      g.inner (gamma t) ((e i).toFun t) ((e j).toFun t) =
        if i = j then 1 else 0)
    (hperp : ∀ t ∈ Icc (0 : Real) L, ∀ i,
      g.inner (gamma t) ((e i).toFun t) (uPrime t) = 0)
    (c : Real → Real) (hc : ContDiff Real ∞ c) :
    ∀ t ∈ Icc (0 : Real) L,
      (∑ i : Fin (Module.finrank Real E - 1),
        SecondVariation.indexFormIntegrand (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun t) =
      (Module.finrank Real E - 1 : Real) * deriv c t ^ 2 -
        c t ^ 2 * ricciTensor (I := I) g (gamma t) (uPrime t) (uPrime t) := by
  classical
  intro t ht
  let _ : NeZero (Module.finrank Real E) := ⟨by
    intro hdim
    let _ : Subsingleton E := (Module.finrank_zero_iff (R := Real)).mp hdim
    have hv : uPrime t = 0 := Subsingleton.elim _ _
    have hu := hunit t ht
    rw [hv] at hu
    have hz : g.inner (gamma t) (0 : TangentSpace I (gamma t)) 0 = 0 := by
      simp only [map_zero]
    exact zero_ne_one (hz.symm.trans hu)⟩
  have hnabla (i : Fin (Module.finrank Real E - 1)) :
      covDerivAlong (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun t =
        deriv c t • (e i).toFun t := by
    have hkey := ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g gamma c (e i).toFun t
      (hc.differentiable (by simp) t) (heDiff i t ht)
    rwa [hpar i t ht, smul_zero, add_zero] at hkey
  have hone (i : Fin (Module.finrank Real E - 1)) :
      g.inner (gamma t) ((e i).toFun t) ((e i).toFun t) = 1 := by
    simpa using hON t ht i i
  have hi (i : Fin (Module.finrank Real E - 1)) :
      SecondVariation.indexFormIntegrand (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun t =
        deriv c t ^ 2 - c t ^ 2 *
          g.inner (gamma t)
            (riemannOp (leviCivitaConnection (I := I) g) (gamma t)
              ((e i).toFun t) (uPrime t) (uPrime t)) ((e i).toFun t) := by
    unfold SecondVariation.indexFormIntegrand
    simp only [SectionAlongCurve.smulFun_toFun]
    have hvel : mfderiv 𝓘(Real, Real) I gamma t (1 : Real) = uPrime t :=
      huPrime t ht
    rw [hnabla i]
    rw [hvel]
    let B : E →L[Real] E →L[Real] Real := g.inner (gamma t)
    let R : E →L[Real] E →L[Real] E →L[Real] E := riemannOp (leviCivitaConnection (I := I) g) (gamma t)
    let w : E := (e i).toFun t
    let v : E := uPrime t
    change B (deriv c t • w) (deriv c t • w) - B (R (c t • w) v v) (c t • w) =
      deriv c t ^ 2 - c t ^ 2 * B (R w v v) w
    have hw : B w w = 1 := hone i
    simp only [map_smul, smul_apply, smul_eq_mul, hw]
    ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hi i), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have htrace :
      (∑ i : Fin (Module.finrank Real E - 1),
        g.inner (gamma t)
          (riemannOp (leviCivitaConnection (I := I) g) (gamma t)
            ((e i).toFun t) (uPrime t) (uPrime t)) ((e i).toFun t)) =
        ricciTensor (I := I) g (gamma t) (uPrime t) (uPrime t) :=
    ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
      (I := I) g (gamma t) (uPrime t) (hunit t ht)
      (fun i ↦ (e i).toFun t) (hON t ht) (hperp t ht)
  rw [htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : 1 ≤ Module.finrank Real E := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [Nat.cast_sub hn, Nat.cast_one]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem smooth_index_nonneg
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) {L : Real} (hL : 0 < L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Icc 0 L))
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      Curve.arcLength (I := I) g gamma 0 L ≤ Curve.arcLength (I := I) g eta 0 L)
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 1)
    (e : Fin (Module.finrank Real E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I) gamma (e i).toFun t) t)
    (hpar : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      covDerivAlong (I := I) g gamma (e i).toFun t = 0)
    (hON : ∀ t ∈ Icc (0 : Real) L, ∀ i j,
      g.inner (gamma t) ((e i).toFun t) ((e j).toFun t) =
        if i = j then 1 else 0)
    (hperp : ∀ t ∈ Icc (0 : Real) L, ∀ i,
      g.inner (gamma t) ((e i).toFun t)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 0)
    (heBundle : ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t : Real ↦ TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) ((e i).toFun t)))
    (c : Real → Real) (hc : ContDiff Real ∞ c)
    (hc0 : c 0 = 0) (hcL : c L = 0) :
    0 ≤ ∫ t in (0 : Real)..L,
      (Module.finrank Real E - 1 : Real) * deriv c t ^ 2 -
        c t ^ 2 * ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t 1)
          (mfderiv 𝓘(Real, Real) I gamma t 1) := by
  classical
  have hInt := weight_integrable (I := I) g gamma hL
    (hgamma.contMDiffOn.of_le (by simp))
    e heDiff hpar c hc
  have hEach : ∀ i : Fin (Module.finrank Real E - 1),
      0 ≤ SecondVariation.indexForm (I := I) g gamma 0 L
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun := by
    intro i
    have hcM : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) ∞ c := by
      rwa [contMDiff_iff_contDiff]
    have hVBundle := PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I)
      hgamma hcM (heBundle i)
    have hVperp : ∀ t ∈ Icc (0 : Real) L,
        g.inner (gamma t) ((SectionAlongCurve.smulFun c (e i)).toFun t)
          (mfderiv 𝓘(Real, Real) I gamma t 1) = 0 := by
      intro t ht
      rw [SectionAlongCurve.smulFun_toFun]
      have hleft :
          g.inner (gamma t) (c t • (e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) =
            c t * g.inner (gamma t) ((e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) := by
        calc
          g.inner (gamma t) (c t • (e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) =
              (c t • g.inner (gamma t) ((e i).toFun t))
                (mfderiv 𝓘(Real, Real) I gamma t 1) := by
                  exact congrArg (fun L ↦ L (mfderiv 𝓘(Real, Real) I gamma t 1))
                    ((g.inner (gamma t)).map_smul (c t) ((e i).toFun t))
          _ = c t * g.inner (gamma t) ((e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) := by
                rw [smul_apply, smul_eq_mul]
      rw [hleft, hperp t ht i, mul_zero]
    refine SecondVariation.indexForm_nonneg_of_minimising_geodesic (I := I)
      g gamma L (SectionAlongCurve.smulFun c (e i)).toFun hL.le
      (hVBundle.of_le (WithTop.coe_le_coe.2 le_top)) hgeo hmin hunit hVperp ?_ ?_
    · simp only [SectionAlongCurve.smulFun_toFun, hc0, zero_smul]
    · simp only [SectionAlongCurve.smulFun_toFun, hcL, zero_smul]
  have hSum : 0 ≤ ∑ i : Fin (Module.finrank Real E - 1),
      SecondVariation.indexForm (I := I) g gamma 0 L
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun :=
    Finset.sum_nonneg (fun i _ ↦ hEach i)
  have hEq : (∑ i : Fin (Module.finrank Real E - 1),
      SecondVariation.indexForm (I := I) g gamma 0 L
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun) =
      ∫ t in (0 : Real)..L,
        (Module.finrank Real E - 1 : Real) * deriv c t ^ 2 -
          c t ^ 2 * ricciTensor (I := I) g (gamma t)
            (mfderiv 𝓘(Real, Real) I gamma t 1)
            (mfderiv 𝓘(Real, Real) I gamma t 1) := by
    rw [show (∑ i : Fin (Module.finrank Real E - 1),
        SecondVariation.indexForm (I := I) g gamma 0 L
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun) =
      ∑ i : Fin (Module.finrank Real E - 1), ∫ t in (0 : Real)..L,
        SecondVariation.indexFormIntegrand (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun t from rfl]
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hInt i)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact sum_index_weight (I := I) g gamma
      (fun s ↦ (mfderiv 𝓘(Real, Real) I gamma s 1 : E))
      (fun _ _ ↦ rfl) hunit e heDiff hpar hON hperp c hc t ht
  rwa [hEq] at hSum

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem continuous_ricciTensor_mfderiv
    (g : SmoothRiemannianMetric I M) {gamma : Real → M}
    (hgamma : ContMDiff 𝓘(Real, Real) I 1 gamma) :
    Continuous (fun t => ricciTensor (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
      (mfderiv 𝓘(Real, Real) I gamma t 1)) := by
  have hLift : Continuous
      (fun t : Real => (⟨t, (1 : Real)⟩ : TangentBundle 𝓘(Real, Real) Real)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(Real, Real)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hVel : Continuous
      (fun t : Real => (TotalSpace.mk' E (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t 1) : TangentBundle I M)) :=
    (hgamma.continuous_tangentMap le_rfl).comp hLift
  have hRicSec : Continuous
      (fun t : Real => TotalSpace.mk' (E →L[Real] E →L[Real] Real)
        (E := fun x : M => TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
        (gamma t) (ricciTensor (I := I) g (gamma t))) :=
    (ricciTensor_contMDiff (I := I) g).continuous.comp hgamma.continuous
  have hScalar : Continuous
      (fun t : Real => TotalSpace.mk' Real (E := fun _ : M => Real) (gamma t)
        (ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t 1)
          (mfderiv 𝓘(Real, Real) I gamma t 1))) :=
    Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := Real)
      (b := gamma) hRicSec hVel hVel
  exact (continuous_snd.comp (Trivial.homeomorphProd M Real).continuous).comp hScalar

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem integral_sq_mul_ricciTensor_le
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) {L : Real} (hL : 0 ≤ L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Icc 0 L))
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 1)
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      Curve.arcLength (I := I) g gamma 0 L ≤ Curve.arcLength (I := I) g eta 0 L)
    (q : timeH1 Real L) (hq0 : q.toFun 0 = 0) (hqL : q.toFun L = 0) :
    (∫ t in (0 : Real)..L, q.toFun t ^ 2 * ricciTensor (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
      (mfderiv 𝓘(Real, Real) I gamma t 1)) ≤
      (Module.finrank Real E - 1 : Real) * ‖q.deriv‖ ^ 2 := by
  classical
  by_cases hLzero : L = 0
  · subst L
    have hqnorm : ‖q.deriv‖ ^ 2 = 0 := by
      rw [norm_sq_eq_integral]
      simp
    simp only [intervalIntegral.integral_same, hqnorm, mul_zero, le_refl]
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLzero)
  have hL0 : (0 : Real) ≤ L := hLpos.le
  let velocity : Real → E :=
    fun t ↦ (mfderiv 𝓘(Real, Real) I gamma t 1 : E)
  let R : Real → Real := fun t ↦
    ricciTensor (I := I) g (gamma t) (velocity t) (velocity t)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨e, heDiff, hpar, hON, hperp, heBundle⟩ :=
    PerpendicularFrame.exists_parallel_perp_frame (I := I) g gamma hgamma hLpos hgeo
      (hunit 0 ⟨le_rfl, hL0⟩)
  obtain ⟨w, f, hf, hwf, hf0, hfL, _hfNear0, _hfNearL, hw, hwD⟩ :=
    exists_smooth_approximation_const_nhds_endpoints hLpos q
  have hSmoothNonneg : ∀ n,
      0 ≤ ∫ t in (0 : Real)..L,
        (Module.finrank Real E - 1 : Real) * deriv (f n) t ^ 2 -
          f n t ^ 2 * R t := by
    intro n
    simpa only [R, velocity] using
      smooth_index_nonneg (I := I) g gamma hLpos hgamma hgeo hmin
        hunit e heDiff hpar hON hperp heBundle (f n) (hf n)
        ((hf0 n).trans hq0) ((hfL n).trans hqL)
  have hR : Continuous R :=
    continuous_ricciTensor_mfderiv g (hgamma.of_le (by simp))
  have hRInt : IntervalIntegrable R volume 0 L := hR.intervalIntegrable 0 L
  let Op : Real → Real →L[Real] Real :=
    fun t ↦ R t • ContinuousLinearMap.id Real Real
  have hOpMeas : AEStronglyMeasurable Op (timeMeasure L) := by
    unfold timeMeasure
    exact (hR.smul continuous_const).aestronglyMeasurable
  obtain ⟨C0, hC0⟩ := isCompact_Icc.bddAbove_image hR.norm.continuousOn
  let C : NNReal := ⟨max C0 0, le_max_right _ _⟩
  have hOpBound : ∀ᵐ t ∂(timeMeasure L), ‖Op t‖ ≤ (C : Real) := by
    have hmem : ∀ᵐ t ∂(timeMeasure L), t ∈ Icc (0 : Real) L :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem] with t ht
    have hle : ‖R t‖ ≤ C0 := hC0 ⟨t, ht, rfl⟩
    dsimp only [Op, C]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact hle.trans (le_max_left _ _)
  have hOpConv : ∀ delta : Real, 0 < delta → ∀ᶠ n : Nat in atTop,
      ∀ᵐ t ∂(timeMeasure L), ‖Op t - Op t‖ ≤ delta := by
    intro delta hdelta
    filter_upwards [] with n
    filter_upwards [] with t
    simp only [sub_self, norm_zero, hdelta.le]
  have hwL2 : Tendsto (fun n ↦ timeH1.toTimeL2 Real L (w n)) atTop
      (𝓝 (timeH1.toTimeL2 Real L q)) :=
    (timeH1.toTimeL2 Real L).continuous.continuousAt.tendsto.comp hw
  have hQuad := timeQuad_strong (fun _ ↦ Op) Op (fun _ ↦ hOpMeas)
    hOpMeas (fun _ ↦ C) C (fun _ ↦ hOpBound) hOpBound hOpConv
    (fun n ↦ timeH1.toTimeL2 Real L (w n))
    (timeH1.toTimeL2 Real L q) hwL2
  have hQuadRep (n : Nat) :
      timeQuad Op hOpMeas C hOpBound (timeH1.toTimeL2 Real L (w n)) =
        ∫ t in (0 : Real)..L, f n t ^ 2 * R t := by
    rw [timeQuad_eq_integral Op hOpMeas C hOpBound hL0]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc]
    have hcoe : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        timeH1.toTimeL2 Real L (w n) t = (w n).toFun t := by
      simpa only [timeH1.toTimeL2_apply, timeH1.toFunL2, timeMeasure,
        Filter.EventuallyEq] using
        coeFn_ofContinuousOn (w n).continuousOn_toFun
    have hmem : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        t ∈ Icc (0 : Real) L :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hcoe, hmem] with t hwt ht
    rw [hwt, hwf n ht]
    dsimp only [Op]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hQuadLim :
      timeQuad Op hOpMeas C hOpBound (timeH1.toTimeL2 Real L q) =
        ∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t := by
    rw [timeQuad_eq_integral Op hOpMeas C hOpBound hL0]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc]
    have hcoe : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        timeH1.toTimeL2 Real L q t = q.toFun t := by
      simpa only [timeH1.toTimeL2_apply, timeH1.toFunL2, timeMeasure,
        Filter.EventuallyEq] using
        coeFn_ofContinuousOn q.continuousOn_toFun
    filter_upwards [hcoe] with t hqt
    rw [hqt]
    dsimp only [Op]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hCurvLim : Tendsto
      (fun n ↦ ∫ t in (0 : Real)..L, f n t ^ 2 * R t) atTop
      (𝓝 (∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t)) := by
    simpa only [hQuadRep, hQuadLim] using hQuad
  have hDerivRep (n : Nat) :
      (∫ t in (0 : Real)..L, deriv (f n) t ^ 2) = ‖(w n).deriv‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL0]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc]
    have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        (w n).deriv t = deriv (f n) t := by
      simpa only [timeMeasure, Filter.EventuallyEq] using
        deriv_ae_of_eqOn hLpos (w n) (f n)
          ((hf n).of_le (by simp)) (hwf n)
    filter_upwards [hae] with t ht
    rw [ht, Real.norm_eq_abs, sq_abs]
  have hDerivLim : Tendsto
      (fun n ↦ ∫ t in (0 : Real)..L, deriv (f n) t ^ 2) atTop
      (𝓝 (‖q.deriv‖ ^ 2)) := by
    have hnorm := hwD.norm.pow 2
    simpa only [hDerivRep] using hnorm
  have hLimitNonneg :
      0 ≤ (Module.finrank Real E - 1 : Real) * ‖q.deriv‖ ^ 2 -
        ∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t := by
    have hCombined :=
      (hDerivLim.const_mul (Module.finrank Real E - 1 : Real)).sub hCurvLim
    have hevent : ∀ᶠ n in atTop,
        0 ≤ (Module.finrank Real E - 1 : Real) *
          (∫ t in (0 : Real)..L, deriv (f n) t ^ 2) -
          ∫ t in (0 : Real)..L, f n t ^ 2 * R t := by
      filter_upwards [] with n
      have hDerivInt : IntervalIntegrable
          (fun t : Real ↦ deriv (f n) t ^ 2) volume 0 L := by
        exact (((hf n).continuous_deriv (by simp)).pow 2).intervalIntegrable
          (μ := volume) 0 L
      have hCurvInt : IntervalIntegrable
          (fun t : Real ↦ f n t ^ 2 * R t) volume 0 L := by
        simpa only [Pi.pow_apply, mul_comm] using
          hRInt.mul_continuousOn ((hf n).continuous.pow 2).continuousOn
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hDerivInt.const_mul _) hCurvInt]
      exact hSmoothNonneg n
    exact ge_of_tendsto hCombined hevent
  have hWeighted :
      (∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t) ≤
        (Module.finrank Real E - 1 : Real) * ‖q.deriv‖ ^ 2 := by
    linarith
  exact hWeighted

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem integral_ricciTensor_le_of_endpoint_bound
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) {L r A : Real}
    (hr : 0 < r) (hL : 2 * r ≤ L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Icc 0 L))
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 1)
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      Curve.arcLength (I := I) g gamma 0 L ≤ Curve.arcLength (I := I) g eta 0 L)
    (hRic : ∀ t ∈ Icc (0 : Real) L, t < r ∨ L - r < t →
      ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) ≤ A) :
    (∫ t in (0 : Real)..L, ricciTensor (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
      (mfderiv 𝓘(Real, Real) I gamma t 1)) ≤
      (Module.finrank Real E - 1 : Real) * (2 / r) + A * (4 * r / 3) := by
  classical
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hL0 : (0 : Real) ≤ L := hLpos.le
  let velocity : Real → E :=
    fun t ↦ (mfderiv 𝓘(Real, Real) I gamma t 1 : E)
  let R : Real → Real := fun t ↦
    ricciTensor (I := I) g (gamma t) (velocity t) (velocity t)
  have hR : Continuous R :=
    continuous_ricciTensor_mfderiv g (hgamma.of_le (by simp))
  have hweighted : ∀ q : timeH1 Real L, q.toFun 0 = 0 → q.toFun L = 0 →
      (∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t) ≤
        (Module.finrank Real E - 1 : Real) * ‖q.deriv‖ ^ 2 := by
    intro q hq0 hqL
    simpa only [R, velocity] using
      integral_sq_mul_ricciTensor_le g gamma hL0 hgamma hgeo hunit hmin q hq0 hqL
  have hendpoint : ∀ t ∈ Icc (0 : Real) L, t < r ∨ L - r < t → R t ≤ A := by
    intro t ht h
    simpa only [R, velocity] using hRic t ht h
  have hmain :
      (∫ t in (0 : Real)..L, R t) ≤
        (Module.finrank Real E - 1 : Real) * (2 / r) + A * (4 * r / 3) :=
    DifferentialGeometry.Analysis.integral_le_of_weighted_sq_integral_le
      (C := (Module.finrank Real E - 1 : Real)) R hR.continuousOn hr hL
      hweighted hendpoint
  simpa only [R, velocity] using hmain

section ClassicalIndex

variable [NeZero (Module.finrank Real E)] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
    (g : SmoothRiemannianMetric I M) (x : M) (X : TangentSpace I x)
    (hUnit : g.inner x X X = 1)
    (e : Fin (Module.finrank Real E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hPerp : ∀ i, g.inner x (e i) X = 0) :
    (∑ i : Fin (Module.finrank Real E - 1),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i)) =
      ricciTensor (I := I) g x X X := by
  classical
  have hn_pos : 0 < Module.finrank Real E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn_eq : Module.finrank Real E - 1 + 1 = Module.finrank Real E :=
    Nat.succ_pred_eq_of_pos hn_pos
  let B' : Fin (Module.finrank Real E - 1 + 1) → TangentSpace I x := Fin.cases X e
  let B : Fin (Module.finrank Real E) → TangentSpace I x :=
    fun i => B' (Fin.cast hn_eq.symm i)
  have hB_zero : B (⟨0, hn_pos⟩ : Fin (Module.finrank Real E)) = X := by
    change B' (Fin.cast hn_eq.symm ⟨0, hn_pos⟩) = X
    have hcast_eq : Fin.cast hn_eq.symm (⟨0, hn_pos⟩ : Fin (Module.finrank Real E)) =
        (0 : Fin (Module.finrank Real E - 1 + 1)) := by
      apply Fin.ext
      rfl
    rw [hcast_eq]
    rfl
  have hsigma_lt : ∀ i : Fin (Module.finrank Real E - 1),
      i.val + 1 < Module.finrank Real E := by
    intro i
    have hi : i.val < Module.finrank Real E - 1 := i.isLt
    omega
  let sigma : Fin (Module.finrank Real E - 1) → Fin (Module.finrank Real E) :=
    fun i => ⟨i.val + 1, hsigma_lt i⟩
  have hB_succ : ∀ i : Fin (Module.finrank Real E - 1), B (sigma i) = e i := by
    intro i
    change B' (Fin.cast hn_eq.symm (sigma i)) = e i
    have hsucc_eq : Fin.cast hn_eq.symm (sigma i) = Fin.succ i := by
      apply Fin.ext
      rfl
    rw [hsucc_eq]
    rfl
  have hB_orth : ∀ i j : Fin (Module.finrank Real E),
      g.inner x (B i) (B j) = if i = j then (1 : Real) else 0 := by
    intro i j
    by_cases hi : i.val = 0
    · have hi_eq : i = ⟨0, hn_pos⟩ := Fin.ext hi
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_zero, hUnit]
        rw [ite_eq_left rfl]
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let k : Fin (Module.finrank Real E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = sigma k := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_zero, hB_succ]
        have h_inner : g.inner x X (e k) = 0 := by
          rw [g.symm x X (e k)]
          exact hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change 0 = k.val + 1 at hval
        omega
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
      let k : Fin (Module.finrank Real E - 1) :=
        ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi_eq : i = sigma k := by
        apply Fin.ext
        change i.val = (i.val - 1) + 1
        omega
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_succ, hB_zero]
        have h_inner : g.inner x (e k) X = 0 := hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change k.val + 1 = 0 at hval
        omega
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let l : Fin (Module.finrank Real E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = sigma l := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_succ, hB_succ]
        have h_inner : g.inner x (e k) (e l) = if k = l then (1 : Real) else 0 :=
          hON k l
        rw [h_inner]
        by_cases hkl : k = l
        · rw [hkl]
          simp
        · rw [ite_eq_right hkl, ite_eq_right]
          intro hsigma_eq
          apply hkl
          apply Fin.ext
          have hval := congrArg Fin.val hsigma_eq
          change k.val + 1 = l.val + 1 at hval
          omega
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x X X B hB_orth]
  have hsum_split :
      ∑ i : Fin (Module.finrank Real E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i) =
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x X X X) X +
          ∑ i : Fin (Module.finrank Real E - 1),
            g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i) := by
    have heq_sum :
        ∑ i : Fin (Module.finrank Real E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i) =
        ∑ j : Fin (Module.finrank Real E - 1 + 1),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B (finCongr hn_eq j)) X X)
            (B (finCongr hn_eq j)) :=
      (Equiv.sum_comp (finCongr hn_eq)
        (fun i => g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i))).symm
    rw [heq_sum]
    rw [Fin.sum_univ_succ]
    have h0 : (finCongr hn_eq (0 : Fin (Module.finrank Real E - 1 + 1)) :
              Fin (Module.finrank Real E)) = ⟨0, hn_pos⟩ := by
      apply Fin.ext
      rfl
    rw [h0, hB_zero]
    refine congrArg (fun s : Real =>
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x X X X) X + s)
      (Finset.sum_congr rfl ?_)
    intro i _
    have heq : finCongr hn_eq i.succ = sigma i := by
      apply Fin.ext
      rfl
    rw [heq, hB_succ]
  rw [hsum_split]
  have hR_self : riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
    have h := riemannOp_swap (leviCivitaConnection (I := I) g) x X X X
    have hsum : riemannOp (leviCivitaConnection (I := I) g) x X X X +
        riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
      rw [eq_neg_iff_add_eq_zero] at h
      exact h
    have h_two : (2 : Real) • riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
      rw [two_smul]
      exact hsum
    rcases smul_eq_zero.mp h_two with h2_zero | hv_zero
    · exact absurd h2_zero (by norm_num)
    · exact hv_zero
  rw [hR_self]
  rw [map_zero]
  change _ = 0 + _
  rw [zero_add]

omit [SigmaCompactSpace M] in
theorem sum_indexIntegrand_eq_weighted_ricci
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (F : Fin (Module.finrank Real E - 1) →
      ∀ t : Real, TangentSpace I (gamma t))
    (t w dw : Real)
    (hunit : g.inner (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1)
    (hON : ∀ i j, g.inner (gamma t) (F i t) (F j t) =
      if i = j then 1 else 0)
    (hperp : ∀ i, g.inner (gamma t) (F i t)
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 0) :
    (∑ i : Fin (Module.finrank Real E - 1),
      DifferentialGeometry.Analysis.ODE.indexIntegrand
        (PerpendicularFrame.perpCurvOp (I := I) g gamma F)
        (fun _s => w • EuclideanSpace.single i (1 : Real))
        (fun _s => dw • EuclideanSpace.single i (1 : Real))
        (fun _s => w • EuclideanSpace.single i (1 : Real))
        (fun _s => dw • EuclideanSpace.single i (1 : Real)) t) =
      (Module.finrank Real E - 1 : Real) * dw ^ 2 -
        w ^ 2 * ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) := by
  classical
  have hcurv (i : Fin (Module.finrank Real E - 1)) :
      inner Real
        (PerpendicularFrame.perpCurvOp (I := I) g gamma F t
          (w • EuclideanSpace.single i (1 : Real)))
        (w • EuclideanSpace.single i (1 : Real)) =
      w ^ 2 * g.inner (gamma t)
        ((riemannOp (leviCivitaConnection (I := I) g) (gamma t))
          (F i t)
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)))
        (F i t) := by
    rw [PerpendicularFrame.perpCurv_inner (I := I) g gamma F]
    simp
    ring
  have htrace :=
    ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
      (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) hunit
      (fun i => F i t) hON hperp
  simp only [DifferentialGeometry.Analysis.ODE.indexIntegrand]
  rw [Finset.sum_sub_distrib]
  simp_rw [hcurv]
  rw [← Finset.mul_sum, htrace]
  have hkin (i : Fin (Module.finrank Real E - 1)) :
      inner Real (dw • EuclideanSpace.single i (1 : Real))
        (dw • EuclideanSpace.single i (1 : Real)) = dw ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    simp [norm_smul, sq_abs]
  simp_rw [hkin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne _)), Nat.cast_one]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [SigmaCompactSpace M] in
theorem weighted_ricci_integral_le_of_minimising_geodesic
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) {L : Real} (hL : 0 < L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Set.Icc 0 L))
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      Curve.arcLength (I := I) g gamma 0 L ≤ Curve.arcLength (I := I) g eta 0 L)
    (hunit : ∀ t ∈ Set.Icc (0 : Real) L,
      g.inner (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1)
    (phi : Real → Real) (hphi : ContDiff Real ∞ phi)
    (hphi0 : phi 0 = 0) (hphiL : phi L = 0) :
    (∫ t in (0 : Real)..L, phi t ^ 2 *
      ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) ≤
      (Module.finrank Real E - 1 : Real) *
        ∫ t in (0 : Real)..L, deriv phi t ^ 2 := by
  classical
  have _ : Module.finrank Real E ≠ 0 := NeZero.ne _
  have hphi1 : ContDiffOn Real 1 phi (Set.Icc 0 L) :=
    hphi.contDiffOn.of_le (by exact_mod_cast le_top)
  let q : timeH1 Real L := timeH1.ofContDiffOn hL.le phi hphi1
  have hq0 : q.toFun 0 = 0 := by
    dsimp only [q]
    rw [timeH1.toFun_ofContDiffOn hL.le phi hphi1 ⟨le_rfl, hL.le⟩, hphi0]
  have hqL : q.toFun L = 0 := by
    dsimp only [q]
    rw [timeH1.toFun_ofContDiffOn hL.le phi hphi1 ⟨hL.le, le_rfl⟩, hphiL]
  have h := integral_sq_mul_ricciTensor_le g gamma hL.le hgamma hgeo hunit hmin q hq0 hqL
  have hqfun : q.toFun =ᵐ[timeMeasure L] phi :=
    (timeH1.toFun_ofContDiffOn hL.le phi hphi1).eventuallyEq_of_mem
      (self_mem_ae_restrict measurableSet_Icc)
  have hqderiv : q.deriv =ᵐ[timeMeasure L] deriv phi :=
    timeH1.deriv_ofContDiffOn hL.le phi hphi1
  have hInt : (∫ t in (0 : Real)..L, q.toFun t ^ 2 *
      ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) =
      ∫ t in (0 : Real)..L, phi t ^ 2 *
        ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) := by
    have hqfun' : q.toFun =ᵐ[timeMeasure L] phi := hqfun
    have hmem : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : Real) L → q.toFun t = phi t :=
      ae_imp_of_ae_restrict hqfun'
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hmem] with t ht hui
    have htIcc : t ∈ Set.Icc (0 : Real) L :=
      Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hL.le] using hui)
    rw [ht htIcc]
  have hnorm : ‖q.deriv‖ ^ 2 = ∫ t in (0 : Real)..L, deriv phi t ^ 2 := by
    rw [DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_sq_eq_integral]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    have hqderiv' : q.deriv =ᵐ[timeMeasure L] deriv phi := hqderiv
    have hmem : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : Real) L → q.deriv t = deriv phi t :=
      ae_imp_of_ae_restrict hqderiv'
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hmem] with t ht hui
    have htIcc : t ∈ Set.Icc (0 : Real) L :=
      Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hL.le] using hui)
    rw [ht htIcc, Real.norm_eq_abs, sq_abs]
  rw [← hInt]
  rw [hnorm] at h
  exact h

end ClassicalIndex
end DifferentialGeometry.Geometry.Comparison.Variation

end

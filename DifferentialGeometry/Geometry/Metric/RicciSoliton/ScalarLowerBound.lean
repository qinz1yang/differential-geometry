module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciPointwise
public import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CalabiTail
public import DifferentialGeometry.Geometry.Comparison.Volume.RadialComparison
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
public import DifferentialGeometry.Geometry.Operator.Pullback
public import DifferentialGeometry.Geometry.Operator.WeightedOmoriYau
import all DifferentialGeometry.Geometry.Exponential.Inverse.Radius
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Variation
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati
open DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]

private theorem log_one_add_sq_hasDerivAt (t : Real) :
    HasDerivAt (fun s : Real => Real.log (1 + s ^ 2))
      (2 * t / (1 + t ^ 2)) t := by
  have hpoly : HasDerivAt (fun s : Real => 1 + s ^ 2) (2 * t) t := by
    convert! ((hasDerivAt_id t).pow 2).const_add 1 using 1
    norm_num
  exact hpoly.log (by positivity)

private theorem deriv_deriv_log_one_add_sq (t : Real) :
    deriv (deriv (fun s : Real => Real.log (1 + s ^ 2))) t =
      2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 := by
  have hfirst :
      deriv (fun s : Real => Real.log (1 + s ^ 2)) =
        fun s => 2 * s / (1 + s ^ 2) := by
    funext s
    exact (log_one_add_sq_hasDerivAt s).deriv
  rw [hfirst]
  have hnum : HasDerivAt (fun s : Real => 2 * s) 2 t := by
    convert! (hasDerivAt_id t).const_mul 2 using 1
    norm_num
  have hden : HasDerivAt (fun s : Real => 1 + s ^ 2) (2 * t) t := by
    convert! ((hasDerivAt_id t).pow 2).const_add 1 using 1
    norm_num
  have hquot := hnum.div hden (by positivity)
  change deriv ((fun s : Real => 2 * s) / fun s => 1 + s ^ 2) t = _
  rw [hquot.deriv]
  ring

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
private theorem exists_log_one_add_sq_distance_support_data
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (O x : M) (r : Real) (hr : 0 < r) (rho : M → Real)
    (hrho_inf : ContMDiffAt I 𝓘(Real, Real) ∞ rho x)
    (hrho_x : rho x = r)
    (hupper : ∀ᶠ y in 𝓝 x,
      (riemannianEDistOf (I := I) g O y).toReal ≤ rho y)
    (hrho_eventually : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) rho y)
    (hgrad_rho : MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g rho y) x)
    (hnorm : g.inner x (gradientFun (I := I) g rho x)
      (gradientFun (I := I) g rho x) = 1) :
    ∃ phi : M → Real,
      ContMDiffAt I 𝓘(Real, Real) ∞ phi x ∧
      phi x = Real.log (1 + r ^ 2) ∧
      (∀ᶠ y in 𝓝 x,
        Real.log (1 + (riemannianEDistOf (I := I) g O y).toReal ^ 2) ≤ phi y) ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) phi y) ∧
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (T% fun y : M => gradientFun (I := I) g phi y) x ∧
      Real.sqrt (g.inner x (gradientFun (I := I) g phi x)
        (gradientFun (I := I) g phi x)) = 2 * r / (1 + r ^ 2) ∧
      laplacian (I := I) (leviCivitaConnection (I := I) g) g phi x -
          g.inner x (gradFun (I := I) g f x)
            (gradientFun (I := I) g phi x) =
        (2 * r / (1 + r ^ 2)) *
          (laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
            g.inner x (gradFun (I := I) g f x)
              (gradientFun (I := I) g rho x)) +
          2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 := by
  let outer : Real → Real := fun s => Real.log (1 + s ^ 2)
  let phi : M → Real := fun y => outer (rho y)
  have hinside : ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M => 1 + rho y ^ 2) x :=
    contMDiffAt_const.add (hrho_inf.pow 2)
  have hphi_inf : ContMDiffAt I 𝓘(Real, Real) ∞ phi x := by
    exact (Real.contDiffAt_log.2 (by positivity : (1 + rho x ^ 2) ≠ 0)).comp_contMDiffAt
      (x := x) hinside
  have hrho_nonneg : ∀ᶠ y in 𝓝 x, 0 ≤ rho y := by
    exact hrho_inf.continuousAt
      (Ici_mem_nhds (hrho_x.symm ▸ hr))
  have hphi_upper : ∀ᶠ y in 𝓝 x,
      Real.log (1 + (riemannianEDistOf (I := I) g O y).toReal ^ 2) ≤ phi y := by
    filter_upwards [hupper, hrho_nonneg] with y hy hnonneg
    have hdist : 0 ≤ (riemannianEDistOf (I := I) g O y).toReal :=
      ENNReal.toReal_nonneg
    apply Real.log_le_log (by positivity)
    nlinarith
  have hphi_eventually : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) phi y := by
    filter_upwards [hrho_eventually] with y hy
    have hpoly : MDifferentiableAt I 𝓘(Real, Real)
        (fun z : M => 1 + rho z ^ 2) y :=
      mdifferentiableAt_const.add (hy.pow 2)
    exact (Real.differentiableAt_log
      (by positivity : 1 + rho y ^ 2 ≠ 0)).mdifferentiableAt.comp y hpoly
  have hgrad_phi : MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g phi y) x :=
    (gradientFun_contMDiffAt (I := I) g hphi_inf).mdifferentiableAt (by simp)
  have hrho_mdiff : MDifferentiableAt I 𝓘(Real, Real) rho x :=
    hrho_inf.mdifferentiableAt (by simp)
  have houter_at : DifferentiableAt Real outer (rho x) := by
    rw [hrho_x]
    exact (log_one_add_sq_hasDerivAt r).differentiableAt
  have hgrad_eq : gradientFun (I := I) g phi x =
      (2 * r / (1 + r ^ 2)) • gradientFun (I := I) g rho x := by
    have h := gradientFun_comp (I := I) g houter_at hrho_mdiff
    change gradientFun (I := I) g phi x = _ at h
    rw [hrho_x, (log_one_add_sq_hasDerivAt _).deriv] at h
    exact h
  have hcoef : 0 ≤ 2 * r / (1 + r ^ 2) := by positivity
  have hgrad_norm : Real.sqrt
      (g.inner x (gradientFun (I := I) g phi x)
        (gradientFun (I := I) g phi x)) = 2 * r / (1 + r ^ 2) := by
    rw [hgrad_eq, DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_smul, abs_of_nonneg hcoef, hnorm, Real.sqrt_one,
      mul_one]
  have houter_diff : Differentiable Real outer :=
    fun t => (log_one_add_sq_hasDerivAt t).differentiableAt
  have houter_deriv_diff : DifferentiableAt Real (deriv outer) r := by
    have hfirst : deriv outer = fun s => 2 * s / (1 + s ^ 2) := by
      funext s
      exact (log_one_add_sq_hasDerivAt s).deriv
    rw [hfirst]
    have : 1 + r ^ 2 ≠ 0 := by positivity
    fun_prop
  have houter_deriv_diff_x : DifferentiableAt Real (deriv outer) (rho x) := by
    rw [hrho_x]
    exact houter_deriv_diff
  have hlap := laplacian_comp_at (I := I)
    (leviCivitaConnection (I := I) g) g houter_diff houter_deriv_diff_x
      hrho_eventually hgrad_rho
  change laplacian (I := I) (leviCivitaConnection (I := I) g) g phi x = _ at hlap
  rw [hrho_x, (log_one_add_sq_hasDerivAt _).deriv, deriv_deriv_log_one_add_sq, hnorm] at hlap
  refine ⟨phi, hphi_inf, ?_, hphi_upper, hphi_eventually, hgrad_phi,
    hgrad_norm, ?_⟩
  · simp only [phi, outer, hrho_x]
  · rw [hlap, hgrad_eq, map_smul, smul_eq_mul]
    ring

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem exists_log_one_add_sq_distance_base_support
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (f : C^∞⟮I, M; Real⟯) (O : M) :
    ∃ phi : M → Real,
      isWeightedLaplacianUpperSupportAt (I := I) g f
        (fun y => Real.log
          (1 + (riemannianEDistOf (I := I) g O y).toReal ^ 2))
        O 1
        |laplacian (I := I) (leviCivitaConnection (I := I) g) g phi O -
          g.inner O (gradFun (I := I) g f O)
            (gradientFun (I := I) g phi O)| phi := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro y v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hzero : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm O (0 : E) := by
    unfold ConjugatePoint.IsConjVec
    simp only [not_not]
    have hfun :
        (fun b : E => Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm O
          ((tangentSpaceModelContinuousLinearEquiv (I := I) O).symm b)) =
          fun b : E => Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm O
            (show TangentSpace I O from b) := by
      funext b
      rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
    rw [hfun, Exponential.Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero (I := I) g hEnorm O]
    intro a b hab
    have habModel := congrArg
      (tangentSpaceModelContinuousLinearEquiv
        (I := I)
        (Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm O
          ((tangentSpaceModelContinuousLinearEquiv
            (I := I) O).symm (0 : E)))) hab
    change a = b at habModel
    exact habModel
  obtain ⟨B, hBzero⟩ := Exponential.Inverse.branch_of_not_conj (I := I) g hEnorm hzero
  have hOexp : Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm O
      (0 : TangentSpace I O) = O :=
    Exponential.expMapIntrinsic_zero (I := I) g hEnorm O
  have hOdom : O ∈ B.dom := by
    have hmap : B.hom (0 : E) ∈ B.dom := B.hom.map_source hBzero
    have hhom : B.hom (0 : E) = O := by
      have h := B.hom_eq hBzero
      change Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm O (0 : TangentSpace I O) =
        B.hom (0 : E) at h
      rw [hOexp] at h
      exact h.symm
    simpa only [hhom] using hmap
  have hBinvO : B.inv O = 0 := by
    have h := B.left_inv hBzero
    change B.inv (Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm O
      (0 : TangentSpace I O)) = (0 : E) at h
    rw [hOexp] at h
    exact h
  let energy : M → Real := Exponential.Inverse.branchEnergy (I := I) g B
  let phi : M → Real := fun y => Real.log (1 + 2 * energy y)
  have henergyOn : ContMDiffOn I (modelWithCornersSelf Real Real) ∞ energy B.dom := by
    have hinv := B.inv_contMDiffOn
    let e : E →L[Real] TangentSpace I O :=
      (tangentSpaceModelContinuousLinearEquiv (I := I) O).symm.toContinuousLinearMap
    have he : ContMDiffOn I (modelWithCornersSelf Real (TangentSpace I O)) ∞
        (fun y : M => e (B.inv y)) B.dom :=
      contMDiffOn_const.clm_apply hinv
    have hinner : ContMDiffOn I (modelWithCornersSelf Real Real) ∞
        (fun y : M => g.inner O (e (B.inv y)) (e (B.inv y))) B.dom :=
      (contMDiffOn_const.clm_apply he).clm_apply he
    have henergy' : ContMDiffOn I (modelWithCornersSelf Real Real) ∞
        (fun y : M => (1 / 2 : Real) *
          g.inner O (e (B.inv y)) (e (B.inv y))) B.dom :=
      contMDiffOn_const.mul hinner
    refine henergy'.congr ?_
    intro y hy
    simp only [energy, Exponential.Inverse.branchEnergy]
    rfl
  have henergyO : energy O = 0 := by
    simp only [energy, Exponential.Inverse.branchEnergy, hBinvO]
    norm_num
  have hinsideOn : ContMDiffOn I (modelWithCornersSelf Real Real) ∞
      (fun y : M => 1 + 2 * energy y) B.dom :=
    contMDiffOn_const.add (contMDiffOn_const.mul henergyOn)
  have hinsideO : 1 + 2 * energy O ≠ 0 := by rw [henergyO]; norm_num
  have hphiO : ContMDiffAt I (modelWithCornersSelf Real Real) ∞ phi O := by
    exact (Real.contDiffAt_log.2 hinsideO).comp_contMDiffAt
      (x := O) (hinsideOn.contMDiffAt (B.hom.open_target.mem_nhds hOdom))
  have hupper : ∀ᶠ y in nhds O,
      Real.log (1 + (riemannianEDistOf (I := I) g O y).toReal ^ 2) ≤ phi y := by
    filter_upwards [B.hom.open_target.mem_nhds hOdom] with y hy
    have hed := B.edist_le_radius hy
    have hr_nonneg : 0 ≤ Exponential.Inverse.branchRadius (I := I) g B y := Real.sqrt_nonneg _
    have hreal : (riemannianEDist I O y).toReal ≤
        Exponential.Inverse.branchRadius (I := I) g B y := by
      have := ENNReal.toReal_mono (by simp) hed
      simpa only [ENNReal.toReal_ofReal hr_nonneg] using this
    have hsquare : (riemannianEDist I O y).toReal ^ 2 ≤ 2 * energy y := by
      have hs : (riemannianEDist I O y).toReal ^ 2 ≤
          Exponential.Inverse.branchRadius (I := I) g B y ^ 2 := by
        nlinarith [(ENNReal.toReal_nonneg :
          0 ≤ (riemannianEDist I O y).toReal)]
      have hradiusSq : Exponential.Inverse.branchRadius (I := I) g B y ^ 2 = 2 * energy y := by
        simp only [Exponential.Inverse.branchRadius, energy, Exponential.Inverse.branchEnergy]
        rw [Real.sq_sqrt]
        · ring
        · exact DifferentialGeometry.metric_inner_self_nonneg (I := I) g O _
      rwa [hradiusSq] at hs
    apply Real.log_le_log (by positivity)
    change 1 + (riemannianEDist I O y).toReal ^ 2 ≤ 1 + 2 * energy y
    linarith
  have hphi_value : phi O = 0 := by
    simp only [phi, henergyO]
    norm_num
  have hpsi_value : Real.log
      (1 + (riemannianEDistOf (I := I) g O O).toReal ^ 2) = 0 := by
    rw [riemannianEDistOf_self]
    norm_num
  have hphi_eventually : ∀ᶠ y in nhds O,
      MDifferentiableAt I (modelWithCornersSelf Real Real) phi y := by
    have hphiOn : ContMDiffOn I (modelWithCornersSelf Real Real) ∞ phi
        (B.dom ∩ {y | 0 < 1 + 2 * energy y}) := by
      intro y hy
      exact (Real.contDiffAt_log.2 hy.2.ne').contMDiffAt.comp_contMDiffWithinAt y
        (hinsideOn.mono inter_subset_left y hy)
    have hmem : O ∈ B.dom ∩ {y | 0 < 1 + 2 * energy y} := by
      refine ⟨hOdom, ?_⟩
      change 0 < 1 + 2 * energy O
      rw [henergyO]
      norm_num
    have hopen : IsOpen (B.dom ∩ {y | 0 < 1 + 2 * energy y}) := by
      exact hinsideOn.continuousOn.isOpen_inter_preimage
        B.hom.open_target isOpen_Ioi
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact ((hphiOn y hy).contMDiffAt
      (hopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hgrad_phi : MDifferentiableAt I (I.prod (modelWithCornersSelf Real E))
      (T% fun y : M => gradientFun (I := I) g phi y) O :=
    (gradientFun_contMDiffAt (I := I) g hphiO).mdifferentiableAt (by simp)
  have hlocalMin : IsLocalMin phi O := by
    filter_upwards [hupper] with y hy
    rw [hphi_value]
    exact le_trans (Real.log_nonneg (by norm_num)) hy
  have hgrad_zero : gradientFun (I := I) g phi O = 0 :=
    gradientFun_eq_zero_of_isLocalMin (I := I) g hlocalMin
      (hphiO.mdifferentiableAt (by simp))
  refine ⟨phi, hphiO, ?_, hupper, hphi_eventually, hgrad_phi, ?_, ?_⟩
  · change phi O = Real.log
      (1 + (riemannianEDistOf (I := I) g O O).toReal ^ 2)
    rw [hphi_value, hpsi_value]
  · rw [hgrad_zero]
    simp
  · exact le_abs_self _

def isWeightedDistanceUpperSupport
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (σ : Real) (O x : M) (r C : Real) (rho : M → Real) : Prop :=
  ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
    rho x = r ∧
    (∀ᶠ y in 𝓝 x, (riemannianEDistOf (I := I) g O y).toReal ≤ rho y) ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
    MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g rho y) x ∧
    g.inner x (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x) = 1 ∧
    laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
        g.inner x (gradFun (I := I) g f x)
          (gradientFun (I := I) g rho x) ≤ C - σ / 2 * r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem exists_local_soliton_control
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hcomplete : RiemannianMetricComplete (I := I) g) (O : M) :
    ∃ q B : Real, 0 ≤ q ∧ 0 ≤ B ∧
      (0 < Module.finrank Real E - 1 →
        ∀ y : M,
          riemannianEDistOf (I := I) g O y ≤ ENNReal.ofReal 4 →
            ∀ v : TangentSpace I y,
              -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
                  g.inner y v v ≤ ricciTensor (I := I) g y v v) ∧
      (∀ y : M,
        riemannianEDistOf (I := I) g O y ≤ ENNReal.ofReal 4 →
          Real.sqrt (normGradSqFun (I := I) g f y) ≤ B) := by
  classical
  let K : Set M := {y : M |
    riemannianEDistOf (I := I) g O y ≤ ENNReal.ofReal 4}
  let A : M → Real := fun y =>
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
      (metricRm04 (I := I) (M := M) g y))
  let G : M → Real := fun y =>
    Real.sqrt (normGradSqFun (I := I) g f y)
  have hK : IsCompact K :=
    RiemannianMetricComplete.closedEBall_isCompact (I := I) hcomplete O 4
  have hOK : O ∈ K := by
    dsimp only [K]
    change riemannianEDistOf (I := I) g O O ≤ ENNReal.ofReal 4
    rw [riemannianEDistOf_self]
    exact bot_le
  have hA : Continuous A := by
    exact Real.continuous_sqrt.comp
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) g
        (metricRm04 (I := I) (M := M) g))
  have hG : Continuous G := by
    exact Real.continuous_sqrt.comp
      (normGradSqFun_continuous (I := I) g f.contMDiff)
  obtain ⟨a, haK, ha⟩ := hK.exists_isMaxOn ⟨O, hOK⟩ hA.continuousOn
  obtain ⟨b, hbK, hb⟩ := hK.exists_isMaxOn ⟨O, hOK⟩ hG.continuousOn
  let Rm : Real := A a
  let B : Real := G b
  let q : Real := (Module.finrank Real E : Real) ^ 2 * Rm + 1
  have hRm : 0 ≤ Rm := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hq : 0 ≤ q := by
    dsimp only [q]
    positivity
  refine ⟨q, B, hq, hB, ?_, ?_⟩
  · intro hd y hy v
    have hyK : y ∈ K := hy
    have hAy : A y ≤ Rm := ha hyK
    have hlocal := ricciLowerAt_of_rm (I := I) g hAy v
    have hdR : (1 : Real) ≤ ((Module.finrank Real E - 1 : Nat) : Real) := by
      exact_mod_cast hd
    have hnRm : 0 ≤ (Module.finrank Real E : Real) ^ 2 * Rm :=
      mul_nonneg (sq_nonneg _) hRm
    have hcoef :
        (Module.finrank Real E : Real) ^ 2 * Rm ≤
          ((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2 := by
      dsimp only [q]
      nlinarith
    have hinner := DifferentialGeometry.metric_inner_self_nonneg (I := I) g y v
    have hmul := mul_le_mul_of_nonneg_right hcoef hinner
    apply le_trans _ hlocal
    calc
      -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) * g.inner y v v =
          -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2 *
            g.inner y v v) := by ring
      _ ≤ -((Module.finrank Real E : Real) ^ 2 * Rm * g.inner y v v) :=
        neg_le_neg hmul
      _ = -((Module.finrank Real E : Real) ^ 2 * Rm) * g.inner y v v := by ring
  · intro y hy
    exact hb hy

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem gradientRicciSoliton_weightedMean_antitone
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (f : C^∞⟮I, M; Real⟯) (σ : Real)
    (hsol : gradientRicciSoliton (I := I) g f σ)
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I tail.splitPoint)
    (hv : LinearIndependent Real v)
    (hperp : ∀ i, g.inner tail.splitPoint tail.endpointVector (v i) = 0)
    {s : Real} (hs : 0 < s) :
    let γ : Real → M :=
      Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector
    let V := fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
    let ell := Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector)
    AntitoneOn
      (fun t => curveMean (I := I) g γ V t - deriv (f ∘ γ) t +
        σ / 2 * ell ^ 2 * t) (Set.Icc s 1) := by
  classical
  dsimp only
  let γ : Real → M :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector
  let V : Fin (Module.finrank Real E - 1) → ∀ t, TangentSpace I (γ t) :=
    fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
  let ell : Real := Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector)
  let z : Real → Real := fun t =>
    curveMean (I := I) g γ V t - deriv (f ∘ γ) t +
      σ / 2 * ell ^ 2 * t
  have hell : 0 < ell := by
    dsimp only [ell]
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  have hγInf : ContMDiff 𝓘(Real, Real) I ∞ γ :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm tail.splitPoint tail.endpointVector
  have hfγM : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) ∞ (f ∘ γ) :=
    f.contMDiff.comp hγInf
  have hfγ : ContDiff Real ∞ (f ∘ γ) :=
    contMDiff_iff_contDiff.mp hfγM
  have hspeed : ∀ t : Real,
      g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) = ell ^ 2 := by
    intro t
    calc
      g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) =
          g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm tail.splitPoint tail.endpointVector t
      _ = ell ^ 2 := (Real.sq_sqrt
        (DifferentialGeometry.metric_inner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)).symm
  have hderiv : ∀ t ∈ Set.Ioo (0 : Real) tail.conjugateScale,
      HasDerivAt z
          (-Matrix.trace ((curveShape (I := I) g γ V t) ^ 2)) t ∧
        0 ≤ Matrix.trace ((curveShape (I := I) g γ V t) ^ 2) := by
    intro t ht
    have hγt : ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t :=
      hγInf.contMDiffAt.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hVdiff : ∀ i,
        DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
      intro i
      simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) t).1
    have hDVdiff : ∀ i,
        DifferentiableAt Real
          (chartRepAt (I := I) γ
            (fun a => covDerivAlong (I := I) g γ (V i) a) t) t := by
      intro i
      simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) t).2
    have hVperp : ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
      intro i
      simpa only [γ, V] using
        Comparison.Volume.Bishop.intrinsicJacobi_perp_ne
          (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
          ht.1.ne' (hperp i)
    have hDVperp : ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t)
          (covDerivAlong (I := I) g γ (V i) t) = 0 := by
      intro i
      simpa only [γ, V] using
        intrinsicJacobi_dperp
          (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)
          ht.1.ne' (hperp i)
    have hLI : LinearIndependent Real fun i => V i t := by
      simpa only [γ, V] using
        intrinsicJacobi_linearIndependent_of_not_conj
          (I := I) g hEnorm tail.splitPoint tail.endpointVector v hv ht.1.ne'
            (tail.no_conjugate t ht)
    have hW : ∀ i j, jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
      intro i j
      exact wronskian_eq_zero (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
        g γ (V i) (V j)
        (hγInf.of_le
          (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) a).1)
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v j) a).1)
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i) a).2)
        (fun a _ => by simpa only [γ, V] using
          (intrinsicJacobi_diff (I := I) g hEnorm tail.splitPoint tail.endpointVector (v j) a).2)
        (fun a _ => by
          change IsJacobiAt (I := I) g
            (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector)
            (intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v i)) a
          exact intrinsic_jacobi
            (I := I) g hEnorm tail.splitPoint (tail.endpointVector : E) (v i : E) a)
        (fun a _ => by
          change IsJacobiAt (I := I) g
            (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector)
            (intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (v j)) a
          exact intrinsic_jacobi
            (I := I) g hEnorm tail.splitPoint (tail.endpointVector : E) (v j : E) a)
        (by simp [V]) (by simp [V]) t ⟨ht.1.le, ht.2.le⟩
    have hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t := by
      intro i
      exact intrinsic_jacobi
        (I := I) g hEnorm tail.splitPoint (tail.endpointVector : E) (v i : E) t
    have hspeedPos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by
      rw [hspeed]
      positivity
    obtain ⟨e, heON, heperp⟩ :=
      Comparison.Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t) (curveVelocity (I := I) γ t) hspeedPos
    have hmean := hasDerivAt_mean_perp (I := I) (n := (2 : WithTop ℕ∞))
      (by norm_num) g γ V t (curveVelocity (I := I) γ t) (by simp)
      hspeedPos hVperp hDVperp hγt hVdiff hDVdiff hLI hW hJ
    have hcurv := curvTrace_eq_ricci (I := I) g γ V t
      (curveVelocity (I := I) γ t) rfl (by simp) hspeedPos hVperp hLI
      e heON heperp
    have hshape := mean_sq_le_shape (I := I) g γ V t
      (curveVelocity (I := I) γ t) (by simp) hspeedPos hVperp hDVperp hLI hW
      e heON heperp
    have hshapeNonneg :
        0 ≤ Matrix.trace ((curveShape (I := I) g γ V t) ^ 2) := by
      by_cases hd0 : Module.finrank Real E - 1 = 0
      · let _ : IsEmpty (Fin (Module.finrank Real E - 1)) := by
          rw [hd0]
          exact Fin.isEmpty
        simp only [Matrix.trace, Finset.sum_of_isEmpty]
        exact le_rfl
      · have hd : 0 < Module.finrank Real E - 1 := Nat.pos_of_ne_zero hd0
        have hdR : (0 : Real) < ((Module.finrank Real E - 1 : Nat) : Real) := by
          exact_mod_cast hd
        nlinarith [sq_nonneg (curveMean (I := I) g γ V t)]
    have hpotSecond := Comparison.Hessian.deriv2_comp_geo (I := I) g f.contMDiff hγInf
      (Exponential.Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) t
    change (deriv^[2] (f ∘ γ)) t =
      hessFun (I := I) g f (γ t)
        (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) at hpotSecond
    have hpotDeriv : HasDerivAt (deriv (f ∘ γ))
        ((deriv^[2] (f ∘ γ)) t) t := by
      have hfγ2 : ContDiff Real 2 (f ∘ γ) := hfγ.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
      exact (hfγ2.differentiable_deriv_two t).hasDerivAt
    have hlin : HasDerivAt (fun a : Real => σ / 2 * ell ^ 2 * a)
        (σ / 2 * ell ^ 2) t := by
      exact hasDerivAt_const_mul (x := t) (σ / 2 * ell ^ 2)
    have hz := (hmean.sub hpotDeriv).add hlin
    refine ⟨hz.congr_deriv ?_, hshapeNonneg⟩
    · rw [hcurv, hpotSecond]
      have hsolt := hsol (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t)
      rw [hspeed] at hsolt
      linarith
  have hderivIcc : ∀ t ∈ Set.Icc s 1,
      HasDerivAt z (-Matrix.trace ((curveShape (I := I) g γ V t) ^ 2)) t := by
    intro t ht
    exact (hderiv t ⟨hs.trans_le ht.1, ht.2.trans_lt tail.one_lt_conjugateScale⟩).1
  have hcont : ContinuousOn z (Set.Icc s 1) := by
    intro t ht
    exact (hderivIcc t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn Real z (interior (Set.Icc s 1)) := by
    intro t ht
    exact (hderivIcc t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s 1) hcont hdiff
    (fun t ht => by
      rw [(hderivIcc t (interior_subset ht)).deriv]
      exact neg_nonpos.mpr
        (hderiv t ⟨hs.trans_le (interior_subset ht).1,
          (interior_subset ht).2.trans_lt tail.one_lt_conjugateScale⟩).2)
  simpa only [z] using hanti

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem gradientRicciSoliton_exists_weightedDistanceUpperSupport
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (σ : Real) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (O : M) :
    ∃ C : Real, ∀ x : M,
      3 ≤ (riemannianEDistOf (I := I) g O x).toReal →
        ∃ rho : M → Real,
          isWeightedDistanceUpperSupport (I := I) g f σ O x
            (riemannianEDistOf (I := I) g O x).toReal C rho := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro y v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  obtain ⟨q, B, hq, hB, hRic, hGrad⟩ :=
    exists_local_soliton_control (I := I) g f hcomplete O
  let d : Real := ((Module.finrank Real E - 1 : Nat) : Real)
  let C : Real := d + d * q + B + σ
  refine ⟨C, ?_⟩
  intro x hx
  let r : Real := (riemannianEDistOf (I := I) g O x).toReal
  have hr : 0 < r := by
    dsimp only [r]
    linarith
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) :=
    Exponential.riemannianEDist_ne_top (I := I) O x
  obtain ⟨u, hexp, hlen⟩ :=
    Exponential.minExp_of_ne_top (I := I) g hEnorm O x hfin
  have hr_eq : (riemannianEDist I O x).toReal = r := by
    rfl
  have hlen' : Real.sqrt (g.inner O u u) = r := hlen.trans hr_eq
  have hs₀ : 0 < 1 / r := by positivity
  have hs₀half : 1 / r ≤ (1 : Real) / 2 := by
    apply (div_le_div_iff₀ hr (by norm_num : (0 : Real) < 2)).2
    linarith
  obtain ⟨tail, hleft, hell⟩ :=
    exists_calabiTail_fraction (I := I) g hEnorm u hexp hlen' hr hr_eq.symm
      (1 / r) hs₀ hs₀half
  have hleft_one : tail.initialLength = 1 := by
    rw [hleft]
    field_simp [hr.ne']
  have hell_sub : tail.terminalLength = r - 1 := by
    rw [hell]
    field_simp [hr.ne']
  have hell_two : 2 ≤ tail.terminalLength := by
    rw [hell_sub]
    linarith
  let γ : Real → M :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector
  let s : Real := 1 / tail.terminalLength
  let b : Real := 2 / tail.terminalLength
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  have hsb : s < b := by
    dsimp only [s, b]
    exact (div_lt_div_iff_of_pos_right tail.terminalLength_pos).2 (by norm_num)
  have hb_one : b ≤ 1 := by
    dsimp only [b]
    apply (div_le_iff₀ tail.terminalLength_pos).2
    simpa only [one_mul] using hell_two
  have hs_one : s ≤ 1 := by
    exact hsb.le.trans hb_one
  have hb_tail : b < tail.conjugateScale := hb_one.trans_lt tail.one_lt_conjugateScale
  have hball : ∀ t ∈ Set.Icc (0 : Real) b,
      riemannianEDistOf (I := I) g O (γ t) ≤ ENNReal.ofReal 4 := by
    intro t ht
    have hellt : 0 ≤ tail.terminalLength * t :=
      mul_nonneg tail.terminalLength_pos.le ht.1
    have hdist :=
      Exponential.intrinsicGeodesic_riemannianEDist_le
        (I := I) g hEnorm tail.splitPoint tail.endpointVector
          (s := (0 : Real)) (t := t) ht.1
    have hseg :
        riemannianEDist I tail.splitPoint (γ t) ≤
          ENNReal.ofReal (tail.terminalLength * t) := by
      rw [Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm tail.splitPoint tail.endpointVector] at hdist
      simpa only [γ, tail.endpointVector_norm, sub_zero] using hdist
    have hellb : tail.terminalLength * b = 2 := by
      dsimp only [b]
      field_simp [tail.terminalLength_pos.ne']
    have hmul : tail.terminalLength * t ≤ 2 := by
      calc
        tail.terminalLength * t ≤ tail.terminalLength * b :=
          mul_le_mul_of_nonneg_left ht.2 tail.terminalLength_pos.le
        _ = 2 := hellb
    have hreal : tail.initialLength + tail.terminalLength * t ≤ 4 := by
      rw [hleft_one]
      linarith
    change riemannianEDist I O (γ t) ≤ ENNReal.ofReal 4
    calc
      riemannianEDist I O (γ t) ≤
          riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint (γ t) :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal (tail.terminalLength * t) :=
        add_le_add tail.initial_edist.le hseg
      _ = ENNReal.ofReal (tail.initialLength + tail.terminalLength * t) :=
        (ENNReal.ofReal_add tail.initialLength_nonneg hellt).symm
      _ ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal hreal
  have hu_pos : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  have hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm tail.splitPoint
        ((t • tail.endpointVector : TangentSpace I tail.splitPoint) : E) := by
    intro t ht
    exact tail.no_conjugate t ⟨ht.1, ht.2.trans hb_tail⟩
  have hRicSeed : 0 < Module.finrank Real E - 1 →
      ∀ t ∈ Set.Ioo (0 : Real) b,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (γ t) (curveVelocity (I := I) γ t)
              (curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t) := by
    intro hd t ht
    exact hRic hd (γ t) (hball t ⟨ht.1.le, ht.2.le⟩)
      (curveVelocity (I := I) γ t)
  obtain ⟨w, hwLI, hwperp, hmean⟩ :=
    Bishop.exists_intrMean_at_on (I := I) g hEnorm tail.splitPoint tail.endpointVector q s b
      hq hs hsb hu_pos hno hRicSeed
  dsimp only at hmean
  rw [tail.endpointVector_norm] at hmean
  have hsell : s * tail.terminalLength = 1 := by
    dsimp only [s]
    field_simp [tail.terminalLength_pos.ne']
  have hmean' :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) s /
          tail.terminalLength ≤ d + d * q := by
    dsimp only [d]
    rw [hsell, div_one] at hmean
    exact hmean
  have hmeanRaw :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) s ≤
        (d + d * q) * tail.terminalLength :=
    (div_le_iff₀ tail.terminalLength_pos).1 hmean'
  have hγInf : ContMDiff 𝓘(Real, Real) I ∞ γ :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm tail.splitPoint tail.endpointVector
  have hderivSeed :=
    Comparison.Hessian.deriv_comp_eq_inner_grad_velocity (I := I) g f.contMDiff hγInf s
  change deriv (f ∘ γ) s =
    g.inner (γ s) (gradFun (I := I) g f (γ s))
      (curveVelocity (I := I) γ s) at hderivSeed
  have hspeedSeed :
      Real.sqrt (g.inner (γ s) (curveVelocity (I := I) γ s)
        (curveVelocity (I := I) γ s)) = tail.terminalLength := by
    have hspeed :=
      Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm tail.splitPoint tail.endpointVector s
    change g.inner (γ s) (curveVelocity (I := I) γ s)
      (curveVelocity (I := I) γ s) = g.inner tail.splitPoint tail.endpointVector tail.endpointVector at hspeed
    rw [hspeed, tail.endpointVector_norm]
  have hcs := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt (I := I) g (γ s)
    (gradFun (I := I) g f (γ s)) (curveVelocity (I := I) γ s)
  change |g.inner (γ s) (gradFun (I := I) g f (γ s))
      (curveVelocity (I := I) γ s)| ≤
    Real.sqrt (normGradSqFun (I := I) g f (γ s)) *
      Real.sqrt (g.inner (γ s) (curveVelocity (I := I) γ s)
        (curveVelocity (I := I) γ s)) at hcs
  rw [← hderivSeed, hspeedSeed] at hcs
  have hgradSeed : Real.sqrt (normGradSqFun (I := I) g f (γ s)) ≤ B :=
    hGrad (γ s) (hball s ⟨hs.le, hsb.le⟩)
  have hderivAbs : |deriv (f ∘ γ) s| ≤ B * tail.terminalLength :=
    hcs.trans (mul_le_mul_of_nonneg_right hgradSeed tail.terminalLength_pos.le)
  have hpotRaw : -deriv (f ∘ γ) s ≤ B * tail.terminalLength :=
    (neg_le_abs _).trans hderivAbs
  have hanti :=
    gradientRicciSoliton_weightedMean_antitone
      (I := I) g hEnorm f σ hsol tail w hwLI hwperp hs
  dsimp only at hanti
  rw [tail.endpointVector_norm] at hanti
  have htransport := hanti ⟨le_rfl, hs_one⟩ ⟨hs_one, le_rfl⟩ hs_one
  have hseedSigma : σ / 2 * tail.terminalLength ^ 2 * s = σ / 2 * tail.terminalLength := by
    calc
      σ / 2 * tail.terminalLength ^ 2 * s =
          σ / 2 * tail.terminalLength * (s * tail.terminalLength) := by ring
      _ = σ / 2 * tail.terminalLength := by rw [hsell, mul_one]
  dsimp only at htransport
  rw [mul_one, hseedSigma] at htransport
  change curveMean (I := I) g γ
      (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) 1 -
        deriv (f ∘ γ) 1 + σ / 2 * tail.terminalLength ^ 2 ≤
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) s -
        deriv (f ∘ γ) s + σ / 2 * tail.terminalLength at htransport
  have hendpointEll :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) 1 -
          deriv (f ∘ γ) 1 ≤
        (d + d * q + B + σ / 2 - σ / 2 * tail.terminalLength) * tail.terminalLength := by
    nlinarith
  have hendpointRaw :
      curveMean (I := I) g γ
          (fun i => intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) 1 -
          deriv (f ∘ γ) 1 ≤
        C * tail.terminalLength - σ / 2 * r * tail.terminalLength := by
    calc
      _ ≤ (d + d * q + B + σ / 2 - σ / 2 * tail.terminalLength) * tail.terminalLength :=
        hendpointEll
      _ = C * tail.terminalLength - σ / 2 * r * tail.terminalLength := by
        dsimp only [C]
        rw [hell_sub]
        ring
  obtain ⟨hrho_inf, hrho_x, hupper, hrho_ev, hrho_grad,
      hgrad_norm, hlap_eq⟩ :=
    calabi_support_of_tail_of_frame (I := I) g hEnorm tail w hwLI hwperp
  let rho : M → Real := fun y =>
    tail.initialLength + Exponential.Inverse.branchRadius (I := I) g tail.branch y
  have hinner_eq := tail.inner_grad_support_eq_deriv f
  have hweighted :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
          g.inner x (gradFun (I := I) g f x)
            (gradientFun (I := I) g rho x) ≤ C - σ / 2 * r := by
    rw [hlap_eq, hinner_eq]
    rw [← sub_div]
    apply (div_le_iff₀ tail.terminalLength_pos).2
    calc
      _ ≤ C * tail.terminalLength - σ / 2 * r * tail.terminalLength := hendpointRaw
      _ = (C - σ / 2 * r) * tail.terminalLength := by ring
  refine ⟨rho, hrho_inf, ?_, ?_, hrho_ev, hrho_grad,
    hgrad_norm, ?_⟩
  · simpa only [r] using hrho_x
  · simpa only [riemannianEDistOf] using hupper
  · simpa only [r] using hweighted

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem gradientRicciSoliton_exists_weightedLogDistanceUpperSupport
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (sigma : Real) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma) (O : M) :
    ∃ A B : Real, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x : M, ∃ phi : M → Real,
        isWeightedLaplacianUpperSupportAt (I := I) g f
          (fun y => Real.log
            (1 + (riemannianEDistOf (I := I) g O y).toReal ^ 2))
          x A B phi := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro y v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  obtain ⟨C, hfar⟩ :=
    gradientRicciSoliton_exists_weightedDistanceUpperSupport
      (I := I) g f sigma hcomplete hsol O
  obtain ⟨q, G, hq, hG, hRic, hGrad⟩ :=
    exists_local_soliton_control (I := I) g f hcomplete O
  obtain ⟨phiO, hbase⟩ :=
    exists_log_one_add_sq_distance_base_support (I := I) g hcomplete f O
  let d : Real := ((Module.finrank Real E - 1 : Nat) : Real)
  let baseBound : Real :=
    |laplacian (I := I) (leviCivitaConnection (I := I) g) g phiO O -
      g.inner O (gradFun (I := I) g f O)
        (gradientFun (I := I) g phiO O)|
  let radialBound : Real :=
    4 * d + d * q + G + |C| + |sigma| + 2
  let B : Real := radialBound + baseBound
  have hd : 0 ≤ d := by
    dsimp only [d]
    positivity
  have hbaseBound : 0 ≤ baseBound := by
    dsimp only [baseBound]
    positivity
  have hradialBound : 0 ≤ radialBound := by
    dsimp only [radialBound]
    positivity
  have hB : 0 ≤ B := add_nonneg hradialBound hbaseBound
  have hcoef_le_one : ∀ s : Real, 2 * s / (1 + s ^ 2) ≤ 1 := by
    intro s
    apply (div_le_iff₀ (by positivity : (0 : Real) < 1 + s ^ 2)).2
    nlinarith [sq_nonneg (s - 1)]
  have hsecond_le_two : ∀ s : Real,
      2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2 ≤ 2 := by
    intro s
    apply (div_le_iff₀
      (sq_pos_of_pos (by positivity : (0 : Real) < 1 + s ^ 2))).2
    nlinarith [sq_nonneg (s ^ 2)]
  have hfar_real : ∀ {s D tau : Real}, 0 ≤ s →
      (2 * s / (1 + s ^ 2)) * (D - tau / 2 * s) +
          2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2 ≤
        |D| + |tau| + 2 := by
    intro s D tau hs
    have hden : 0 < 1 + s ^ 2 := by positivity
    have ha0 : 0 ≤ 2 * s / (1 + s ^ 2) := by positivity
    have ha1 := hcoef_le_one s
    have ht0 : 0 ≤ s ^ 2 / (1 + s ^ 2) := by positivity
    have ht1 : s ^ 2 / (1 + s ^ 2) ≤ 1 := by
      apply (div_le_iff₀ hden).2
      linarith
    have hD : (2 * s / (1 + s ^ 2)) * D ≤ |D| := by
      calc
        (2 * s / (1 + s ^ 2)) * D ≤
            (2 * s / (1 + s ^ 2)) * |D| :=
          mul_le_mul_of_nonneg_left (le_abs_self D) ha0
        _ ≤ 1 * |D| :=
          mul_le_mul_of_nonneg_right ha1 (abs_nonneg D)
        _ = |D| := one_mul _
    have htau : -tau * (s ^ 2 / (1 + s ^ 2)) ≤ |tau| := by
      calc
        -tau * (s ^ 2 / (1 + s ^ 2)) ≤
            |tau| * (s ^ 2 / (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_right (neg_le_abs tau) ht0
        _ ≤ |tau| * 1 :=
          mul_le_mul_of_nonneg_left ht1 (abs_nonneg tau)
        _ = |tau| := mul_one _
    have hsplit :
        (2 * s / (1 + s ^ 2)) * (D - tau / 2 * s) =
          (2 * s / (1 + s ^ 2)) * D -
            tau * (s ^ 2 / (1 + s ^ 2)) := by
      field_simp [hden.ne']
    rw [hsplit]
    linarith [hsecond_le_two s]
  have hsingular : ∀ {s : Real}, 0 < s →
      (2 * s / (1 + s ^ 2)) * (2 * d / s) ≤ 4 * d := by
    intro s hs
    have hden : 0 < 1 + s ^ 2 := by positivity
    have heq : (2 * s / (1 + s ^ 2)) * (2 * d / s) =
        4 * d / (1 + s ^ 2) := by
      field_simp [hs.ne', hden.ne']
      ring
    rw [heq]
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (by norm_num : (0 : Real) ≤ 4) hd]
  refine ⟨1, B, zero_le_one, hB, ?_⟩
  intro x
  by_cases hOx : x = O
  · subst x
    obtain ⟨hphi_inf, hphi_value, hphi_upper, hphi_eventually,
        hgrad_phi, hgrad_bound, hweighted⟩ := hbase
    refine ⟨phiO, hphi_inf, hphi_value, hphi_upper, hphi_eventually,
      hgrad_phi, hgrad_bound, ?_⟩
    calc
      _ ≤ baseBound := hweighted
      _ ≤ B := by
        dsimp only [B]
        linarith
  · let r : Real := (riemannianEDist I O x).toReal
    have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) :=
      Exponential.riemannianEDist_ne_top (I := I) O x
    have hdist_ne : riemannianEDist I O x ≠ 0 := by
      intro hzero
      exact hOx (Exponential.riemannianEDist_eq_zero_imp_eq (I := I) O x hzero).symm
    have hr : 0 < r :=
      ENNReal.toReal_pos hdist_ne hfin
    have hcoef_nonneg : 0 ≤ 2 * r / (1 + r ^ 2) := by positivity
    have hcoef_bound := hcoef_le_one r
    by_cases hlarge : 3 ≤ r
    · obtain ⟨rho, hrho_inf, hrho_value, hrho_upper, hrho_eventually,
          hgrad_rho, hnorm_rho, hweighted_rho⟩ := hfar x hlarge
      have hdistance_eq :
          (riemannianEDistOf (I := I) g O x).toReal = r := by
        rfl
      rw [hdistance_eq] at hweighted_rho
      obtain ⟨phi, hphi_inf, hphi_value, hphi_upper, hphi_eventually,
          hgrad_phi, hgrad_norm, hweighted_phi⟩ :=
        exists_log_one_add_sq_distance_support_data
          (I := I) g f O x r hr rho hrho_inf hrho_value hrho_upper
            hrho_eventually hgrad_rho hnorm_rho
      refine ⟨phi, hphi_inf, hphi_value, hphi_upper, hphi_eventually,
        hgrad_phi, ?_, ?_⟩
      · rw [hgrad_norm]
        exact hcoef_bound
      · rw [hweighted_phi]
        calc
          (2 * r / (1 + r ^ 2)) *
                (laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
                  g.inner x (gradFun (I := I) g f x)
                    (gradientFun (I := I) g rho x)) +
              2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 ≤
              (2 * r / (1 + r ^ 2)) * (C - sigma / 2 * r) +
                2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 :=
            add_le_add
              (mul_le_mul_of_nonneg_left hweighted_rho hcoef_nonneg) le_rfl
          _ ≤ |C| + |sigma| + 2 := hfar_real hr.le
          _ ≤ B := by
            dsimp only [B, radialBound]
            nlinarith [mul_nonneg hd hq]
    · have hsmall : r < 3 := lt_of_not_ge hlarge
      have hR : (riemannianEDist I O x).toReal < 4 := by
        dsimp only [r] at hsmall
        linarith
      have hRicBall : 0 < Module.finrank Real E - 1 →
          ∀ y ∈ Metric.eball O (ENNReal.ofReal 4),
            ∀ w : TangentSpace I y,
              -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
                  g.inner y w w ≤ ricciTensor (I := I) g y w w := by
        intro hdim y hy w
        apply hRic hdim y _ w
        rw [Metric.mem_eball', IsRiemannianManifold.out (I := I) O y] at hy
        simpa only [riemannianEDistOf] using hy.le
      obtain ⟨tail, hreach, hdata⟩ :=
        exists_calabiData_lt (I := I) g hEnorm q hq
          (O := O) (x := x) (R := 4) hRicBall (Ne.symm hOx) hfin hR
      let rho : M → Real := fun y =>
        tail.initialLength + Exponential.Inverse.branchRadius (I := I) g tail.branch y
      change ContMDiffAt I (modelWithCornersSelf Real Real) ∞ rho x ∧
          rho x = r ∧
          (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
          (∀ᶠ y in nhds x,
            MDifferentiableAt I (modelWithCornersSelf Real Real) rho y) ∧
          MDifferentiableAt I (I.prod (modelWithCornersSelf Real E))
            (T% fun y : M => gradientFun (I := I) g rho y) x ∧
          g.inner x (gradientFun (I := I) g rho x)
              (gradientFun (I := I) g rho x) = 1 ∧
          laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x ≤
            2 * d / r + d * q at hdata
      obtain ⟨hrho_inf, hrho_value, hrho_upper, hrho_eventually,
        hgrad_rho, hnorm_rho, hlap_rho⟩ := hdata
      have hx4 : riemannianEDistOf (I := I) g O x ≤ ENNReal.ofReal 4 := by
        apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp
        rw [ENNReal.toReal_ofReal (by norm_num : (0 : Real) ≤ 4)]
        dsimp only [r] at hsmall
        linarith
      have hcs := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt (I := I) g x
        (gradFun (I := I) g f x) (gradientFun (I := I) g rho x)
      change |g.inner x (gradFun (I := I) g f x)
          (gradientFun (I := I) g rho x)| ≤
        Real.sqrt (normGradSqFun (I := I) g f x) *
          Real.sqrt (g.inner x (gradientFun (I := I) g rho x)
            (gradientFun (I := I) g rho x)) at hcs
      rw [hnorm_rho, Real.sqrt_one, mul_one] at hcs
      have hinner_rho :
          -g.inner x (gradFun (I := I) g f x)
              (gradientFun (I := I) g rho x) ≤ G :=
        (neg_le_abs _).trans (hcs.trans (hGrad x hx4))
      have hweighted_rho :
          laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
              g.inner x (gradFun (I := I) g f x)
                (gradientFun (I := I) g rho x) ≤
            2 * d / r + d * q + G := by
        linarith
      obtain ⟨phi, hphi_inf, hphi_value, hphi_upper, hphi_eventually,
          hgrad_phi, hgrad_norm, hweighted_phi⟩ :=
        exists_log_one_add_sq_distance_support_data
          (I := I) g f O x r hr rho hrho_inf hrho_value hrho_upper
            hrho_eventually hgrad_rho hnorm_rho
      have hrest_nonneg : 0 ≤ d * q + G :=
        add_nonneg (mul_nonneg hd hq) hG
      have hrest :
          (2 * r / (1 + r ^ 2)) * (d * q + G) ≤ d * q + G := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoef_bound hrest_nonneg
      refine ⟨phi, hphi_inf, hphi_value, hphi_upper, hphi_eventually,
        hgrad_phi, ?_, ?_⟩
      · rw [hgrad_norm]
        exact hcoef_bound
      · rw [hweighted_phi]
        calc
          (2 * r / (1 + r ^ 2)) *
                (laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
                  g.inner x (gradFun (I := I) g f x)
                    (gradientFun (I := I) g rho x)) +
              2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 ≤
              (2 * r / (1 + r ^ 2)) * (2 * d / r + d * q + G) +
                2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 :=
            add_le_add
              (mul_le_mul_of_nonneg_left hweighted_rho hcoef_nonneg) le_rfl
          _ = (2 * r / (1 + r ^ 2)) * (2 * d / r) +
                (2 * r / (1 + r ^ 2)) * (d * q + G) +
                  2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 := by ring
          _ ≤ 4 * d + (d * q + G) + 2 :=
            add_le_add (add_le_add (hsingular hr) hrest) (hsecond_le_two r)
          _ ≤ B := by
            dsimp only [B, radialBound]
            nlinarith [abs_nonneg C, abs_nonneg sigma, hbaseBound]

private theorem cutoff_rhs_bound
    {T r C sigma : Real}
    (hT : 1 ≤ T) (hr : 0 ≤ r) (hrT : r < T) :
    4 * (T ^ 2 - r ^ 2) * r * C + 4 * (T ^ 2 - r ^ 2) + 24 * r ^ 2 -
        sigma * ((T ^ 2 - r ^ 2) ^ 2 +
          2 * (T ^ 2 - r ^ 2) * r ^ 2) ≤
      (4 * |C| + 28 + max 0 (-sigma)) * T ^ 4 := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hrle : r ≤ T := hrT.le
  have hr2 : r ^ 2 ≤ T ^ 2 := by nlinarith
  have hh : 0 ≤ T ^ 2 - r ^ 2 := sub_nonneg.mpr hr2
  have hhT : T ^ 2 - r ^ 2 ≤ T ^ 2 := by nlinarith [sq_nonneg r]
  have hrT3 : (T ^ 2 - r ^ 2) * r ≤ T ^ 3 := by
    calc
      (T ^ 2 - r ^ 2) * r ≤ T ^ 2 * r :=
        mul_le_mul_of_nonneg_right hhT hr
      _ ≤ T ^ 2 * T := mul_le_mul_of_nonneg_left hrle (sq_nonneg T)
      _ = T ^ 3 := by ring
  have hC : C ≤ |C| := le_abs_self C
  have hCr : (T ^ 2 - r ^ 2) * r * C ≤ T ^ 3 * |C| := by
    calc
      (T ^ 2 - r ^ 2) * r * C ≤ (T ^ 2 - r ^ 2) * r * |C| :=
        mul_le_mul_of_nonneg_left hC (mul_nonneg hh hr)
      _ ≤ T ^ 3 * |C| :=
        mul_le_mul_of_nonneg_right hrT3 (abs_nonneg C)
  have hT2T4 : T ^ 2 ≤ T ^ 4 := by nlinarith [sq_nonneg (T ^ 2 - 1)]
  have hr4 : r ^ 4 ≤ T ^ 4 := by nlinarith [sq_nonneg (T ^ 2 - r ^ 2)]
  have hshape :
      (T ^ 2 - r ^ 2) ^ 2 + 2 * (T ^ 2 - r ^ 2) * r ^ 2 =
        T ^ 4 - r ^ 4 := by ring
  have hshape0 : 0 ≤ T ^ 4 - r ^ 4 := sub_nonneg.mpr hr4
  have hsigma :
      -sigma * (T ^ 4 - r ^ 4) ≤ max 0 (-sigma) * T ^ 4 := by
    by_cases hs : 0 ≤ sigma
    · have hleft : -sigma * (T ^ 4 - r ^ 4) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hshape0
      exact hleft.trans (mul_nonneg (le_max_left _ _) (by positivity))
    · have hneg : 0 ≤ -sigma := by linarith
      calc
        -sigma * (T ^ 4 - r ^ 4) ≤ -sigma * T ^ 4 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r]) hneg
        _ ≤ max 0 (-sigma) * T ^ 4 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [hshape]
  nlinarith [mul_nonneg (abs_nonneg C) (by positivity : 0 ≤ T ^ 3)]

private theorem cutoff_scalar_bound
    {n T r R C sigma : Real}
    (hn : 0 < n) (hT : 1 ≤ T) (hr : 0 ≤ r) (hrT : r < T)
    (hR : R < 0)
    (hineq :
      0 ≤ sigma * (T ^ 2 - r ^ 2) ^ 2 * R -
          2 * (T ^ 2 - r ^ 2) ^ 2 * (R ^ 2 / n) +
        R * (-4 * (T ^ 2 - r ^ 2) * r * (C - sigma / 2 * r) +
          8 * r ^ 2 - 4 * (T ^ 2 - r ^ 2)) - 32 * R * r ^ 2) :
    (2 / n) * (-((T ^ 2 - r ^ 2) ^ 2 * R)) ≤
      (4 * |C| + 28 + max 0 (-sigma)) * T ^ 4 := by
  have hr2 : r ^ 2 ≤ T ^ 2 := by nlinarith
  have hh : 0 ≤ T ^ 2 - r ^ 2 := sub_nonneg.mpr hr2
  have hcut := cutoff_rhs_bound (T := T) (r := r) (C := C)
    (sigma := sigma) hT hr hrT
  have hn0 : n ≠ 0 := hn.ne'
  have hlocal :
      (2 / n) * (-((T ^ 2 - r ^ 2) ^ 2 * R)) ≤
        4 * (T ^ 2 - r ^ 2) * r * C + 4 * (T ^ 2 - r ^ 2) +
          24 * r ^ 2 - sigma * ((T ^ 2 - r ^ 2) ^ 2 +
            2 * (T ^ 2 - r ^ 2) * r ^ 2) := by
    field_simp [hn0] at hineq ⊢
    nlinarith
  exact hlocal.trans hcut

open DifferentialGeometry.Geometry.Metric (MetricFiberData)
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent (MetricInverseInBasis)
open DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData (TangentMetricData)
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates (diagonalInvMetric identityInvMetric)
open DifferentialGeometry.Geometry.Metric.TensorInner.Fiber (tangentMetricData)

omit [NeZero (Module.finrank Real E)] [T2Space M] [I.Boundaryless]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
private theorem exists_metric_onFrame
    (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ b : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
        (TangentSpace I x),
      ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : Real) else 0 := by
  classical
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  refine ⟨ob.toBasis, ?_⟩
  intro i j
  have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
    MetricFiberData.toCore_inner D (ob i) (ob j)
  change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
  rw [← TangentMetricData.realizes_inner
    (tangentMetricData (I := I) g x) (ob.toBasis i) (ob.toBasis j)]
  change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← hinner]
  exact ob.inner_eq_ite i j

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [T2Space M]
  [I.Boundaryless] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
private theorem metric_onFrame_inv
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0) :
    MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)) := by
  intro i j
  constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] in
private theorem scalar_sq_div_rank_le_ricci_normSq
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt (I := I) (M := M) g x ^ 2 /
        (Module.finrank Real E : Real) ≤
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
        (metricRicciAt (I := I) (M := M) g x) := by
  classical
  obtain ⟨basis, hON⟩ := exists_metric_onFrame (I := I) g x
  have h := metricTracePair0SAt_sq_le_card_mul_normSq0S
    (I := I) g basis
      (identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x))))
      (metric_onFrame_inv (I := I) g basis hON)
      (metricRicciAt (I := I) (M := M) g x)
  rw [show Module.finrank Real (TangentSpace I x) =
    Module.finrank Real E from rfl] at h
  simp only [Fintype.card_fin] at h
  have hn : (0 : Real) < Module.finrank Real E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  apply (div_le_iff₀ hn).2
  rw [mul_comm]
  simpa only [metricScalarAt_def] using h

private theorem squared_cutoff_hasDerivAt (T t : Real) :
    HasDerivAt (fun s : Real => (T ^ 2 - s ^ 2) ^ 2)
      (-4 * t * (T ^ 2 - t ^ 2)) t := by
  have hinner : HasDerivAt (fun s : Real => T ^ 2 - s ^ 2) (-2 * t) t := by
    convert! (hasDerivAt_const t (T ^ 2)).sub ((hasDerivAt_id t).pow 2) using 1
    dsimp only [id]
    ring
  convert! hinner.pow 2 using 1
  ring

private theorem deriv_deriv_squared_cutoff (T t : Real) :
    deriv (deriv (fun s : Real => (T ^ 2 - s ^ 2) ^ 2)) t =
      8 * t ^ 2 - 4 * (T ^ 2 - t ^ 2) := by
  have hfirst :
      deriv (fun s : Real => (T ^ 2 - s ^ 2) ^ 2) =
        fun s => -4 * s * (T ^ 2 - s ^ 2) := by
    funext s
    exact (squared_cutoff_hasDerivAt T s).deriv
  rw [hfirst]
  have hleft : HasDerivAt (fun s : Real => -4 * s) (-4) t := by
    convert! (hasDerivAt_id t).const_mul (-4) using 1
    ring
  have hright : HasDerivAt (fun s : Real => T ^ 2 - s ^ 2) (-2 * t) t := by
    convert! (hasDerivAt_const t (T ^ 2)).sub ((hasDerivAt_id t).pow 2) using 1
    dsimp only [id]
    ring
  convert! (hleft.mul hright).deriv using 1
  ring

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
private theorem weighted_scalar_cutoff_estimate
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (sigma : Real) (hsol : gradientRicciSoliton (I := I) g f sigma)
    (T r C : Real) (x : M) (rho : M → Real)
    (hT : 1 ≤ T) (hr : 0 ≤ r) (hrT : r < T)
    (hrho_inf : ContMDiffAt I 𝓘(Real, Real) ∞ rho x)
    (hrho_x : rho x = r)
    (hrho_eventually : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) rho y)
    (hgrad_rho : MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g rho y) x)
    (hnorm_rho : g.inner x (gradientFun (I := I) g rho x)
      (gradientFun (I := I) g rho x) = 1)
    (hweighted_rho :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
          g.inner x (gradFun (I := I) g f x)
            (gradientFun (I := I) g rho x) ≤ C - sigma / 2 * r)
    (hRneg : metricScalarAt (I := I) (M := M) g x < 0)
    (hmin : IsLocalMin
      (fun y : M => (T ^ 2 - rho y ^ 2) ^ 2 *
        metricScalarAt (I := I) (M := M) g y) x) :
    (2 / (Module.finrank Real E : Real)) *
        (-((T ^ 2 - r ^ 2) ^ 2 *
          metricScalarAt (I := I) (M := M) g x)) ≤
      (4 * |C| + 28 + max 0 (-sigma)) * T ^ 4 := by
  let R : M → Real := fun y => metricScalarAt (I := I) (M := M) g y
  let outer : Real → Real := fun s => (T ^ 2 - s ^ 2) ^ 2
  let cutoff : M → Real := fun y => outer (rho y)
  let v : M → Real := fun y => cutoff y * R y
  have hR_inf : ContMDiff I 𝓘(Real, Real) ∞ R :=
    metricScalar_smooth (I := I) (M := M) g
  have hcutoff_inf : ContMDiffAt I 𝓘(Real, Real) ∞ cutoff x := by
    exact ((contMDiffAt_const.sub (hrho_inf.pow 2)).pow 2)
  have hcutoff_eventually : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) cutoff y := by
    filter_upwards [hrho_eventually] with y hy
    exact (mdifferentiableAt_const.sub (hy.pow 2)).pow 2
  have hgrad_cutoff : MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g cutoff y) x :=
    (gradientFun_contMDiffAt (I := I) g hcutoff_inf).mdifferentiableAt (by simp)
  have hgrad_R : MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g R y) x :=
    gradientFun_mdiffAt (I := I) g hR_inf x
  have hR_eventually : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) R y :=
    Filter.Eventually.of_forall fun y =>
      hR_inf.mdifferentiableAt (by simp)
  have hv_inf : ContMDiffAt I 𝓘(Real, Real) ∞ v x :=
    hcutoff_inf.mul hR_inf.contMDiffAt
  have hv_mdiff : MDifferentiableAt I 𝓘(Real, Real) v x :=
    hv_inf.mdifferentiableAt (by simp)
  have hv_eventually : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) v y := by
    filter_upwards [hcutoff_eventually, hR_eventually] with y hk hRy
    exact hk.mul hRy
  have hgrad_v : MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g v y) x :=
    (gradientFun_contMDiffAt (I := I) g hv_inf).mdifferentiableAt (by simp)
  have hmetric : IsMetricCompatible (I := I)
      (leviCivitaConnection (I := I) g) g := by
    simpa [leviCivitaConnection] using
      (leviCivitaConnection_isMetricCompatible (I := I) g)
  have hlap_v_nonneg :
      0 ≤ laplacian (I := I) (leviCivitaConnection (I := I) g) g v x :=
    laplacian_nonneg_at_spatial_min_of_metricCompatible
      (I := I) (leviCivitaConnection (I := I) g) g hmetric
        hmin hv_mdiff hv_eventually hgrad_v
  have hgrad_v_zero : gradientFun (I := I) g v x = 0 :=
    gradientFun_eq_zero_of_isLocalMin (I := I) g hmin hv_mdiff
  have houter_diff : Differentiable Real outer :=
    fun t => (squared_cutoff_hasDerivAt T t).differentiableAt
  have houter_deriv_diff : DifferentiableAt Real (deriv outer) r := by
    have hfirst : deriv outer = fun s => -4 * s * (T ^ 2 - s ^ 2) := by
      funext s
      exact (squared_cutoff_hasDerivAt T s).deriv
    rw [hfirst]
    fun_prop
  have hlap_cutoff := laplacian_comp_at (I := I)
    (leviCivitaConnection (I := I) g) g houter_diff
      (hrho_x ▸ houter_deriv_diff) hrho_eventually hgrad_rho
  change laplacian (I := I) (leviCivitaConnection (I := I) g) g cutoff x = _ at hlap_cutoff
  rw [hrho_x, (squared_cutoff_hasDerivAt T _).deriv, deriv_deriv_squared_cutoff,
    hnorm_rho] at hlap_cutoff
  have hgrad_cutoff_eq : gradientFun (I := I) g cutoff x =
      (-4 * r * (T ^ 2 - r ^ 2)) •
        gradientFun (I := I) g rho x := by
    have h := gradientFun_comp (I := I) g
      (houter_diff (rho x))
      (hrho_inf.mdifferentiableAt (by simp))
    change gradientFun (I := I) g cutoff x = _ at h
    rw [hrho_x, (squared_cutoff_hasDerivAt T _).deriv] at h
    exact h
  have hcutoff_x : cutoff x = (T ^ 2 - r ^ 2) ^ 2 := by
    simp only [cutoff, outer, hrho_x]
  have hgrad_product : gradientFun (I := I) g v x =
      cutoff x • gradientFun (I := I) g R x +
        R x • gradientFun (I := I) g cutoff x := by
    exact gradientFun_mul (I := I) g
      (hcutoff_inf.mdifferentiableAt (by simp))
      (hR_inf.mdifferentiableAt (by simp))
  have hgrad_relation :
      cutoff x • gradientFun (I := I) g R x +
        R x • gradientFun (I := I) g cutoff x = 0 := by
    rw [← hgrad_product]
    exact hgrad_v_zero
  have hgap : 0 < T ^ 2 - r ^ 2 := by nlinarith only [hT, hr, hrT]
  have hcutoff_pos : 0 < cutoff x := by
    rw [hcutoff_x]
    positivity
  have hgrad_R_eq : gradientFun (I := I) g R x =
      (-R x / cutoff x) • gradientFun (I := I) g cutoff x := by
    have hscaled : cutoff x • gradientFun (I := I) g R x =
        (-R x) • gradientFun (I := I) g cutoff x :=
      by
        simpa only [neg_smul] using
          eq_neg_of_add_eq_zero_left hgrad_relation
    have h := congrArg (fun w : TangentSpace I x =>
      (cutoff x)⁻¹ • w) hscaled
    simpa [smul_smul, hcutoff_pos.ne', div_eq_mul_inv, mul_comm] using h
  have hgrad_cutoff_norm :
      g.inner x (gradientFun (I := I) g cutoff x)
          (gradientFun (I := I) g cutoff x) =
        (-4 * r * (T ^ 2 - r ^ 2)) ^ 2 := by
    rw [hgrad_cutoff_eq, map_smul, smul_eq_mul,
      g.symm x ((-4 * r * (T ^ 2 - r ^ 2)) •
        gradientFun (I := I) g rho x) (gradientFun (I := I) g rho x),
      map_smul, smul_eq_mul, hnorm_rho]
    ring
  have hcross :
      2 * g.inner x (gradientFun (I := I) g cutoff x)
          (gradientFun (I := I) g R x) = -32 * R x * r ^ 2 := by
    rw [hgrad_R_eq, map_smul, smul_eq_mul, hgrad_cutoff_norm, hcutoff_x]
    field_simp [hgap.ne']
    ring
  have hweighted_cutoff :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g cutoff x -
          g.inner x (gradFun (I := I) g f x)
            (gradientFun (I := I) g cutoff x) =
        (-4 * r * (T ^ 2 - r ^ 2)) *
            (laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
              g.inner x (gradFun (I := I) g f x)
                (gradientFun (I := I) g rho x)) +
          8 * r ^ 2 - 4 * (T ^ 2 - r ^ 2) := by
    rw [hlap_cutoff, hgrad_cutoff_eq, map_smul, smul_eq_mul]
    ring
  have hweighted_R := gradientRicciSoliton_weightedLaplacian_scalar hsol x
  have hbridge := laplacian_levi_eq (I := I) g hR_inf x
  have hweighted_R_local :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g R x -
          g.inner x (gradFun (I := I) g f x)
            (gradientFun (I := I) g R x) =
        sigma * R x - 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
          (metricRicciAt (I := I) (M := M) g x) := by
    change ΔG (I := I) g
        (⟨R, hR_inf⟩ : C^∞⟮I, M; Real⟯) x -
          g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g R x) = _ at hweighted_R
    rw [← hbridge] at hweighted_R
    simpa only [R, Connection.gradient_eq_gradFun] using hweighted_R
  have hlap_product := laplacian_mul_at (I := I)
    (leviCivitaConnection (I := I) g) g hcutoff_eventually hR_eventually
      hgrad_cutoff hgrad_R
  change laplacian (I := I) (leviCivitaConnection (I := I) g) g v x = _ at hlap_product
  have hweighted_product :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g v x -
          g.inner x (gradFun (I := I) g f x)
            (gradientFun (I := I) g v x) =
        cutoff x *
            (laplacian (I := I) (leviCivitaConnection (I := I) g) g R x -
              g.inner x (gradFun (I := I) g f x)
                (gradientFun (I := I) g R x)) +
          R x *
            (laplacian (I := I) (leviCivitaConnection (I := I) g) g cutoff x -
              g.inner x (gradFun (I := I) g f x)
                (gradientFun (I := I) g cutoff x)) +
          2 * g.inner x (gradientFun (I := I) g cutoff x)
            (gradientFun (I := I) g R x) := by
    rw [hlap_product, hgrad_product, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have hweighted_v_nonneg :
      0 ≤ laplacian (I := I) (leviCivitaConnection (I := I) g) g v x -
        g.inner x (gradFun (I := I) g f x)
          (gradientFun (I := I) g v x) := by
    rw [hgrad_v_zero]
    simpa using hlap_v_nonneg
  rw [hweighted_product, hweighted_R_local, hweighted_cutoff,
    hcross, hcutoff_x] at hweighted_v_nonneg
  have hRic := scalar_sq_div_rank_le_ricci_normSq (I := I) g x
  let n : Real := Module.finrank Real E
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  have hk : 0 ≤ (T ^ 2 - r ^ 2) ^ 2 := sq_nonneg _
  have hnorm_term :
      (T ^ 2 - r ^ 2) ^ 2 *
          (sigma * R x - 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
            (metricRicciAt (I := I) (M := M) g x)) ≤
        (T ^ 2 - r ^ 2) ^ 2 *
          (sigma * R x - 2 * (R x ^ 2 / n)) := by
    apply mul_le_mul_of_nonneg_left _ hk
    dsimp only [n]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hRic (by norm_num)) _
  have hcoeff_nonneg :
      0 ≤ R x * (-4 * r * (T ^ 2 - r ^ 2)) := by
    have hcoeff : -4 * r * (T ^ 2 - r ^ 2) ≤ 0 := by
      rw [show -4 * r * (T ^ 2 - r ^ 2) =
        -(4 * r * (T ^ 2 - r ^ 2)) by ring]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hr) hgap.le)
    exact mul_nonneg_of_nonpos_of_nonpos hRneg.le
      hcoeff
  have hrho_term := mul_le_mul_of_nonneg_left hweighted_rho hcoeff_nonneg
  have hafter_norm :
      0 ≤ (T ^ 2 - r ^ 2) ^ 2 *
            (sigma * R x - 2 * (R x ^ 2 / n)) +
          R x *
            ((-4 * r * (T ^ 2 - r ^ 2)) *
                (laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
                  g.inner x (gradFun (I := I) g f x)
                    (gradientFun (I := I) g rho x)) +
              8 * r ^ 2 - 4 * (T ^ 2 - r ^ 2)) +
            -32 * R x * r ^ 2 := by
    exact hweighted_v_nonneg.trans
      (add_le_add (add_le_add hnorm_term le_rfl) le_rfl)
  have hrho_part :
      R x *
          ((-4 * r * (T ^ 2 - r ^ 2)) *
              (laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x -
                g.inner x (gradFun (I := I) g f x)
                  (gradientFun (I := I) g rho x)) +
            8 * r ^ 2 - 4 * (T ^ 2 - r ^ 2)) ≤
        R x *
          ((-4 * r * (T ^ 2 - r ^ 2)) * (C - sigma / 2 * r) +
            8 * r ^ 2 - 4 * (T ^ 2 - r ^ 2)) := by
    nlinarith only [hrho_term]
  have hineq' :
      0 ≤ (T ^ 2 - r ^ 2) ^ 2 *
            (sigma * R x - 2 * (R x ^ 2 / n)) +
          R x *
            ((-4 * r * (T ^ 2 - r ^ 2)) * (C - sigma / 2 * r) +
              8 * r ^ 2 - 4 * (T ^ 2 - r ^ 2)) +
            -32 * R x * r ^ 2 := by
    exact hafter_norm.trans
      (add_le_add (add_le_add le_rfl hrho_part) le_rfl)
  have hineq :
      0 ≤ sigma * (T ^ 2 - r ^ 2) ^ 2 * R x -
          2 * (T ^ 2 - r ^ 2) ^ 2 * (R x ^ 2 / n) +
        R x * (-4 * (T ^ 2 - r ^ 2) * r * (C - sigma / 2 * r) +
          8 * r ^ 2 - 4 * (T ^ 2 - r ^ 2)) - 32 * R x * r ^ 2 := by
    ring_nf at hineq' ⊢
    exact hineq'
  simpa only [R, n] using cutoff_scalar_bound hn hT hr hrT hRneg hineq

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem gradientRicciSoliton_scalar_boundedBelow
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (sigma : Real) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma) (O : M) :
    ∃ m : Real, ∀ x : M,
      m ≤ metricScalarAt (I := I) (M := M) g x := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y u w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  let _ : MetricSpace M :=
    Comparison.HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro y u
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y u
  let _ : ProperSpace M :=
    Comparison.HopfRinow.properSpace_riemMetric
      (I := I) (M := M) hcomplete.complete g hEnorm
  let R : M → Real := fun y => metricScalarAt (I := I) (M := M) g y
  have hRcont : Continuous R :=
    (metricScalar_smooth (I := I) (M := M) g).continuous
  obtain ⟨C, hsupport⟩ :=
    gradientRicciSoliton_exists_weightedDistanceUpperSupport
      (I := I) g f sigma hcomplete hsol O
  have hOcore : O ∈ Metric.closedBall O 3 := by simp
  obtain ⟨q, hqcore, hqmin⟩ :=
    (isCompact_closedBall O 3).exists_isMinOn
      ⟨O, hOcore⟩ hRcont.continuousOn
  let K : Real := min 0 (R q)
  have hK : K ≤ 0 := min_le_left _ _
  have hKcore : ∀ y ∈ Metric.closedBall O 3, K ≤ R y := by
    intro y hy
    exact (min_le_right _ _).trans (hqmin hy)
  let n : Real := Module.finrank Real E
  let D : Real := 4 * |C| + 28 + max 0 (-sigma)
  let m : Real := min (4 * K) (-2 * n * D)
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  refine ⟨m, ?_⟩
  intro p
  by_cases hRp : 0 ≤ R p
  · exact (min_le_left _ _).trans
      ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hK).trans hRp)
  · have hRpneg : R p < 0 := lt_of_not_ge hRp
    let rp : Real := dist O p
    let T : Real := 2 * (rp + 3)
    let F : M → Real := fun y =>
      (T ^ 2 - dist O y ^ 2) ^ 2 * R y
    have hrp : 0 ≤ rp := dist_nonneg
    have hT : 1 ≤ T := by
      dsimp only [T]
      linarith only [hrp]
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hrpT : rp < T := by
      dsimp only [T]
      linarith only [hrp]
    have hpclosed : p ∈ Metric.closedBall O T := by
      rw [Metric.mem_closedBall]
      simpa only [dist_comm, rp] using hrpT.le
    have hdistcont : Continuous (fun y : M => dist O y) :=
      continuous_const.dist continuous_id
    have hFcont : Continuous F := by
      exact ((continuous_const.sub (hdistcont.pow 2)).pow 2).mul hRcont
    obtain ⟨z, hzclosed, hzmin⟩ :=
      (isCompact_closedBall O T).exists_isMinOn
        ⟨p, hpclosed⟩ hFcont.continuousOn
    have hp_gap_pos : 0 < T ^ 2 - rp ^ 2 := by
      have hprod : 0 < (T - rp) * (T + rp) :=
        mul_pos (sub_pos.mpr hrpT) (add_pos_of_pos_of_nonneg hTpos hrp)
      nlinarith only [hprod]
    have hFpneg : F p < 0 := by
      apply mul_neg_of_pos_of_neg
      · exact sq_pos_of_pos hp_gap_pos
      · exact hRpneg
    have hFzle : F z ≤ F p := hzmin hpclosed
    have hFzneg : F z < 0 := hFzle.trans_lt hFpneg
    let rz : Real := dist O z
    have hrz : 0 ≤ rz := dist_nonneg
    have hrz_le : rz ≤ T := by
      simpa only [Metric.mem_closedBall, dist_comm, rz] using hzclosed
    have hrzT : rz < T := by
      apply lt_of_le_of_ne hrz_le
      intro heq
      have hzero : F z = 0 := by
        simp [F, rz, heq]
      linarith only [hFzneg, hzero]
    have hRzneg : R z < 0 := by
      by_contra hnot
      have hnonneg : 0 ≤ R z := le_of_not_gt hnot
      have : 0 ≤ F z := by
        exact mul_nonneg (sq_nonneg _) hnonneg
      linarith only [hFzneg, this]
    have hrp_half : 2 * rp ≤ T := by
      dsimp only [T]
      linarith only [hrp]
    have hrp_sq : 4 * rp ^ 2 ≤ T ^ 2 := by
      have hprod : 0 ≤ (T - 2 * rp) * (T + 2 * rp) :=
        mul_nonneg (sub_nonneg.mpr hrp_half) (by linarith only [hrp, hTpos])
      nlinarith only [hprod]
    have hp_gap_half : T ^ 2 / 2 ≤ T ^ 2 - rp ^ 2 := by
      linarith only [hrp_sq, sq_nonneg T]
    have hp_gap_nonneg : 0 ≤ T ^ 2 - rp ^ 2 := by
      linarith only [hp_gap_half, sq_nonneg T]
    have hp_gap_sum : 0 ≤ T ^ 2 - rp ^ 2 + T ^ 2 / 2 := by
      linarith only [hp_gap_nonneg, sq_nonneg T]
    have hp_cutoff_lower : T ^ 4 / 4 ≤ (T ^ 2 - rp ^ 2) ^ 2 := by
      have hprod := mul_nonneg
        (sub_nonneg.mpr hp_gap_half) hp_gap_sum
      nlinarith only [hprod]
    have hT4pos : 0 < T ^ 4 := by positivity
    by_cases hzcore : rz ≤ 3
    · have hzcore_mem : z ∈ Metric.closedBall O 3 := by
        rw [Metric.mem_closedBall]
        simpa only [dist_comm, rz] using hzcore
      have hKz := hKcore z hzcore_mem
      have hz_gap : 0 ≤ T ^ 2 - rz ^ 2 := by
        have hfac : T ^ 2 - rz ^ 2 = (T - rz) * (T + rz) := by ring
        rw [hfac]
        exact mul_nonneg (sub_nonneg.mpr hrzT.le) (add_nonneg hTpos.le hrz)
      have hz_gap_le : T ^ 2 - rz ^ 2 ≤ T ^ 2 := by
        linarith only [sq_nonneg rz]
      have hz_cutoff_le : (T ^ 2 - rz ^ 2) ^ 2 ≤ T ^ 4 := by
        have hprod := mul_nonneg (sub_nonneg.mpr hz_gap_le)
          (add_nonneg (sq_nonneg T) hz_gap)
        nlinarith only [hprod]
      have hTKF : T ^ 4 * K ≤ F p := by
        calc
          T ^ 4 * K ≤ (T ^ 2 - rz ^ 2) ^ 2 * K :=
            mul_le_mul_of_nonpos_right hz_cutoff_le hK
          _ ≤ (T ^ 2 - rz ^ 2) ^ 2 * R z :=
            mul_le_mul_of_nonneg_left hKz (sq_nonneg _)
          _ = F z := by simp only [F, R, rz]
          _ ≤ F p := hFzle
      have hFp_upper : F p ≤ T ^ 4 / 4 * R p := by
        dsimp only [F, R, rp]
        exact mul_le_mul_of_nonpos_right hp_cutoff_lower hRpneg.le
      have hKquarter : K ≤ R p / 4 := by
        apply (mul_le_mul_iff_of_pos_left hT4pos).mp
        calc
          T ^ 4 * K ≤ F p := hTKF
          _ ≤ T ^ 4 / 4 * R p := hFp_upper
          _ = T ^ 4 * (R p / 4) := by ring
      exact (min_le_left _ _).trans (by linarith only [hKquarter])
    · have hrz3 : 3 ≤ rz := le_of_not_ge hzcore
      have hrz_support :
          3 ≤ (riemannianEDistOf (I := I) g O z).toReal := by
        have hdist := Comparison.HopfRinow.riemMetric_dist_eq
          (I := I) (M := M) O z
        simpa only [riemannianEDistOf, rz] using hdist ▸ hrz3
      obtain ⟨rho, hrho_inf, hrho_value, hrho_upper, hrho_eventually,
          hgrad_rho, hnorm_rho, hweighted_rho⟩ :=
        hsupport z hrz_support
      have hrho_value' : rho z = rz := by
        have hdist := Comparison.HopfRinow.riemMetric_dist_eq
          (I := I) (M := M) O z
        simpa only [riemannianEDistOf, rz] using hrho_value.trans hdist.symm
      have hrho_upper_dist : ∀ᶠ y in 𝓝 z, dist O y ≤ rho y := by
        filter_upwards [hrho_upper] with y hy
        have hdist := Comparison.HopfRinow.riemMetric_dist_eq
          (I := I) (M := M) O y
        simpa only [riemannianEDistOf] using hdist.symm ▸ hy
      have hrho_range : ∀ᶠ y in 𝓝 z, rho y ∈ Set.Ioo 0 T := by
        have hmem : Set.Ioo (0 : Real) T ∈ 𝓝 (rho z) := by
          rw [hrho_value']
          exact Ioo_mem_nhds (lt_of_lt_of_le (by norm_num) hrz3) hrzT
        exact hrho_inf.continuousAt hmem
      have hRneg_eventually : ∀ᶠ y in 𝓝 z, R y < 0 :=
        hRcont.continuousAt (Iio_mem_nhds hRzneg)
      have hsmooth_min : IsLocalMin
          (fun y : M => (T ^ 2 - rho y ^ 2) ^ 2 * R y) z := by
        unfold IsLocalMin IsMinFilter
        filter_upwards [hrho_upper_dist, hrho_range, hRneg_eventually]
          with y hdist hyrange hRy
        have hdist0 : 0 ≤ dist O y := dist_nonneg
        have hydistT : dist O y < T := hdist.trans_lt hyrange.2
        have hyclosed : y ∈ Metric.closedBall O T := by
          rw [Metric.mem_closedBall]
          simpa only [dist_comm] using hydistT.le
        have hdist_sq : dist O y ^ 2 ≤ rho y ^ 2 :=
          (sq_le_sq₀ hdist0 hyrange.1.le).2 hdist
        have hrho_sq : rho y ^ 2 ≤ T ^ 2 :=
          (sq_le_sq₀ hyrange.1.le hTpos.le).2 hyrange.2.le
        have hrho_gap : 0 ≤ T ^ 2 - rho y ^ 2 :=
          sub_nonneg.mpr hrho_sq
        have hdist_sq_T : dist O y ^ 2 ≤ T ^ 2 :=
          (sq_le_sq₀ hdist0 hTpos.le).2 hydistT.le
        have hdist_gap : 0 ≤ T ^ 2 - dist O y ^ 2 :=
          sub_nonneg.mpr hdist_sq_T
        have hgap_le : T ^ 2 - rho y ^ 2 ≤ T ^ 2 - dist O y ^ 2 := by
          linarith only [hdist_sq]
        have hcutoff_le :
            (T ^ 2 - rho y ^ 2) ^ 2 ≤
              (T ^ 2 - dist O y ^ 2) ^ 2 :=
          (sq_le_sq₀ hrho_gap hdist_gap).2 hgap_le
        have hmul := mul_le_mul_of_nonpos_right hcutoff_le hRy.le
        calc
          (T ^ 2 - rho z ^ 2) ^ 2 * R z = F z := by
            simp only [F, hrho_value', rz]
          _ ≤ F y := hzmin hyclosed
          _ ≤ (T ^ 2 - rho y ^ 2) ^ 2 * R y := hmul
      rw [← hrho_value, hrho_value'] at hweighted_rho
      have hcutoff := weighted_scalar_cutoff_estimate
        (I := I) g f sigma hsol T rz C z rho hT hrz hrzT
          hrho_inf hrho_value' hrho_eventually hgrad_rho hnorm_rho
            (by simpa only [R] using hweighted_rho)
              (by simpa only [R] using hRzneg) hsmooth_min
      have hFcompare : -F p ≤ -((T ^ 2 - rz ^ 2) ^ 2 * R z) := by
        change -((T ^ 2 - rp ^ 2) ^ 2 * R p) ≤
          -((T ^ 2 - rz ^ 2) ^ 2 * R z)
        exact neg_le_neg hFzle
      have hscale_nonneg : 0 ≤ 2 / n := by positivity
      have hFp_est : (2 / n) * (-F p) ≤ D * T ^ 4 := by
        calc
          (2 / n) * (-F p) ≤
              (2 / n) * (-((T ^ 2 - rz ^ 2) ^ 2 * R z)) :=
            mul_le_mul_of_nonneg_left hFcompare hscale_nonneg
          _ ≤ (4 * |C| + 28 + max 0 (-sigma)) * T ^ 4 := hcutoff
          _ = D * T ^ 4 := by rfl
      have hnegRp : 0 ≤ -R p := by linarith only [hRpneg]
      have hcutoff_mul :
          T ^ 4 / 4 * (-R p) ≤ (T ^ 2 - rp ^ 2) ^ 2 * (-R p) :=
        mul_le_mul_of_nonneg_right hp_cutoff_lower hnegRp
      have hnormalized :
          (2 / n) * (T ^ 4 / 4 * (-R p)) ≤ D * T ^ 4 := by
        calc
          _ ≤ (2 / n) * ((T ^ 2 - rp ^ 2) ^ 2 * (-R p)) :=
            mul_le_mul_of_nonneg_left hcutoff_mul hscale_nonneg
          _ = (2 / n) * (-F p) := by
            simp only [F, R, rp]
            ring
          _ ≤ D * T ^ 4 := hFp_est
      have hdiv : (-R p) / (2 * n) ≤ D := by
        apply (mul_le_mul_iff_of_pos_left hT4pos).mp
        calc
          T ^ 4 * ((-R p) / (2 * n)) =
              (2 / n) * (T ^ 4 / 4 * (-R p)) := by
            field_simp [hn.ne']
            ring
          _ ≤ D * T ^ 4 := hnormalized
          _ = T ^ 4 * D := by ring
      have hfinal : -R p ≤ 2 * n * D := by
        calc
          -R p ≤ D * (2 * n) :=
            (div_le_iff₀ (mul_pos (by norm_num) hn)).mp hdiv
          _ = 2 * n * D := by ring
      calc
        m ≤ -2 * n * D := min_le_right _ _
        _ = -(2 * n * D) := by ring
        _ ≤ -(-R p) := neg_le_neg hfinal
        _ = R p := neg_neg _

private theorem scalar_quadratic_neg
    {n sigma r : Real} (hn : 0 < n)
    (hr : r < min 0 (n * sigma / 2)) :
    sigma * r - 2 * r ^ 2 / n < 0 := by
  have hrneg : r < 0 := hr.trans_le (min_le_left _ _)
  have hfactor :
      sigma * r - 2 * r ^ 2 / n =
        r * (sigma - 2 * r / n) := by ring
  rw [hfactor]
  apply mul_neg_of_neg_of_pos hrneg
  by_cases hs : 0 ≤ sigma
  · have hfrac : 2 * r / n < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hrneg) hn
    linarith
  · have hsneg : sigma < 0 := lt_of_not_ge hs
    have hrootneg : n * sigma / 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn hsneg) (by norm_num)
    rw [min_eq_right hrootneg.le] at hr
    have hfrac : 2 * r / n < sigma := by
      apply (div_lt_iff₀ hn).2
      nlinarith
    linarith

private theorem scalar_quadratic_mono
    {n sigma r a : Real} (hn : 0 < n) (hra : r ≤ a)
    (ha : a < min 0 (n * sigma / 2)) :
    sigma * r - 2 * r ^ 2 / n ≤
      sigma * a - 2 * a ^ 2 / n := by
  have haneg : a < 0 := ha.trans_le (min_le_left _ _)
  have hrneg : r < 0 := hra.trans_lt haneg
  have hcoef : 0 < sigma - 2 * (a + r) / n := by
    by_cases hs : 0 ≤ sigma
    · have hsum : a + r < 0 := add_neg haneg hrneg
      have hfrac : 2 * (a + r) / n < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hsum) hn
      linarith
    · have hsneg : sigma < 0 := lt_of_not_ge hs
      have hrootneg : n * sigma / 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn hsneg) (by norm_num)
      rw [min_eq_right hrootneg.le] at ha
      have hsum : a + r < n * sigma := by nlinarith
      have hfrac : 2 * (a + r) / n < sigma := by
        apply (div_lt_iff₀ hn).2
        nlinarith
      linarith
  have hfactor :
      (sigma * a - 2 * a ^ 2 / n) -
          (sigma * r - 2 * r ^ 2 / n) =
        (a - r) * (sigma - 2 * (a + r) / n) := by ring
  apply sub_nonneg.mp
  rw [hfactor]
  exact mul_nonneg (sub_nonneg.mpr hra) hcoef.le

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem gradientRicciSoliton_scalar_lower_bound_of_connected
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (sigma : Real) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma) (x : M) :
    min 0 ((Module.finrank Real E : Real) * sigma / 2) ≤
      metricScalarAt (I := I) (M := M) g x := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y u w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  let _ : MetricSpace M :=
    Comparison.HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro y u
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y u
  let _ : ProperSpace M :=
    Comparison.HopfRinow.properSpace_riemMetric
      (I := I) (M := M) hcomplete.complete g hEnorm
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨(fun y : M => metricScalarAt (I := I) (M := M) g y),
      metricScalar_smooth (I := I) (M := M) g⟩
  let psi : M → Real := fun y =>
    Real.log (1 + (riemannianEDistOf (I := I) g x y).toReal ^ 2)
  have hpsi_eq : psi = fun y : M => Real.log (1 + dist x y ^ 2) := by
    funext y
    have hdist := Comparison.HopfRinow.riemMetric_dist_eq
      (I := I) (M := M) x y
    change Real.log (1 + (riemannianEDist I x y).toReal ^ 2) = _
    rw [← hdist]
  have hpsi : Continuous psi := by
    rw [hpsi_eq]
    exact (continuous_const.add
      ((continuous_const.dist continuous_id).pow 2)).log
        (fun y => by
          change 1 + dist x y ^ 2 ≠ 0
          exact ne_of_gt (by positivity))
  have hpsi_nonneg : ∀ y : M, 0 ≤ psi y := by
    intro y
    rw [hpsi_eq]
    exact Real.log_nonneg (by nlinarith [sq_nonneg (dist x y)])
  have hpsi_atTop : Tendsto psi (cocompact M) atTop := by
    rw [hpsi_eq, Filter.tendsto_atTop]
    intro b
    have hdist_eventually :
        ∀ᶠ y in cocompact M, Real.sqrt (Real.exp b) ≤ dist x y :=
      (tendsto_dist_left_cocompact_atTop x)
        (Filter.eventually_ge_atTop (Real.sqrt (Real.exp b)))
    filter_upwards [hdist_eventually] with y hy
    have hsquare : Real.exp b ≤ dist x y ^ 2 := by
      rw [← Real.sq_sqrt (Real.exp_pos b).le]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).2 hy
    rw [← Real.log_exp b]
    apply Real.log_le_log (Real.exp_pos b)
    nlinarith
  obtain ⟨m, hm⟩ :=
    gradientRicciSoliton_scalar_boundedBelow
      (I := I) g f sigma hcomplete hsol x
  have hlower : ∃ m : Real, ∀ y : M, m ≤ R y := by
    exact ⟨m, hm⟩
  obtain ⟨A, B, hA, hB, hsupport⟩ :=
    gradientRicciSoliton_exists_weightedLogDistanceUpperSupport
      (I := I) g f sigma hcomplete hsol x
  let n : Real := Module.finrank Real E
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  change min 0 (n * sigma / 2) ≤ R x
  by_contra hnot
  have hRx : R x < min 0 (n * sigma / 2) := lt_of_not_ge hnot
  let c : Real := min 0 (n * sigma / 2)
  let a : Real := (R x + c) / 2
  have hRa : R x < a := by
    dsimp only [a, c]
    linarith
  have hac : a < c := by
    dsimp only [a, c]
    linarith
  have hqa : sigma * a - 2 * a ^ 2 / n < 0 :=
    scalar_quadratic_neg hn (by simpa only [c] using hac)
  have hgap : 0 < a - R x := sub_pos.mpr hRa
  have hden : 0 < B + 1 := by linarith
  have hmargin : 0 < -(sigma * a - 2 * a ^ 2 / n) := by linarith
  have hcap :
      0 < min (a - R x)
        (-(sigma * a - 2 * a ^ 2 / n) / (B + 1)) :=
    lt_min hgap (div_pos hmargin hden)
  let epsilon : Real :=
    min (a - R x) (-(sigma * a - 2 * a ^ 2 / n) / (B + 1)) / 2
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    linarith
  have hepsilon_cap :
      epsilon < min (a - R x)
        (-(sigma * a - 2 * a ^ 2 / n) / (B + 1)) := by
    dsimp only [epsilon]
    linarith
  have hepsilon_gap : epsilon < a - R x :=
    hepsilon_cap.trans_le (min_le_left _ _)
  have hepsilon_margin :
      epsilon < -(sigma * a - 2 * a ^ 2 / n) / (B + 1) :=
    hepsilon_cap.trans_le (min_le_right _ _)
  have herror :
      epsilon * B < -(sigma * a - 2 * a ^ 2 / n) := by
    calc
      epsilon * B < epsilon * (B + 1) := by nlinarith
      _ < (-(sigma * a - 2 * a ^ 2 / n) / (B + 1)) * (B + 1) :=
        mul_lt_mul_of_pos_right hepsilon_margin hden
      _ = -(sigma * a - 2 * a ^ 2 / n) := by
        field_simp [hden.ne']
  obtain ⟨z, hzvalue, hzgrad, hzweighted⟩ :=
    weightedOmoriYau_of_upperSupports
      (I := I) g f R psi hpsi hpsi_nonneg hpsi_atTop hlower
        hA hB hepsilon hsupport x
  have hRza : R z ≤ a := by
    calc
      R z ≤ R x + epsilon := hzvalue
      _ ≤ a := by linarith
  have hqz :
      sigma * R z - 2 * (R z) ^ 2 / n ≤
        sigma * a - 2 * a ^ 2 / n :=
    scalar_quadratic_mono hn hRza (by simpa only [c] using hac)
  have hRic := scalar_sq_div_rank_le_ricci_normSq (I := I) g z
  have hweighted_eq := gradientRicciSoliton_weightedLaplacian_scalar hsol z
  change weightedLaplacian (I := I) g f R z = _ at hweighted_eq
  have hweighted_upper :
      weightedLaplacian (I := I) g f R z ≤
        sigma * R z - 2 * (R z) ^ 2 / n := by
    rw [hweighted_eq]
    change sigma * metricScalarAt (I := I) (M := M) g z -
        2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z 2
          (metricRicciAt (I := I) (M := M) g z) ≤
      sigma * metricScalarAt (I := I) (M := M) g z -
        2 * metricScalarAt (I := I) (M := M) g z ^ 2 /
          (Module.finrank Real E : Real)
    calc
      _ ≤ sigma * metricScalarAt (I := I) (M := M) g z -
          2 * (metricScalarAt (I := I) (M := M) g z ^ 2 /
            (Module.finrank Real E : Real)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hRic (by norm_num)) _
      _ = _ := by ring
  have hchain :
      -epsilon * B ≤ sigma * a - 2 * a ^ 2 / n :=
    hzweighted.trans (hweighted_upper.trans hqz)
  have hstrict :
      sigma * a - 2 * a ^ 2 / n < -epsilon * B := by
    linarith
  exact (not_lt_of_ge hchain) hstrict

omit [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)] in
theorem gradientRicciSoliton_scalar_lower_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (x : M) :
    min 0 ((Module.finrank ℝ E : ℝ) * σ / 2) ≤ metricScalarAt (I := I) g x := by
  by_cases hE : Module.finrank ℝ E = 0
  · rw [metricScalarAt_eq_zero_of_finrank_eq_zero g hE, hE]
    simp
  let : NeZero (Module.finrank ℝ E) := ⟨hE⟩
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : SigmaCompactSpace U := isClosed_connectedComponent.sigmaCompactSpace
  let : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  let φ : U → M := Subtype.val
  let hφ : IsLocalDiffeomorph I I ∞ φ := isLocalDiffeomorph_subtype_val U
  let gU := localPullMetric g φ hφ
  let fU : C^∞⟮I, U; ℝ⟯ := ⟨fun y => f y.1,
    f.contMDiff.comp (contMDiff_subtype_val (I := I) (U := U))⟩
  have hgU : gU = g.restrictOpen U := localPullMetric_subtype_val g U
  have hcompleteU : RiemannianMetricComplete (I := I) gU := by
    rw [hgU]
    exact RiemannianMetricComplete.restrictOpen_of_isClosed g hcomplete U isClosed_connectedComponent
  have hsolU : gradientRicciSoliton (I := I) gU fU σ := by
    intro y v w
    change ricciTensor (localPullMetric g φ hφ) y v w +
      hessFun (localPullMetric g φ hφ) (f ∘ φ) y v w = _
    rw [ricciTensor_localPull, hessFun_localPull, localPullMetric_inner]
    exact hsol (φ y) _ _
  have hxU : x ∈ U := mem_connectedComponent
  have hbound := gradientRicciSoliton_scalar_lower_bound_of_connected
    gU fU σ hcompleteU hsolU ⟨x, hxU⟩
  rw [metricScalarAt_localPull] at hbound
  exact hbound

end DifferentialGeometry.Geometry

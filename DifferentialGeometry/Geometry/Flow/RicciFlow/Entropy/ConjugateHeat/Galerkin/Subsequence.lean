module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTrace
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.GalerkinCompactness
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Galerkin.Energy

@[expose] public section


open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

open Classical in
structure IsConjGalerkinSubseq
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (tau : Real) (u0 : SmoothCcTensor
      (S.metric (T : Real)) 0 0)
    (V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real)
    (phi : Nat → Nat)
    (ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real) : Prop where
  cont : ∀ N i, i ∈ Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M)
    (S.metric (T : Real)) 0 0 N →
    ContinuousOn (fun t => V N t i) (Icc (0 : Real) tau)
  deriv : ∀ N t, t ∈ Ico (0 : Real) tau →
    ∀ i, i ∈ Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M)
      (S.metric (T : Real)) 0 0 N →
      HasDerivWithinAt (fun r => V N r i)
        (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
          (scalarGalerkinPert (I := I) (M := M) S T t
            (scalarGalerkinVec (I := I) (M := M)
              (S.metric (T : Real))
              (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M)
                (S.metric (T : Real)) 0 0 N) (V N t) 2)).coeff i)
        (Ici t) t
  initial : ∀ N i, i ∈ Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M)
    (S.metric (T : Real)) 0 0 N →
    V N 0 i = Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        (S.metric (T : Real)) 0 0) (SmoothCcTensor.toL2 u0) i
  support : ∀ N t i, i ∉ Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M)
    (S.metric (T : Real)) 0 0 N → V N t i = 0
  pert_cont : ContinuousOn
    (fun t => scalarGalerkinPert (I := I) (M := M) S T t)
    (Icc (0 : Real) tau)
  energy : ∀ k : Nat, ∃ Bound : Real, ∀ N t,
    t ∈ Icc (0 : Real) tau →
      galerkinEnergy (I := I) (M := M)
        (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M)
          (S.metric (T : Real)) 0 0 N) (V N) (k : Real) t ≤ Bound
  mono : StrictMono phi
  lim_cont : ∀ i, Continuous (fun t => ulim t i)
  convergence : ∀ i, TendstoUniformlyOn (fun n t => V (phi n) t i)
    (fun t => ulim t i) atTop (Icc (0 : Real) tau)
  lim_initial : ∀ i, ulim 0 i = Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M)
      (S.metric (T : Real)) 0 0) (SmoothCcTensor.toL2 u0) i
  lim_mass : ∀ k : Nat, ∃ Bound : Real, ∀ t ∈ Icc (0 : Real) tau,
    Summable (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
      (ulim t i) ^ 2) ∧
      ∑' i, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
        (ulim t i) ^ 2 ≤ Bound

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem galerkin_lim_mass
    (q : SmoothRiemannianMetric I M) {tau : Real}
    (Fs : Nat → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (phi : Nat → Nat)
    (V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (hFs_phi : Tendsto (fun n => Fs (phi n)) atTop atTop)
    (hconv : ∀ i, TendstoUniformlyOn
      (fun n t => V (phi n) t i) (fun t => ulim t i)
      atTop (Icc (0 : Real) tau))
    (henergy : ∀ k : Nat, ∃ Bound : Real, ∀ N t,
      t ∈ Icc (0 : Real) tau →
        galerkinEnergy (I := I) (M := M) (Fs N) (V N) (k : Real) t ≤ Bound) :
    ∀ k : Nat, ∃ Bound : Real, ∀ t ∈ Icc (0 : Real) tau,
      Summable (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
        (ulim t i) ^ 2) ∧
      ∑' i, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
        (ulim t i) ^ 2 ≤ Bound := by
  intro k
  obtain ⟨Bound, hBound⟩ := henergy k
  refine ⟨Bound, ?_⟩
  intro t ht
  apply fatou_sq_mass (fun n => Fs (phi n)) hFs_phi
    (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real))
    (fun i => Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i (k : Real))
    (fun n i => V (phi n) t i) (ulim t)
    (fun i => (hconv i).tendsto_at ht) Bound
  intro n
  simpa only [galerkinEnergy] using hBound (phi n) t ht

open Classical in
private theorem galerkin_lim_initial
    {Idx : Type*} {tau : Real}
    (Fs : Nat → Finset Idx) (phi : Nat → Nat)
    (V : Nat → Real → Idx → Real) (ulim : Real → Idx → Real)
    (a : Idx → Real) (htau0 : (0 : Real) ∈ Icc (0 : Real) tau)
    (hFs_phi : Tendsto (fun n => Fs (phi n)) atTop atTop)
    (hconv : ∀ i, TendstoUniformlyOn
      (fun n t => V (phi n) t i) (fun t => ulim t i)
      atTop (Icc (0 : Real) tau))
    (hinit : ∀ N i, i ∈ Fs N → V N 0 i = a i) :
    ∀ i, ulim 0 i = a i := by
  intro i
  have hlim := (hconv i).tendsto_at htau0
  have hev : ∀ᶠ n in atTop, i ∈ Fs (phi n) := by
    have hsingle : ∀ᶠ n in atTop, ({i} : Finset Idx) ⊆ Fs (phi n) :=
      hFs_phi.eventually_ge_atTop {i}
    filter_upwards [hsingle] with n hn
    exact hn (Finset.mem_singleton_self i)
  have hinit_lim : Tendsto (fun n => V (phi n) 0 i) atTop (𝓝 (a i)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hev] with n hn
    exact hinit (phi n) i hn
  exact tendsto_nhds_unique hlim hinit_lim

open Classical in
private theorem support_right_lip
    {Idx : Type*} {tau : Real}
    (F : Nat → Finset Idx) (u du : Nat → Real → Idx → Real)
    (L : Idx → NNReal)
    (hcont : ∀ N i, i ∈ F N →
      ContinuousOn (fun t => u N t i) (Icc (0 : Real) tau))
    (hderiv : ∀ N t, t ∈ Ico (0 : Real) tau → ∀ i, i ∈ F N →
      HasDerivWithinAt (fun r => u N r i) (du N t i) (Ici t) t)
    (hsupp : ∀ N t i, i ∉ F N → u N t i = 0)
    (hdu : ∀ N t, t ∈ Ico (0 : Real) tau → ∀ i, i ∈ F N →
      ‖du N t i‖ ≤ (L i : Real)) :
    ∀ N i, LipschitzOnWith (L i) (fun t => u N t i)
      (Icc (0 : Real) tau) := by
  intro N i
  have hc : ContinuousOn (fun t => u N t i) (Icc (0 : Real) tau) := by
    by_cases hi : i ∈ F N
    · exact hcont N i hi
    · have hz : (fun t : Real => u N t i) = fun _ => 0 := by
        funext t
        exact hsupp N t i hi
      rw [hz]
      exact continuousOn_const
  let f' : Real → Real := fun t => if i ∈ F N then du N t i else 0
  apply right_lipschitz (f' := f') hc
  · intro t ht
    by_cases hi : i ∈ F N
    · simpa only [f', ite_eq_left hi] using hderiv N t ht i hi
    · have hz : (fun r : Real => u N r i) = fun _ => 0 := by
        funext r
        exact hsupp N r i hi
      rw [hz]
      simpa only [f', ite_eq_right hi] using
        (hasDerivWithinAt_const t (Ici t) (0 : Real))
  · intro t ht
    by_cases hi : i ∈ F N
    · simpa only [f', ite_eq_left hi] using hdu N t ht i hi
    · simp only [f', ite_eq_right hi, norm_zero]
      positivity


omit [BoundarylessManifold I M] in
private lemma scalarGalerkinPert_continuousOn_of_parts
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) {tau : Real}
    (h2 : ContinuousOn (fun t => lapDiff (I := I) (M := M) S.metric T t)
      (Icc (0 : Real) tau))
    (h1 : ContinuousOn (fun t => conjugateHeatPotentialOperator (I := I) (M := M) S T t)
      (Icc (0 : Real) tau)) :
    ContinuousOn (fun t => scalarGalerkinPert (I := I) (M := M) S T t)
      (Icc (0 : Real) tau) := by
  let Inc : Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 2 →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 1 :=
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0)
      (show (1 : Real) ≤ 2 by norm_num)
  have hPot := h1.clm_comp
    (continuousOn_const : ContinuousOn (fun _ : Real => Inc) (Icc (0 : Real) tau))
  have hsum := h2.add hPot
  exact hsum

omit [BoundarylessManifold I M] in
theorem galerkin_subseq_on
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) {tau : Real} (htau : 0 < tau)
    (hsolve :
      let q := S.metric (T : Real)
      ∀ (u0 : SmoothCcTensor q 0 0)
        (Fs : Nat → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)),
        ∃ V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          (∀ N i, i ∈ Fs N →
            ContinuousOn (fun t => V N t i) (Set.Icc (0 : Real) tau)) ∧
          (∀ N t, t ∈ Set.Ico (0 : Real) tau → ∀ i, i ∈ Fs N →
            HasDerivWithinAt (fun r => V N r i)
              (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
                (scalarGalerkinPert (I := I) (M := M) S T t
                  (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i)
              (Set.Ici t) t) ∧
          (∀ N i, i ∈ Fs N →
            V N 0 i =
              Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator
                  (I := I) (M := M) q 0 0)
                (SmoothCcTensor.toL2 u0) i) ∧
          (∀ N t i, i ∉ Fs N → V N t i = 0) ∧
          ∀ k : Nat, ∃ Bound : Real, ∀ N t,
            t ∈ Set.Icc (0 : Real) tau →
              galerkinEnergy (I := I) (M := M) (Fs N) (V N)
                (k : Real) t ≤ Bound)
    (hpert_cont : ContinuousOn
      (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t)
      (Set.Icc (0 : Real) tau)) :
    let q := S.metric (T : Real)
    ∀ u0 : SmoothCcTensor q 0 0,
        ∃ V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        ∃ phi : Nat → Nat,
        ∃ ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          IsConjGalerkinSubseq (I := I) (M := M) S T tau u0 V phi ulim := by
  classical
  dsimp only at hsolve ⊢
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  intro u0
  let Fs : Nat → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :=
    Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0
  obtain ⟨V, hcont, hderiv, hinit, hsupp, henergy⟩ := hsolve u0 Fs
  obtain ⟨B0, hB0⟩ := henergy 0
  obtain ⟨B2, hB2⟩ := henergy 2
  have htau0 : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, htau.le⟩
  have hB0_nonneg : 0 ≤ B0 :=
    (galerkinEnergy_nonneg (I := I) (M := M) (Fs 0) (V 0) 0 0).trans
      (by simpa only [Nat.cast_zero] using hB0 0 0 htau0)
  have hcoord_sq (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      (V N t i) ^ 2 ≤ B0 := by
    by_cases hi : i ∈ Fs N
    · have hterm :
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 0 * (V N t i) ^ 2 ≤
            galerkinEnergy (I := I) (M := M) (Fs N) (V N) 0 t := by
        rw [galerkinEnergy]
        exact Finset.single_le_sum (fun j _ =>
          mul_nonneg (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) j 0)
            (sq_nonneg _)) hi
      calc
        (V N t i) ^ 2 =
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 0 * (V N t i) ^ 2 := by
              rw [Tensor.SobolevScale.tensorSobolevWeight_zero, one_mul]
        _ ≤ galerkinEnergy (I := I) (M := M) (Fs N) (V N) 0 t := hterm
        _ ≤ B0 := by simpa only [Nat.cast_zero] using hB0 N t ht
    · rw [hsupp N t i hi]
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hB0_nonneg
  have hcoord (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      |V N t i| ≤ Real.sqrt B0 := by
    calc
      |V N t i| = Real.sqrt ((V N t i) ^ 2) :=
        (Real.sqrt_sq_eq_abs (V N t i)).symm
      _ ≤ Real.sqrt B0 := Real.sqrt_le_sqrt (hcoord_sq N t ht i)
  obtain ⟨Cp, hCp⟩ :=
    scalar_galerkin_perturbation_uniform_bound_on (I := I) (M := M) S T hpert_cont
  let Kpert : Real := Cp
  have hKpert : 0 ≤ Kpert := Cp.property
  have hvec_norm (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
      ‖scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2‖ ≤
        Real.sqrt B2 := by
    have hsq :
        ‖scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2‖ ^ 2 ≤ B2 := by
      rw [galerkinVec_norm_sq (I := I) (M := M)]
      simpa only [Nat.cast_ofNat, galerkinEnergy] using hB2 N t ht
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hpert_apply (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2) :
      ‖scalarGalerkinPert (I := I) (M := M) S T t v‖ ≤ Kpert * ‖v‖ := by
    exact ((scalarGalerkinPert (I := I) (M := M) S T t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hCp t ht) (norm_nonneg v))
  have hforce (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      |(scalarGalerkinPert (I := I) (M := M) S T t
        (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i| ≤
          Kpert * Real.sqrt B2 := by
    let v := scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2
    have hcoeff := abs_coeff_le_norm (I := I) (M := M) i
      (scalarGalerkinPert (I := I) (M := M) S T t v)
    have hcoeff' :
        |(scalarGalerkinPert (I := I) (M := M) S T t v).coeff i| ≤
          ‖scalarGalerkinPert (I := I) (M := M) S T t v‖ := by
      simpa only [Tensor.SobolevScale.tensorSobolevWeight_zero, Real.sqrt_one, inv_one, one_mul]
        using hcoeff
    exact hcoeff'.trans ((hpert_apply t ht v).trans
      (mul_le_mul_of_nonneg_left (hvec_norm N t ht) hKpert))
  let rhs : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real :=
    fun N t i =>
      -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
        (scalarGalerkinPert (I := I) (M := M) S T t
          (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i
  let L : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → NNReal := fun i =>
    ⟨Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i * Real.sqrt B0 +
      Kpert * Real.sqrt B2, by
        exact add_nonneg
          (mul_nonneg (tensor_lambda_nonneg (I := I) (M := M) i)
            (Real.sqrt_nonneg B0))
          (mul_nonneg hKpert (Real.sqrt_nonneg B2))⟩
  have hrhs_bound (N : Nat) (t : Real) (ht : t ∈ Ico (0 : Real) tau)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) (hi : i ∈ Fs N) :
      ‖rhs N t i‖ ≤ (L i : Real) := by
    have ht' : t ∈ Icc (0 : Real) tau := Set.Ico_subset_Icc_self ht
    have hlam : 0 ≤ Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i :=
      tensor_lambda_nonneg (I := I) (M := M) i
    have h : |-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
        (scalarGalerkinPert (I := I) (M := M) S T t
          (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i| ≤
        (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * Real.sqrt B0 +
          Kpert * Real.sqrt B2 := by
      calc
        |-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
            (scalarGalerkinPert (I := I) (M := M) S T t
              (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i| ≤
            |-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i| +
              |(scalarGalerkinPert (I := I) (M := M) S T t
                (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i| :=
          abs_add_le _ _
        _ = (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * |V N t i| +
              |(scalarGalerkinPert (I := I) (M := M) S T t
                (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hlam]
        _ ≤ (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * Real.sqrt B0 +
              Kpert * Real.sqrt B2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hcoord N t ht' i) hlam)
            (hforce N t ht' i)
    have hL : (L i : Real) =
        Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i * Real.sqrt B0 +
          Kpert * Real.sqrt B2 := by
      rfl
    rw [hL]
    simpa only [Real.norm_eq_abs, rhs] using h
  have hlip := support_right_lip (tau := tau) Fs V rhs L hcont
    hderiv hsupp hrhs_bound
  have hC : ∀ _ : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0,
      0 ≤ Real.sqrt B0 := fun _ => Real.sqrt_nonneg B0
  let Kq := tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0
  let : Countable (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :=
    DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.countable_tensorEigenIdx
      (I := I) (M := M) (g := q) (r := 0) (s := 0) Kq
  obtain ⟨phi, hphi, ulim, hulim_cont, hconv⟩ :=
    galerkin_subseq (hτ := htau.le) V (fun _ => Real.sqrt B0) hC L
      hcoord hlip
  have hFs : Tendsto Fs atTop atTop :=
    Intrinsic.eigenFinset_tendsto (I := I) (M := M) q 0 0
  have hFs_phi : Tendsto (fun n => Fs (phi n)) atTop atTop :=
    hFs.comp hphi.tendsto_atTop
  have hlim_initial := galerkin_lim_initial (tau := tau) Fs phi V ulim
    (fun i => Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
      (SmoothCcTensor.toL2 u0) i)
    htau0 hFs_phi hconv hinit
  have hlim_mass := galerkin_lim_mass (I := I) (M := M) (tau := tau)
    q Fs phi V ulim hFs_phi hconv henergy
  refine ⟨V, phi, ulim, {
    cont := hcont
    deriv := hderiv
    initial := hinit
    support := hsupp
    pert_cont := hpert_cont
    energy := henergy
    mono := hphi
    lim_cont := hulim_cont
    convergence := hconv
    lim_initial := hlim_initial
    lim_mass := hlim_mass
  }⟩

theorem scalar_galerkin_subseq
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime) :
    let q := S.metric (T : Real)
    ∃ tau : Real, 0 < tau ∧ tau ≤ 1 ∧
      ∀ u0 : SmoothCcTensor q 0 0,
        ∃ V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        ∃ phi : Nat → Nat,
        ∃ ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          IsConjGalerkinSubseq (I := I) (M := M) S T tau u0 V phi ulim := by
  classical
  dsimp only
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  have hgal := scalar_galerkin_bound (I := I) (M := M) S hS T
  dsimp at hgal
  obtain ⟨tauE, htauE, htauE_one, hsolve⟩ := hgal
  obtain ⟨tau2, htau2, _htau2_one, hcont2, _hmeas2, _hbound2,
      _hboundAE2⟩ :=
    lapDiff_short_time_continuous_bound (I := I) (M := M) S.metric hS.smoothMetric T
      (epsilon := (1 : Real)) zero_lt_one
  obtain ⟨tau1, htau1, _htau1_one, _C1, hcont1, _hmeas1, _hbound1,
      _hboundAE1⟩ := exists_conjugateHeatPotentialOperator_bound_on_small_interval (I := I) (M := M) S hS T
  let tau : Real := min tauE (min tau2 tau1)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact lt_min htauE (lt_min htau2 htau1)
  have htauE' : tau ≤ tauE := min_le_left _ _
  have htau2' : tau ≤ tau2 :=
    (min_le_right tauE (min tau2 tau1)).trans (min_le_left tau2 tau1)
  have htau1' : tau ≤ tau1 :=
    (min_le_right tauE (min tau2 tau1)).trans (min_le_right tau2 tau1)
  have htau_one : tau ≤ 1 := htauE'.trans htauE_one
  have hIccE : Icc (0 : Real) tau ⊆ Icc (0 : Real) tauE :=
    fun _ ht => ⟨ht.1, ht.2.trans htauE'⟩
  have hIcoE : Ico (0 : Real) tau ⊆ Ico (0 : Real) tauE :=
    fun _ ht => ⟨ht.1, ht.2.trans_le htauE'⟩
  have hIcc2 : Icc (0 : Real) tau ⊆ Icc (0 : Real) tau2 :=
    fun _ ht => ⟨ht.1, ht.2.trans htau2'⟩
  have hIcc1 : Icc (0 : Real) tau ⊆ Icc (0 : Real) tau1 :=
    fun _ ht => ⟨ht.1, ht.2.trans htau1'⟩
  let Inc : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 1 :=
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (show (1 : Real) ≤ 2 by norm_num)
  have hPot := (hcont1.mono hIcc1).clm_comp
    (continuousOn_const : ContinuousOn (fun _ : Real => Inc) (Icc 0 tau))
  have hpert : ContinuousOn
      (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t)
      (Icc (0 : Real) tau) := by
    have hfun :
        (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t) =
          ((fun t : Real ↦ lapDiff (I := I) (M := M) S.metric T t) +
            fun t : Real ↦ (conjugateHeatPotentialOperator (I := I) (M := M) S T t).comp Inc) := by
      funext t
      with_unfolding_all
        rfl
    rw [hfun]
    exact (hcont2.mono hIcc2).add hPot
  refine ⟨tau, htau, htau_one, ?_⟩
  apply galerkin_subseq_on (I := I) (M := M) S T htau
  · dsimp
    intro u0 Fs
    obtain ⟨V, hcont, hderiv, hinit, hsupp, henergy⟩ := hsolve u0 Fs
    refine ⟨V, ?_, ?_, hinit, hsupp, ?_⟩
    · intro N i hi
      exact (hcont N i hi).mono hIccE
    · intro N t ht i hi
      exact hderiv N t (hIcoE ht) i hi
    · intro k
      obtain ⟨Bound, hBound⟩ := henergy k
      exact ⟨Bound, fun N t ht => hBound N t (hIccE ht)⟩
  · exact hpert

noncomputable def galerkinLimHs
    {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.metric (T : Real)) 0 0}
    {V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (m : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 (m : Real) where
  coeff := ulim t
  weighted_summable := ((hlim.lim_mass m).choose_spec t ht).1

noncomputable def galerkinLimPath
    {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.metric (T : Real)) 0 0}
    {V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) :
    Icc (0 : Real) tau → Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 (m : Real) :=
  fun t => galerkinLimHs hlim m t t.2

omit [BoundarylessManifold I M] in
theorem galerkinLimPath_cont
    {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.metric (T : Real)) 0 0}
    {V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) :
    Continuous (galerkinLimPath hlim m) := by
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  have hm : (m : Real) < ((m + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self m
  let W : Icc (0 : Real) tau →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real) :=
    galerkinLimPath hlim (m + 1)
  obtain ⟨B, hB⟩ := hlim.lim_mass (m + 1)
  have hW_bound (t : Icc (0 : Real) tau) : ‖W t‖ ≤ Real.sqrt B := by
    have hsq : ‖W t‖ ^ 2 ≤ B := by
      rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M)]
      simpa only [W, galerkinLimPath, galerkinLimHs, q] using (hB t t.2).2
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hcoeff (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t => (W t).coeff i) := by
    have hfun : (fun t => (W t).coeff i) =
        (fun t : Real => ulim t i) ∘ Subtype.val := by
      funext t
      with_unfolding_all
        rfl
    rw [hfun]
    exact (hlim.lim_cont i).comp continuous_subtype_val
  have hcont := Intrinsic.cont_of_coeff (I := I) (M := M) hm W
    (Real.sqrt_nonneg B) hW_bound hcoeff
  have heq : (fun t =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
        hm.le (W t)) = galerkinLimPath hlim m := by
    funext t
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    simp only [W, galerkinLimPath, galerkinLimHs, q, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]
  rw [heq] at hcont
  exact hcont

omit [BoundarylessManifold I M] in
theorem galerkinLim_tendsto
    {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.metric (T : Real)) 0 0}
    {V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (m : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
    Tendsto
      (fun n =>
        scalarGalerkinVec (I := I) (M := M)
          (S.metric (T : Real))
          (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M)
            (S.metric (T : Real)) 0 0 (phi n))
          (V (phi n) t) (m : Real))
      atTop (𝓝 (galerkinLimHs hlim m t ht)) := by
  classical
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  have hm : (m : Real) < ((m + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self m
  set u : Nat → Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0
      ((m + 1 : Nat) : Real) := fun n =>
    scalarGalerkinVec (I := I) (M := M) q
      (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n))
      (V (phi n) t) ((m + 1 : Nat) : Real) with hu_def
  set W : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0
      ((m + 1 : Nat) : Real) := galerkinLimHs hlim (m + 1) t ht with hW_def
  set d : Nat → Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0
      ((m + 1 : Nat) : Real) := fun n => u n - W with hd_def
  have hW_coeff (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      W.coeff i = ulim t i := by
    rw [hW_def]
    rfl
  obtain ⟨Bu, hBu⟩ := hlim.energy (m + 1)
  obtain ⟨BW, hBW⟩ := hlim.lim_mass (m + 1)
  have hu_sq (n : Nat) : ‖u n‖ ^ 2 ≤ Bu := by
    rw [hu_def, galerkinVec_norm_sq (I := I) (M := M)]
    simpa only [q, galerkinEnergy] using hBu (phi n) t ht
  have hW_sq : ‖W‖ ^ 2 ≤ BW := by
    rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M)]
    simpa only [hW_coeff] using (hBW t ht).2
  have hu_norm (n : Nat) : ‖u n‖ ≤ Real.sqrt Bu := by
    calc
      ‖u n‖ = Real.sqrt (‖u n‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt Bu := Real.sqrt_le_sqrt (hu_sq n)
  have hW_norm : ‖W‖ ≤ Real.sqrt BW := by
    calc
      ‖W‖ = Real.sqrt (‖W‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt BW := Real.sqrt_le_sqrt hW_sq
  have hF : Tendsto
      (fun n => Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n))
      atTop atTop :=
    (Intrinsic.eigenFinset_tendsto (I := I) (M := M) q 0 0).comp
      hlim.mono.tendsto_atTop
  have hmem (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      ∀ᶠ n in atTop,
        i ∈ Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n) := by
    have hs : ∀ᶠ n in atTop,
        ({i} : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)) ⊆
          Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n) :=
      hF.eventually_ge_atTop {i}
    filter_upwards [hs] with n hn
    exact hn (Finset.mem_singleton_self i)
  have hu_coeff (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      Tendsto (fun n => (u n).coeff i) atTop (𝓝 (ulim t i)) := by
    refine ((hlim.convergence i).tendsto_at ht).congr' ?_
    filter_upwards [hmem i] with n hn
    rw [hu_def, scalarGalerkinVec_coeff, ite_eq_left hn]
  have hsub_coeff
      (a b : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real))
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      (a - b).coeff i = a.coeff i - b.coeff i := by
    simp only [sub_eq_add_neg, Tensor.SobolevScale.TensorHs.add_coeff, Tensor.SobolevScale.TensorHs.neg_coeff]
  have hd_coeff (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      Tendsto (fun n => (d n).coeff i) atTop (𝓝 0) := by
    have hc := (hu_coeff i).sub_const (W.coeff i)
    rw [hW_coeff i, sub_self] at hc
    refine hc.congr (fun n => ?_)
    rw [hd_def, hsub_coeff (u n) W i, hW_coeff i]
  let C : Real := Real.sqrt Bu + Real.sqrt BW
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hd_bound (n : Nat) : ‖d n‖ ≤ C := by
    calc
      ‖d n‖ = ‖u n - W‖ := by rw [hd_def]
      _ ≤ ‖u n‖ + ‖W‖ := norm_sub_le _ _
      _ ≤ Real.sqrt Bu + Real.sqrt BW := add_le_add (hu_norm n) hW_norm
      _ = C := rfl
  have hdown := Intrinsic.tendsto_of_coeff
    (I := I) (M := M) (g := q) (r := 0) (s := 0)
    (σ' := (m : Real)) (σ'' := ((m + 1 : Nat) : Real))
    hm d hC hd_bound hd_coeff
  have hinc_u (n : Nat) :
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0) hm.le (u n) =
        scalarGalerkinVec (I := I) (M := M) q
          (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n))
          (V (phi n) t) (m : Real) := by
    simpa only [hu_def] using
      scalarGalerkinVec_inc (I := I) (M := M) q
        (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n))
        (V (phi n) t) hm.le
  have hinc_W :
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0) hm.le W =
        galerkinLimHs hlim m t ht := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, hW_coeff i]
    rfl
  have hinc_d (n : Nat) :
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0) hm.le (d n) =
        scalarGalerkinVec (I := I) (M := M) q
            (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n))
            (V (phi n) t) (m : Real) -
          galerkinLimHs hlim m t ht := by
    rw [hd_def, map_sub, hinc_u n, hinc_W]
  have hnorm : Tendsto
      (fun n =>
        ‖scalarGalerkinVec (I := I) (M := M) q
            (Intrinsic.TensorHsInterpolationLimit.eigenFinset (I := I) (M := M) q 0 0 (phi n))
            (V (phi n) t) (m : Real) - galerkinLimHs hlim m t ht‖)
      atTop (𝓝 0) := by
    refine hdown.congr (fun n => ?_)
    rw [hinc_d n]
  have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  exact tendsto_sub_nhds_zero_iff.mp hsub

end DifferentialGeometry.RicciFlow.Entropy

end

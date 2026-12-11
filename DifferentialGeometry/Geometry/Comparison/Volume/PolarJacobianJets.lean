module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import DifferentialGeometry.Geometry.Comparison.Volume.PolarExpansion
public import DifferentialGeometry.Geometry.Comparison.Volume.PolarTwoJet
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.FirstJet

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Comparison.Volume

theorem iteratedDeriv_two_eq_of_hasDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G B : ℝ → V} {C : V} {x : ℝ}
    (hG : ∀ t, HasDerivAt G (B t) t) (hB : HasDerivAt B C x) :
    iteratedDeriv 2 G x = C := by
  have hderiv : deriv G = B := funext fun t ↦ (hG t).deriv
  rw [show 2 = 1 + 1 by omega, iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact hB.deriv

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates

theorem matrixCurve_det_sqrt_jets_at_identity
    {n : ℕ}
    (G B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun t ↦ G t i j))
    (hGB : ∀ t i j, HasDerivAt (fun s ↦ G s i j) (B t i j) t)
    (hBC : ∀ i j, HasDerivAt (fun t ↦ B t i j) (C i j) 0)
    (hG0 : G 0 = 1) (hB0 : B 0 = 0) :
    iteratedDeriv 1 (fun t ↦ (G t).det) 0 = 0 ∧
      iteratedDeriv 2 (fun t ↦ (G t).det) 0 = Matrix.trace C ∧
      iteratedDeriv 1 (fun t ↦ Real.sqrt (G t).det) 0 = 0 ∧
      iteratedDeriv 2 (fun t ↦ Real.sqrt (G t).det) 0 =
        (1 / 2 : ℝ) * Matrix.trace C := by
  classical
  have hGBmat : ∀ t, HasDerivAt G (B t) t := by
    intro t
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact hGB t i j
  have hBCmat : HasDerivAt B C 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact hBC i j
  have hdet (t : ℝ) : HasDerivAt (fun s ↦ (G s).det)
      (Matrix.trace ((G t).adjugate * B t)) t :=
    DifferentialGeometry.Analysis.Integration.Measure.Jacobian.hasDerivAt_det_eq_trace_adjugate_mul
      G (B t) t (hGB t)
  have hadj : ∀ i j, DifferentiableAt ℝ (fun t ↦ (G t).adjugate i j) 0 := by
    intro i j
    exact (DifferentialGeometry.Analysis.contDiff_adjugate_of_entries G hG i j).differentiable
      (by simp) 0
  have htrace : HasDerivAt
      (fun t ↦ Matrix.trace ((G t).adjugate * B t))
      (Matrix.trace C) 0 := by
    simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply]
    have houter : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
        (fun t ↦ ∑ j, (G t).adjugate i j * B t j i) (C i i) 0 := by
      intro i hi
      have hinner : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
          (fun t ↦ (G t).adjugate i j * B t j i)
          ((1 : Matrix (Fin n) (Fin n) ℝ) i j * C j i) 0 := by
        intro j hj
        have hmul := (hadj i j).hasDerivAt.mul (hBC j i)
        change HasDerivAt (fun t ↦ (G t).adjugate i j * B t j i) _ 0 at hmul
        rw [hG0, hB0] at hmul
        simpa only [Matrix.adjugate_one, Matrix.zero_apply, mul_zero,
          zero_add] using hmul
      have hsum : HasDerivAt
          (fun t ↦ ∑ j, (G t).adjugate i j * B t j i)
          (((1 : Matrix (Fin n) (Fin n) ℝ) * C) i i) 0 :=
        HasDerivAt.fun_sum hinner
      simpa only [Matrix.one_mul] using hsum
    exact HasDerivAt.fun_sum houter
  have hdetTwo : iteratedDeriv 2 (fun t ↦ (G t).det) 0 =
      Matrix.trace C :=
    iteratedDeriv_two_eq_of_hasDerivAt hdet htrace
  have hdetOneDeriv : deriv (fun t ↦ (G t).det) 0 = 0 := by
    rw [(hdet 0).deriv]
    rw [hG0, hB0]
    simp
  have hdetOne : iteratedDeriv 1 (fun t ↦ (G t).det) 0 = 0 := by
    rw [iteratedDeriv_one]
    exact hdetOneDeriv
  have hdetZero : (G 0).det = 1 := by
    rw [hG0, Matrix.det_one]
  have hpos : 0 < (G 0).det := by
    rw [hdetZero]
    norm_num
  have hsqrtOneHas :=
    DifferentialGeometry.Analysis.Integration.Measure.Jacobian.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
      G (B 0) 0 (hGB 0) hpos
  have hsqrtOne : iteratedDeriv 1
      (fun t ↦ Real.sqrt (G t).det) 0 = 0 := by
    rw [iteratedDeriv_one]
    have : HasDerivAt (fun t ↦ Real.sqrt (G t).det) 0 0 := by
      rw [hB0] at hsqrtOneHas
      simpa only [Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_mul]
        using hsqrtOneHas
    exact this.deriv
  have hG2 : ContDiffAt ℝ 2 G 0 := by
    have hpi : ContDiffAt ℝ 2
        (fun t : ℝ => fun i : Fin n => fun j : Fin n => G t i j) 0 := by
      rw [contDiffAt_pi]
      intro i
      rw [contDiffAt_pi]
      intro j
      exact (hG i j).contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
    exact hpi
  have hzero : deriv G 0 = 0 :=
    (hGBmat 0).deriv.trans (by rw [hB0])
  have hCeq : iteratedDeriv 2 G 0 = C :=
    iteratedDeriv_two_eq_of_hasDerivAt hGBmat hBCmat
  have hsqrtTwo : iteratedDeriv 2
      (fun t ↦ Real.sqrt (G t).det) 0 = (1 / 2 : ℝ) * Matrix.trace C := by
    have hmain :=
      Matrix.iteratedDeriv_two_sqrt_det_of_deriv_eq_zero hG2 hzero hpos
    simpa [hG0, hCeq] using hmain
  exact ⟨hdetOne, hdetTwo, hsqrtOne, hsqrtTwo⟩

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameMetric_first_jet_swap_last
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b c : E) :
    iteratedFDeriv ℝ 1 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        (fun _ ↦ a) b c =
      iteratedFDeriv ℝ 1 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        (fun _ ↦ a) c b := by
  have hmetric := intrinsicFrameMetric_contDiff (I := I) g hEnorm p
  have hsym : ∀ z b c,
      Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z b c =
        Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z c b := by
    intro z b c
    let hNorm : ∀ x : M, ∀ v : TangentSpace I x,
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) :=
      fun x v ↦ hEnorm x v
    change Coordinates.intrinsicFrameMetric (I := I) g hNorm p z b c =
      Coordinates.intrinsicFrameMetric (I := I) g hNorm p z c b
    rw [intrinsicFrameMetric_apply]
    exact g.symm _ _ _
  have hbc :=
    DifferentialGeometry.Geometry.Exponential.GaussLemma.iteratedFDeriv_one_eq_zero_of_apply_self_eq_inner
      (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) (hmetric.of_le (by simp)) hsym
      (fun z w ↦ intrinsicFrameMetric_radial (I := I) g hEnorm p z w) a b c
  have hcb :=
    DifferentialGeometry.Geometry.Exponential.GaussLemma.iteratedFDeriv_one_eq_zero_of_apply_self_eq_inner
      (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) (hmetric.of_le (by simp)) hsym
      (fun z w ↦ intrinsicFrameMetric_radial (I := I) g hEnorm p z w) a c b
  exact hbc.trans hcb.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameMetric_first_jet_diag_first
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a c : E) :
    iteratedFDeriv ℝ 1 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        (fun _ ↦ a) a c = 0 := by
  have hmetric := intrinsicFrameMetric_contDiff (I := I) g hEnorm p
  have hsym : ∀ z b c,
      Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z b c =
        Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z c b := by
    intro z b c
    let hNorm : ∀ x : M, ∀ v : TangentSpace I x,
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) :=
      fun x v ↦ hEnorm x v
    change Coordinates.intrinsicFrameMetric (I := I) g hNorm p z b c =
      Coordinates.intrinsicFrameMetric (I := I) g hNorm p z c b
    rw [intrinsicFrameMetric_apply]
    exact g.symm _ _ _
  exact
    DifferentialGeometry.Geometry.Exponential.GaussLemma.iteratedFDeriv_one_eq_zero_of_apply_self_eq_inner
      (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) (hmetric.of_le (by simp)) hsym
      (fun z w ↦ intrinsicFrameMetric_radial (I := I) g hEnorm p z w) a a c

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameMetric_first_jet_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b c : E) :
    iteratedFDeriv ℝ 1 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        (fun _ ↦ a) b c = 0 := by
  have hmetric := intrinsicFrameMetric_contDiff (I := I) g hEnorm p
  have hsym : ∀ z b c,
      Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z b c =
        Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z c b := by
    intro z b c
    let hNorm : ∀ x : M, ∀ v : TangentSpace I x,
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) :=
      fun x v ↦ hEnorm x v
    change Coordinates.intrinsicFrameMetric (I := I) g hNorm p z b c =
      Coordinates.intrinsicFrameMetric (I := I) g hNorm p z c b
    rw [intrinsicFrameMetric_apply]
    exact g.symm _ _ _
  exact
    DifferentialGeometry.Geometry.Exponential.GaussLemma.iteratedFDeriv_one_eq_zero_of_apply_self_eq_inner
      (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) (hmetric.of_le (by simp)) hsym
      (fun z w ↦ intrinsicFrameMetric_radial (I := I) g hEnorm p z w) a b c

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameGram_radial_first_jet_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u : E) (i j : Fin (Module.finrank ℝ E)) :
    iteratedDeriv 1 (fun t : ℝ ↦
      intrinsicFrameGram (I := I) g hEnorm p (t • u) i j) 0 = 0 := by
  let ei : E := (stdOrthonormalBasis ℝ E) i
  let ej : E := (stdOrthonormalBasis ℝ E) j
  let F : E → ℝ := fun z ↦ Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z ei ej
  have hmetric := intrinsicFrameMetric_contDiff (I := I) g hEnorm p
  have hF : ContDiff ℝ ∞ F :=
    (hmetric.clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ ei))).clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ ej))
  have hsym : ∀ z b c,
      Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z b c =
        Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z c b := by
    intro z b c
    let hNorm : ∀ x : M, ∀ v : TangentSpace I x,
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) :=
      fun x v ↦ hEnorm x v
    change Coordinates.intrinsicFrameMetric (I := I) g hNorm p z b c =
      Coordinates.intrinsicFrameMetric (I := I) g hNorm p z c b
    rw [intrinsicFrameMetric_apply]
    exact g.symm _ _ _
  have hambient : iteratedFDeriv ℝ 1 F 0 (fun _ ↦ u) = 0 := by
    dsimp only [F]
    rw [iteratedFDeriv_clm_apply_const_apply
        (hmetric.clm_apply
          (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ ei))) (by simp),
      iteratedFDeriv_clm_apply_const_apply hmetric (by simp)]
    exact
      DifferentialGeometry.Geometry.Exponential.GaussLemma.iteratedFDeriv_one_eq_zero_of_apply_self_eq_inner
        (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) (hmetric.of_le (by simp)) hsym
        (fun z w ↦ intrinsicFrameMetric_radial (I := I) g hEnorm p z w) u ei ej
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ u
  have hcomp := L.iteratedFDeriv_comp_right hF 0 (i := 1) (by simp)
  have happ := congrArg (fun A ↦ A (fun _ ↦ (1 : ℝ))) hcomp
  have hFL : F ∘ L = (fun t : ℝ ↦
      intrinsicFrameGram (I := I) g hEnorm p (t • u) i j) := by
    funext t
    simp only [Function.comp_apply, F, L,
      ContinuousLinearMap.toSpanSingleton_apply, intrinsicFrameGram, ei, ej]
  rw [hFL] at happ
  have hrhs :
      ((iteratedFDeriv ℝ 1 F (L 0)).compContinuousLinearMap
          (fun _ ↦ L)) (fun _ ↦ (1 : ℝ)) =
        iteratedFDeriv ℝ 1 F 0 (fun _ ↦ u) := by
    simp only [L, map_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact happ.trans (hrhs.trans hambient)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunch3_pole
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) :
    intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1) = p := by
  simp only [intrinsicLaunch3, zero_smul, add_zero]
  calc
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (0 : TangentSpace I p) 1 =
        Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (0 : TangentSpace I p) 0 := by
      simpa using Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
        (0 : TangentSpace I p) 0
    _ = p := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p 0

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJ_pole_one
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) :
    (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (0, 1) : E) = b := by
  let c : E := (normalFrame (I := I) g p).symm
    (show TangentSpace I p from b)
  have hc : (normalFrame (I := I) g p c : E) = b := by
    exact congrArg (fun v : TangentSpace I p ↦ (v : E))
      ((normalFrame (I := I) g p).apply_symm_apply
        (show TangentSpace I p from b))
  have hJ := congrArg (fun v ↦ (v : E))
    (intrinsicLaunchJ_zero (I := I) g hEnorm p 0 a b 1)
  have hframe := congrArg (fun v ↦ (v : E))
    (intrinsicFrame_deriv (I := I) g (fun x v ↦ hEnorm x v) p 0 c)
  have hframe0 := congrArg (fun D ↦ (D c : E))
    (intrinsicFrame_deriv_zero (I := I) g (fun x v ↦ hEnorm x v) p)
  rw [map_zero, hc] at hframe
  change (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (0, 1) : E) = b
  exact hJ.trans (hframe.symm.trans (hframe0.trans hc))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicMetricJet_two_zero_of_launch_jets
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u b : E)
    (hone : (intrinsicLaunchJet (I := I) g hEnorm p 0 u b 1 (0, 1) : E) = 0)
    (htwo : (intrinsicLaunchJet (I := I) g hEnorm p 0 u b 2 (0, 1) : E) =
      -(1 / 3 : ℝ) •
        (riemannOp (leviCivitaConnection (I := I) g) p
          (show TangentSpace I p from b)
          (show TangentSpace I p from u)
          (show TangentSpace I p from u) : E)) :
    intrinsicMetricJet (I := I) g hEnorm p 0 u b 2 0 =
      -(2 / 3 : ℝ) * g.inner p
        (riemannOp (leviCivitaConnection (I := I) g) p
          (show TangentSpace I p from b)
          (show TangentSpace I p from u)
          (show TangentSpace I p from u))
        (show TangentSpace I p from b) := by
  unfold intrinsicMetricJet
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.reduceSub,
    Nat.choose_self, Nat.choose_one_right, Nat.cast_ofNat,
    intrinsicLaunchJet_zero]
  rw [intrinsicLaunch3_pole (I := I) g hEnorm p u b]
  rw [intrinsicLaunchJ_pole_one (I := I) g hEnorm p u b]
  change 0 + g.inner p (show TangentSpace I p from b)
        (show TangentSpace I p from
          (intrinsicLaunchJet (I := I) g hEnorm p 0 u b 2 (0, 1) : E)) +
      2 * g.inner p
        (show TangentSpace I p from
          (intrinsicLaunchJet (I := I) g hEnorm p 0 u b 1 (0, 1) : E))
        (show TangentSpace I p from
          (intrinsicLaunchJet (I := I) g hEnorm p 0 u b 1 (0, 1) : E)) +
      g.inner p
        (show TangentSpace I p from
          (intrinsicLaunchJet (I := I) g hEnorm p 0 u b 2 (0, 1) : E))
        (show TangentSpace I p from b) =
      -(2 / 3 : ℝ) * g.inner p
        (riemannOp (leviCivitaConnection (I := I) g) p
          (show TangentSpace I p from b)
          (show TangentSpace I p from u)
          (show TangentSpace I p from u))
        (show TangentSpace I p from b)
  rw [hone, htwo]
  let R : TangentSpace I p :=
    riemannOp (leviCivitaConnection (I := I) g) p
      (show TangentSpace I p from b)
      (show TangentSpace I p from u)
      (show TangentSpace I p from u)
  change 0 + g.inner p (show TangentSpace I p from b) (-(1 / 3 : ℝ) • R) +
      2 * g.inner p (0 : TangentSpace I p) 0 +
      g.inner p (-(1 / 3 : ℝ) • R)
        (show TangentSpace I p from b) =
    -(2 / 3 : ℝ) * g.inner p R (show TangentSpace I p from b)
  have hinnerZero : g.inner p (0 : TangentSpace I p) 0 = 0 := by
    rw [map_zero]
  rw [hinnerZero]
  simp only [map_smul, smul_eq_mul, zero_add, mul_zero, add_zero]
  rw [g.symm p b]
  have hsmul : ((-(1 / 3 : ℝ) • (g.inner p) R)
      (show TangentSpace I p from b)) =
      -(1 / 3 : ℝ) * g.inner p R (show TangentSpace I p from b) := rfl
  rw [hsmul]
  ring

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameGram_radial_second_diag_of_launch_jets
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u : E) (i : Fin (Module.finrank ℝ E))
    (hone : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) : E) = 0)
    (htwo : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
        -(1 / 3 : ℝ) •
          (riemannOp (leviCivitaConnection (I := I) g) p
            (show TangentSpace I p from b)
            (show TangentSpace I p from a)
            (show TangentSpace I p from a) : E)) :
    iteratedDeriv 2 (fun t : ℝ ↦
      intrinsicFrameGram (I := I) g hEnorm p (t • u) i i) 0 =
      -(2 / 3 : ℝ) * g.inner p
        (riemannOp (leviCivitaConnection (I := I) g) p
          (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i))
          (normalFrame (I := I) g p u)
          (normalFrame (I := I) g p u))
        (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i)) := by
  let e : E := (stdOrthonormalBasis ℝ E) i
  let a : E := tangentSpaceModelContinuousLinearEquiv (I := I) p
    (normalFrame (I := I) g p u)
  let b : E := tangentSpaceModelContinuousLinearEquiv (I := I) p
    (normalFrame (I := I) g p e)
  let F : E → ℝ := fun z ↦ Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z e e
  have hmetric := intrinsicFrameMetric_contDiff (I := I) g hEnorm p
  have hF : ContDiff ℝ ∞ F :=
    (hmetric.clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ e))).clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ e))
  have hambient :
      iteratedFDeriv ℝ 2 F 0 (fun _ ↦ u) =
        iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          (fun _ ↦ u) e e := by
    dsimp only [F]
    rw [iteratedFDeriv_clm_apply_const_apply
        (hmetric.clm_apply
          (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ e))) (by norm_cast),
      iteratedFDeriv_clm_apply_const_apply hmetric (by norm_cast)]
  have hmetricJet := intrinsicFrameMetric_diag_jet
    (I := I) g hEnorm p 0 u e 2
  simp only [map_zero] at hmetricJet
  change iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
      (fun _ ↦ u) e e =
    intrinsicMetricJet (I := I) g hEnorm p 0 a b 2 0 at hmetricJet
  have hexpand := intrinsicMetricJet_two_zero_of_launch_jets
    (I := I) g hEnorm p a b (hone a b) (htwo a b)
  have hline :=
    DifferentialGeometry.iteratedDeriv_line_eq_iteratedFDeriv
      (F := F) (U := Set.univ) (n := 2) isOpen_univ
      (hF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).contDiffOn
      (u := u) (t := 0) (by simp)
  calc
    iteratedDeriv 2 (fun t : ℝ ↦
        intrinsicFrameGram (I := I) g hEnorm p (t • u) i i) 0 =
        iteratedDeriv 2 (fun s : ℝ ↦ F (s • u)) 0 := rfl
    _ = iteratedFDeriv ℝ 2 F 0 (fun _ ↦ u) := by
      simpa only [zero_smul] using hline
    _ = iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        (fun _ ↦ u) e e := hambient
    _ = intrinsicMetricJet (I := I) g hEnorm p 0 a b 2 0 := hmetricJet
    _ = -(2 / 3 : ℝ) * g.inner p
        (riemannOp (leviCivitaConnection (I := I) g) p
          (show TangentSpace I p from b)
          (show TangentSpace I p from a)
          (show TangentSpace I p from a))
        (show TangentSpace I p from b) := hexpand
    _ = -(2 / 3 : ℝ) * g.inner p
        (riemannOp (leviCivitaConnection (I := I) g) p
          (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i))
          (normalFrame (I := I) g p u)
          (normalFrame (I := I) g p u))
        (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i)) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem normalFrame_curvature_trace_eq_ricci
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) :
    ∑ i : Fin (Module.finrank ℝ E),
        g.inner p
          (riemannOp (leviCivitaConnection (I := I) g) p
            (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i))
            (normalFrame (I := I) g p u)
            (normalFrame (I := I) g p u))
          (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i)) =
      ricciTensor (I := I) g p
        (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) := by
  symm
  apply ricciTensor_eq_orthonormal_trace (I := I) g p
    (normalFrame (I := I) g p u) (normalFrame (I := I) g p u)
    (fun i ↦ normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i))
  intro i j
  rw [normalFrame_inner]
  exact (stdOrthonormalBasis ℝ E).inner_eq_ite i j

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameGram_radial_second_trace_of_launch_jets
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u : E)
    (hone : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) : E) = 0)
    (htwo : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
        -(1 / 3 : ℝ) •
          (riemannOp (leviCivitaConnection (I := I) g) p
            (show TangentSpace I p from b)
            (show TangentSpace I p from a)
            (show TangentSpace I p from a) : E)) :
    ∑ i : Fin (Module.finrank ℝ E),
        iteratedDeriv 2 (fun t : ℝ ↦
          intrinsicFrameGram (I := I) g hEnorm p (t • u) i i) 0 =
      -(2 / 3 : ℝ) * ricciTensor (I := I) g p
        (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) := by
  rw [← normalFrame_curvature_trace_eq_ricci (I := I) g p u,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact intrinsicFrameGram_radial_second_diag_of_launch_jets
    (I := I) g hEnorm p u i hone htwo

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameMetric_radial_second_trace_of_launch_jets
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u : E)
    (hone : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) : E) = 0)
    (htwo : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
        -(1 / 3 : ℝ) •
          (riemannOp (leviCivitaConnection (I := I) g) p
            (show TangentSpace I p from b)
            (show TangentSpace I p from a)
            (show TangentSpace I p from a) : E)) :
    ∑ i : Fin (Module.finrank ℝ E),
        iteratedDeriv 2
          (fun t : ℝ ↦ Coordinates.intrinsicFrameMetric (I := I) g hEnorm p (t • u)
            ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i)) 0 =
      -(2 / 3 : ℝ) * ricciTensor (I := I) g p
        (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) := by
  simpa only [intrinsicFrameGram] using
    intrinsicFrameGram_radial_second_trace_of_launch_jets
      (I := I) g hEnorm p u hone htwo

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem normalExpJacobian_radial_jets_of_launch_jets
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u : E)
    (hone : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) : E) = 0)
    (htwo : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
        -(1 / 3 : ℝ) •
          (riemannOp (leviCivitaConnection (I := I) g) p
            (show TangentSpace I p from b)
            (show TangentSpace I p from a)
            (show TangentSpace I p from a) : E)) :
    iteratedDeriv 1
        (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p (t • u)) 0 = 0 ∧
      iteratedDeriv 2
        (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p (t • u)) 0 =
        -(1 / 3 : ℝ) * ricciTensor (I := I) g p
          (normalFrame (I := I) g p u)
          (normalFrame (I := I) g p u) := by
  classical
  let G : ℝ → Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ := fun t ↦
    intrinsicFrameGram (I := I) g hEnorm p (t • u)
  let B : ℝ → Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ := fun t i j ↦
    deriv (fun s ↦ G s i j) t
  let C : Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ := fun i j ↦
    iteratedDeriv 2 (fun t ↦ G t i j) 0
  have hG : ∀ i j, ContDiff ℝ ∞ (fun t ↦ G t i j) := by
    intro i j
    have hmetric := intrinsicFrameMetric_apply_contDiff (I := I) g hEnorm p
      ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j)
    have hcomp := hmetric.comp
      (contDiff_id.smul (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ u)))
    convert hcomp using 1; rfl
  have hGB : ∀ t i j, HasDerivAt (fun s ↦ G s i j) (B t i j) t := by
    intro t i j
    exact ((hG i j).differentiable (by simp) t).hasDerivAt
  have hBC : ∀ i j, HasDerivAt (fun t ↦ B t i j) (C i j) 0 := by
    intro i j
    have hd : Differentiable ℝ (iteratedDeriv 1 (fun t ↦ G t i j)) :=
      (hG i j).differentiable_iteratedDeriv 1 (by simp)
    rw [iteratedDeriv_one] at hd
    have h := (hd 0).hasDerivAt
    change HasDerivAt (deriv (fun t ↦ G t i j))
      (iteratedDeriv 2 (fun t ↦ G t i j) 0) 0
    rw [show 2 = 1 + 1 by omega, iteratedDeriv_succ, iteratedDeriv_one]
    exact h
  have hG0 : G 0 = 1 := by
    simpa only [G, zero_smul] using intrinsicFrameGram_zero (I := I) g hEnorm p
  have hB0 : B 0 = 0 := by
    ext i j
    change deriv (fun s ↦ G s i j) 0 = 0
    rw [← iteratedDeriv_one]
    simpa only [G] using
      intrinsicFrameGram_radial_first_jet_zero (I := I) g hEnorm p u i j
  have hmatrix := matrixCurve_det_sqrt_jets_at_identity
    G B C hG hGB hBC hG0 hB0
  have htrace : Matrix.trace C =
      -(2 / 3 : ℝ) * ricciTensor (I := I) g p
        (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) := by
    change (∑ i, C i i) = _
    simpa only [C, G] using
      intrinsicFrameGram_radial_second_trace_of_launch_jets
        (I := I) g hEnorm p u hone htwo
  have hJfun :
      (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p (t • u)) =
        fun t ↦ Real.sqrt (G t).det := by
    funext t
    exact normalExpJacobian_eq_sqrt_det_intrFrameGram
      (I := I) g hEnorm p (t • u)
  constructor
  · rw [hJfun]
    exact hmatrix.2.2.1
  · rw [hJfun, hmatrix.2.2.2, htrace]
    ring

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem normalExpJacobian_radial_jets_of_intrLaunchJet_two_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u : E)
    (htwo : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
        -(1 / 3 : ℝ) •
          (riemannOp (leviCivitaConnection (I := I) g) p
            (show TangentSpace I p from b)
            (show TangentSpace I p from a)
            (show TangentSpace I p from a) : E)) :
    iteratedDeriv 1
        (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p (t • u)) 0 = 0 ∧
      iteratedDeriv 2
        (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p (t • u)) 0 =
        -(1 / 3 : ℝ) * ricciTensor (I := I) g p
          (normalFrame (I := I) g p u)
          (normalFrame (I := I) g p u) := by
  apply normalExpJacobian_radial_jets_of_launch_jets
    (I := I) g hEnorm p u (fun a b ↦ ?_) htwo
  exact congrArg (fun v ↦ (v : E))
    (intrinsicLaunchJet_one_zero (I := I) g hEnorm p a b)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem normalExpJacobian_radial_jets
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (u : E) :
    iteratedDeriv 1
        (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p (t • u)) 0 = 0 ∧
      iteratedDeriv 2
        (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p (t • u)) 0 =
        -(1 / 3 : ℝ) * ricciTensor (I := I) g p
          (normalFrame (I := I) g p u)
          (normalFrame (I := I) g p u) := by
  exact normalExpJacobian_radial_jets_of_intrLaunchJet_two_zero
    (I := I) g hEnorm p u
    (fun a b ↦ intrinsicLaunchJet_two_zero (I := I) g hEnorm p a b)

end DifferentialGeometry.Geometry.Comparison.Volume

end

section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem iteratedDeriv_radial_eq_iteratedFDeriv_apply
    {F : E → ℝ} {U : Set E} (hU : IsOpen U)
    {n : ℕ} (hF : ContDiffOn ℝ n F U)
    {u : E} {t : ℝ} (ht : t • u ∈ U) :
    iteratedDeriv n (fun s : ℝ ↦ F (s • u)) t =
      iteratedFDeriv ℝ n F (t • u) (fun _ ↦ u) :=
  DifferentialGeometry.iteratedDeriv_line_eq_iteratedFDeriv hU hF ht

theorem exists_uniform_radial_taylor_remainder
    {F : E → ℝ} {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hF : ContDiffOn ℝ 3 F U)
    (a : ℝ) (q : E → ℝ)
    (hzero : F 0 = a)
    (hfirst : ∀ u : Metric.sphere (0 : E) 1,
      iteratedDeriv 1 (fun t : ℝ ↦ F (t • (u : E))) 0 = 0)
    (hsecond : ∀ u : Metric.sphere (0 : E) 1,
      iteratedDeriv 2 (fun t : ℝ ↦ F (t • (u : E))) 0 = q u) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Metric.sphere (0 : E) 1) (t : ℝ),
        t ∈ Set.Icc 0 ρ →
          |F (t • (u : E)) - (a + (q u / 2) * t ^ 2)| ≤ C * t ^ 3 := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hclosedU : Metric.closedBall (0 : E) ρ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hεU
  have hD3cont : ContinuousOn (fun z : E ↦ ‖iteratedFDeriv ℝ 3 F z‖)
      (Metric.closedBall (0 : E) ρ) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hF hU le_rfl).norm).mono hclosedU
  have hD3bdd : BddAbove
      ((fun z : E ↦ ‖iteratedFDeriv ℝ 3 F z‖) ''
        Metric.closedBall (0 : E) ρ) :=
    (isCompact_closedBall (0 : E) ρ).bddAbove_image hD3cont
  obtain ⟨B, hB⟩ := bddAbove_def.mp hD3bdd
  let B0 : ℝ := max 0 B
  have hB0 : 0 ≤ B0 := le_max_left 0 B
  have hD3le : ∀ z ∈ Metric.closedBall (0 : E) ρ,
      ‖iteratedFDeriv ℝ 3 F z‖ ≤ B0 := by
    intro z hz
    exact (hB _ ⟨z, hz, rfl⟩).trans (le_max_right 0 B)
  refine ⟨ρ, hρ, B0 / 2, div_nonneg hB0 (by norm_num), ?_⟩
  intro u t ht
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ (u : E)
  have hu_norm : ‖(u : E)‖ = 1 := by
    have hu := u.property
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact hu
  have hmaps : Set.Icc 0 ρ ⊆ L ⁻¹' U := by
    intro s hs
    apply hclosedU
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖s • (u : E)‖ ≤ ρ
    rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_of_nonneg hs.1]
    exact hs.2
  have hradial : ContDiffOn ℝ 3 (fun s : ℝ ↦ F (s • (u : E)))
      (Set.Icc 0 ρ) := by
    have hcomp : ContDiffOn ℝ 3 (F ∘ L) (L ⁻¹' U) :=
      hF.comp_continuousLinearMap L
    exact (hcomp.mono hmaps).congr fun s _ ↦ by
      simp only [Function.comp_apply, L,
        ContinuousLinearMap.toSpanSingleton_apply]
  have hthird : ∀ s ∈ Set.Icc 0 ρ,
      ‖iteratedDerivWithin 3 (fun x : ℝ ↦ F (x • (u : E)))
        (Set.Icc 0 ρ) s‖ ≤ B0 := by
    intro s hs
    have hsU : s • (u : E) ∈ U := hmaps hs
    have hsCont : ContDiffAt ℝ 3 (fun x : ℝ ↦ F (x • (u : E))) s := by
      have hpreopen : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
      have hsPre : s ∈ L ⁻¹' U := hmaps hs
      have hcomp : ContDiffOn ℝ 3 (F ∘ L) (L ⁻¹' U) :=
        hF.comp_continuousLinearMap L
      have := hcomp.contDiffAt (hpreopen.mem_nhds hsPre)
      exact this.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Function.comp_apply, L,
            ContinuousLinearMap.toSpanSingleton_apply])
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hρ) hsCont hs]
    rw [iteratedDeriv_radial_eq_iteratedFDeriv_apply hU hF hsU]
    refine (iteratedFDeriv ℝ 3 F (s • (u : E))).le_opNorm
      (fun _ ↦ (u : E)) |>.trans ?_
    rw [Finset.prod_const, Finset.card_fin, hu_norm, one_pow, mul_one]
    apply hD3le
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      hu_norm, mul_one, abs_of_nonneg hs.1]
    exact hs.2
  have htaylor := taylor_mean_remainder_bound (n := 2) hradial ht hthird
  have hpreopen : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hzeroPre : (0 : ℝ) ∈ L ⁻¹' U := by
    simpa only [Set.mem_preimage, map_zero] using h0U
  have hcomp : ContDiffOn ℝ 3 (F ∘ L) (L ⁻¹' U) :=
    hF.comp_continuousLinearMap L
  have hzeroCont3 : ContDiffAt ℝ 3
      (fun x : ℝ ↦ F (x • (u : E))) 0 := by
    have hz := hcomp.contDiffAt (hpreopen.mem_nhds hzeroPre)
    exact hz.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Function.comp_apply, L,
          ContinuousLinearMap.toSpanSingleton_apply])
  have hzeroCont : ContDiffAt ℝ 2 (fun x : ℝ ↦ F (x • (u : E))) 0 :=
    hzeroCont3.of_le (by norm_num)
  have hfirstWithin : iteratedDerivWithin 1
      (fun x : ℝ ↦ F (x • (u : E))) (Set.Icc 0 ρ) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hρ)
      (hzeroCont.of_le (by norm_num)) (show (0 : ℝ) ∈ Set.Icc 0 ρ from
        ⟨le_rfl, hρ.le⟩)]
    exact hfirst u
  have hsecondWithin : iteratedDerivWithin 2
      (fun x : ℝ ↦ F (x • (u : E))) (Set.Icc 0 ρ) 0 = q u := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hρ)
      hzeroCont (show (0 : ℝ) ∈ Set.Icc 0 ρ from ⟨le_rfl, hρ.le⟩)]
    exact hsecond u
  have hpoly : taylorWithinEval (fun x : ℝ ↦ F (x • (u : E))) 2
      (Set.Icc 0 ρ) 0 t = a + (q u / 2) * t ^ 2 := by
    norm_num [taylorWithinEval_succ, hzero, hfirstWithin, hsecondWithin]
    ring
  rw [hpoly, Real.norm_eq_abs] at htaylor
  convert htaylor using 1
  ring

variable [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem normalExpJacobian_uniform_taylor_remainder_of_radial_jets
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (hjets : ∀ u : Metric.sphere (0 : E) 1,
      iteratedDeriv 1
          (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p
            (t • (u : E))) 0 = 0 ∧
      iteratedDeriv 2
          (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p
            (t • (u : E))) 0 =
        -(1 / 3 : ℝ) * ricciTensor (I := I) g p
          (normalFrame (I := I) g p (u : E))
          (normalFrame (I := I) g p (u : E))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Metric.sphere (0 : E) 1) (t : ℝ),
        t ∈ Set.Icc 0 ρ →
          |normalExpJacobian (I := I) g hEnorm p (t • (u : E)) -
            (1 - (1 / 6 : ℝ) * ricciTensor (I := I) g p
              (normalFrame (I := I) g p (u : E))
              (normalFrame (I := I) g p (u : E)) * t ^ 2)| ≤
            C * t ^ 3 := by
  let U : Set E := {z : E | normalFrame (I := I) g p z ∈
    SegmentInt (I := I) g hEnorm p}
  have hU : IsOpen U := by
    exact (isOpen_segInt (I := I) g hEnorm p).preimage
      (normalFrame (I := I) (E := E) g p).continuous
  have h0U : (0 : E) ∈ U := by
    change normalFrame (I := I) g p (0 : E) ∈
      SegmentInt (I := I) g hEnorm p
    refine ⟨2, by norm_num, ?_⟩
    simpa only [map_zero, smul_zero] using
      (segmentDom_zero (I := I) g hEnorm p)
  have hJ : ContDiffOn ℝ 3
      (normalExpJacobian (I := I) g hEnorm p) U :=
    (normalExpJacobian_contDiffOn_segInt
      (I := I) g hEnorm p).of_le (by norm_cast)
  let q : E → ℝ := fun u ↦ -(1 / 3 : ℝ) * ricciTensor (I := I) g p
    (normalFrame (I := I) g p u) (normalFrame (I := I) g p u)
  obtain ⟨ρ, hρ, C, hC, hrem⟩ := exists_uniform_radial_taylor_remainder
    hU h0U hJ 1 q (normalExpJacobian_zero (I := I) g hEnorm p)
    (fun u ↦ (hjets u).1) (fun u ↦ by simpa only [q] using (hjets u).2)
  refine ⟨ρ, hρ, C, hC, fun u t ht ↦ ?_⟩
  have hcoeff : 1 + (q (u : E) / 2) * t ^ 2 =
      1 - (1 / 6 : ℝ) * ricciTensor (I := I) g p
        (normalFrame (I := I) g p (u : E))
        (normalFrame (I := I) g p (u : E)) * t ^ 2 := by
    dsimp only [q]
    ring
  rw [← hcoeff]
  exact hrem u t ht

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem normalPolarJacobian_uniform_taylor_remainder_of_radial_jets
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (hjets : ∀ u : Metric.sphere (0 : E) 1,
      iteratedDeriv 1
          (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p
            (t • (u : E))) 0 = 0 ∧
      iteratedDeriv 2
          (fun t : ℝ ↦ normalExpJacobian (I := I) g hEnorm p
            (t • (u : E))) 0 =
        -(1 / 3 : ℝ) * ricciTensor (I := I) g p
          (normalFrame (I := I) g p (u : E))
          (normalFrame (I := I) g p (u : E))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Metric.sphere (0 : E) 1) (t : ℝ),
        t ∈ Set.Icc 0 ρ →
          |normalPolarJacobian (I := I) g hEnorm p t u -
            t ^ (Module.finrank ℝ E - 1) *
              (1 - (1 / 6 : ℝ) * ricciTensor (I := I) g p
                (normalFrame (I := I) g p (u : E))
                (normalFrame (I := I) g p (u : E)) * t ^ 2)| ≤
            C * t ^ (Module.finrank ℝ E - 1) * t ^ 3 := by
  obtain ⟨ρ, hρ, C, hC, hrem⟩ :=
    normalExpJacobian_uniform_taylor_remainder_of_radial_jets
      (I := I) g hEnorm p hjets
  refine ⟨ρ, hρ, C, hC, fun u t ht ↦ ?_⟩
  let A : ℝ := 1 - (1 / 6 : ℝ) * ricciTensor (I := I) g p
    (normalFrame (I := I) g p (u : E))
    (normalFrame (I := I) g p (u : E)) * t ^ 2
  have hpow : 0 ≤ t ^ (Module.finrank ℝ E - 1) := pow_nonneg ht.1 _
  calc
    |normalPolarJacobian (I := I) g hEnorm p t u -
        t ^ (Module.finrank ℝ E - 1) * A| =
        t ^ (Module.finrank ℝ E - 1) *
          |normalExpJacobian (I := I) g hEnorm p (t • (u : E)) - A| := by
            rw [normalPolarJacobian_eq, ← mul_sub, abs_mul,
              abs_of_nonneg hpow]
    _ ≤ t ^ (Module.finrank ℝ E - 1) * (C * t ^ 3) :=
      mul_le_mul_of_nonneg_left (hrem u t ht) hpow
    _ = C * t ^ (Module.finrank ℝ E - 1) * t ^ 3 := by ring

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

section

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem normalExpJacobian_uniform_taylor_remainder
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Metric.sphere (0 : E) 1) (t : ℝ),
        t ∈ Set.Icc 0 ρ →
          |normalExpJacobian (I := I) g hEnorm p (t • (u : E)) -
            (1 - (1 / 6 : ℝ) * ricciTensor (I := I) g p
              (normalFrame (I := I) g p (u : E))
              (normalFrame (I := I) g p (u : E)) * t ^ 2)| ≤
            C * t ^ 3 := by
  apply normalExpJacobian_uniform_taylor_remainder_of_radial_jets
    (I := I) g hEnorm p
  intro u
  exact normalExpJacobian_radial_jets (I := I) g hEnorm p (u : E)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem normalPolarJacobian_uniform_taylor_remainder
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Metric.sphere (0 : E) 1) (t : ℝ),
        t ∈ Set.Icc 0 ρ →
          |normalPolarJacobian (I := I) g hEnorm p t u -
            t ^ (Module.finrank ℝ E - 1) *
              (1 - (1 / 6 : ℝ) * ricciTensor (I := I) g p
                (normalFrame (I := I) g p (u : E))
                (normalFrame (I := I) g p (u : E)) * t ^ 2)| ≤
            C * t ^ (Module.finrank ℝ E - 1) * t ^ 3 := by
  apply normalPolarJacobian_uniform_taylor_remainder_of_radial_jets
    (I := I) g hEnorm p
  intro u
  exact normalExpJacobian_radial_jets (I := I) g hEnorm p (u : E)

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

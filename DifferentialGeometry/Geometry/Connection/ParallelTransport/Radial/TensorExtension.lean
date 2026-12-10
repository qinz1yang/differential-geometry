module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.Basic
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Naturality
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial

open _root_.Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.TensorField
open scoped _root_.Manifold ContDiff _root_.Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [manifoldOne : IsManifold I 1 M]
variable [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [NeZero (Module.finrank ℝ E)]
variable [T2Space (TangentBundle I M)]
variable [boundaryless : I.Boundaryless]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
private theorem inner0S_four_orthonormalBasis_sq
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : Tensor04At (I := I) (M := M) x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 4 A B =
      ∑ I0 : Fin 4 → Fin 3,
        A (fun a => basis (I0 a)) * B (fun a => basis (I0 a)) := by
  classical
  let gInv : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv := by
    intro i j
    constructor
    · calc
        (∑ k : Fin 3, gInv i k * g.inner x (basis k) (basis j))
            = g.inner x (basis i) (basis j) := by
              rw [Finset.sum_eq_single i]
              · simp [gInv]
              · intro k _ hk
                have hik : i ≠ k := Ne.symm hk
                simp [gInv, hik]
              · intro hi
                exact False.elim (hi (Finset.mem_univ i))
        _ = if i = j then 1 else 0 := by
              simpa [delta3] using horth i j
    · calc
        (∑ k : Fin 3, g.inner x (basis i) (basis k) * gInv k j)
            = g.inner x (basis i) (basis j) := by
              rw [Finset.sum_eq_single j]
              · simp [gInv]
              · intro k _ hk
                have hkj : k ≠ j := Ne.symm (Ne.symm hk)
                simp [gInv, hkj]
              · intro hj
                exact False.elim (hj (Finset.mem_univ j))
        _ = if i = j then 1 else 0 := by
              simpa [delta3] using horth i j
  have hdelta : ∀ I0 J0 : Fin 4 → Fin 3,
      (∏ a : Fin 4, gInv (I0 a) (J0 a)) = if I0 = J0 then 1 else 0 := by
    intro I0 J0
    by_cases hIJ : I0 = J0
    · subst J0
      simp [gInv]
    · have hne : ∃ a : Fin 4, I0 a ≠ J0 a := by
        by_contra h
        apply hIJ
        funext a
        by_contra hne'
        exact h ⟨a, hne'⟩
      rcases hne with ⟨a, hne⟩
      have hzero : gInv (I0 a) (J0 a) = 0 := by
        simp [gInv, hne]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) hzero]
      rw [ite_eq_right hIJ]
  calc
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 4 A B
        = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordInner0S (I := I) (x := x) 4 gInv A B basis := by
            exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_eq_coord (I := I) g x 4 basis gInv hinv A B
    _ = ∑ I0 : Fin 4 → Fin 3, ∑ J0 : Fin 4 → Fin 3,
          (∏ a : Fin 4, gInv (I0 a) (J0 a)) * A (fun a => basis (I0 a)) *
            B (fun a => basis (J0 a)) := by
          unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordInner0S
          apply Finset.sum_congr rfl
          intro I0 _
          apply Finset.sum_congr rfl
          intro J0 _
          simp
    _ = ∑ I0 : Fin 4 → Fin 3, A (fun a => basis (I0 a)) * B (fun a => basis (I0 a)) := by
          apply Finset.sum_congr rfl
          intro I0 _
          simp_rw [hdelta I0]
          rw [Finset.sum_eq_single I0]
          · simp
          · intro J0 _ hJ0
            rw [ite_eq_right (Ne.symm hJ0)]
            ring
          · intro hJ0
            exact False.elim (hJ0 (Finset.mem_univ I0))

section RadialTransportLinear

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialParallelTransportSection_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < Geodesic.radialRadius (I := I) g p)
    (u w : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radialParallelTransportSection (I := I) g p hX (u + w) t =
      radialParallelTransportSection (I := I) g p hX u t +
        radialParallelTransportSection (I := I) g p hX w t := by
  classical
  let γ : ℝ → M := fun s => expMap (I := I) g p (s • X)
  let Puv : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX (u + w)
  let Pu : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX u
  let Pw : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX w
  let Y₁ : ℝ → E := chartRepAt (I := I) γ Puv 0
  let Y₂ : ℝ → E := chartRepAt (I := I) γ Pu 0 + chartRepAt (I := I) γ Pw 0
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let U : Set ℝ := {s : ℝ | ‖s • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p}
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := by
    intro s hs
    exact Geodesic.norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX (hIcc_sub hs)
  have hcd : ContDiffOn ℝ 2 (chartCurve (I := I) p γ) U := by
    simpa [γ, U] using (Geodesic.radialCurve_chartCurve_contDiffOn (I := I) g p (v := X))
  have hcd1 : ContDiffOn ℝ 1 (chartCurve (I := I) p γ) U :=
    hcd.of_le (WithTop.coe_le_coe.2 (by norm_num : (1 : ℕ∞) ≤ (2 : ℕ∞)))
  have hu : ContinuousOn (fun τ : ℝ => deriv (chartCurve (I := I) p γ) τ) (Set.Icc 0 1) := by
    have hd : ContDiffOn ℝ 0 (deriv (chartCurve (I := I) p γ)) U :=
      hcd1.deriv_of_isOpen (Geodesic.radialCurve_domain_isOpen (I := I) g p X)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ (1 : WithTop ℕ∞))
    exact (hd.continuousOn).mono hsub
  have hγ : ContinuousOn (chartCurve (I := I) p γ) (Set.Icc 0 1) := by
    have hφ : ContinuousOn (extChartAt I p) (extChartAt I p).source :=
      continuousOn_extChartAt (I := I) p
    have hmaps : Set.MapsTo γ (Set.Icc 0 1) (extChartAt I p).source := by
      intro s hs
      rw [extChartAt_source]
      exact Geodesic.radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc_sub hs)
    have hγcont : ContinuousOn γ U :=
      (Geodesic.radialCurve_contMDiffOn_two (I := I) g p (v := X)).continuousOn
    exact hφ.comp (hγcont.mono hsub) hmaps
  have hsrc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ (chartAt H p).source := by
    intro τ hτ
    exact Geodesic.radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc_sub hτ)
  have hODE : ∀ (η₀ : TangentSpace I p), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0)
        (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ)
          (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0 τ)
          (chartCurve (I := I) p γ τ))
        (Set.Icc (0 : ℝ) 1) τ := by
    intro η₀ τ hτ
    have hd := radialParallelTransportSection_ode (I := I) g p hX η₀ (hIcc_sub hτ)
    exact hd.mono (by intro s hs; exact hIcc_sub hs)
  have hY₁ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₁
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γ) τ) (Y₁ τ) (chartCurve (I := I) p γ τ))
      (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hd := hODE (u + w) τ hτ
    simpa [Y₁, Puv] using hd
  have hY₂ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₂
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γ) τ) (Y₂ τ) (chartCurve (I := I) p γ τ))
      (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hdu := hODE u τ hτ
    have hdw := hODE w τ hτ
    have hsum := hdu.add hdw
    have hfun : (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 +
          chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0) = Y₂ := by
      rfl
    have hderiv : - chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ)
          (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 τ)
          (chartCurve (I := I) p γ τ) +
        - chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ)
          (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0 τ)
          (chartCurve (I := I) p γ τ) =
        - chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ) (Y₂ τ) (chartCurve (I := I) p γ τ) := by
        rw [show Y₂ τ = chartRepAt (I := I) γ Pu 0 τ + chartRepAt (I := I) γ Pw 0 τ by rfl]
        rw [show chartRepAt (I := I) γ Pu 0 τ = chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 τ by rfl]
        rw [show chartRepAt (I := I) γ Pw 0 τ = chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0 τ by rfl]
        rw [ParallelTransport.contraction_add_right]
        abel
    convert hsum using 1
    · exact hderiv.symm
  have h0eq : Y₁ 0 = Y₂ 0 := by
    dsimp [Y₁, Y₂]
    have h1 : (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
        (radialParallelTransportSection (I := I) g p hX (u + w) 0) =
      (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) u +
        (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) w := by
      rw [radialParallelTransportSection_initial (I := I) g p hX (u + w)]
      exact map_add ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)) u w
    simpa [Puv, Pu, Pw, radialParallelTransportSection_initial] using h1
  have hEq01 : Set.EqOn Y₁ Y₂ (Set.Icc (0 : ℝ) 1) :=
    ParallelTransport.Construction.parallel_local_uniqueness_on_Icc (I := I) g p γ
      (fun τ => deriv (chartCurve (I := I) p γ) τ) ⟨le_rfl, by norm_num⟩
      hu hγ hsrc hY₁ hY₂ h0eq
  have hEq_t : Y₁ t = Y₂ t := hEq01 ht
  have hchart : chartRepAt (I := I) γ Puv 0 t = chartRepAt (I := I) γ Pu 0 t + chartRepAt (I := I) γ Pw 0 t := by
    simpa [Y₁, Y₂] using hEq_t
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc t ht
  have hsec : Puv t = Pu t + Pw t := by
    change (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Puv t) =
      (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pu t) +
        (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pw t) at hchart
    rw [show γ 0 = p from (Geodesic.radialCurve_zero (I := I) g p X)] at hchart
    have hround_l : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Puv t)) = Puv t :=
      (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Puv t)
    have hround_r : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Pu t) +
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Pw t)) = Pu t + Pw t := by
      rw [map_add]
      rw [(trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pu t)]
      rw [(trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pw t)]
    exact hround_l.symm.trans ((congrArg ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)) hchart).trans hround_r)
  simpa [Puv, Pu, Pw, γ] using hsec

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialParallelTransportSection_smul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < Geodesic.radialRadius (I := I) g p)
    (c : ℝ) (u : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radialParallelTransportSection (I := I) g p hX (c • u) t =
      c • radialParallelTransportSection (I := I) g p hX u t := by
  classical
  let γ : ℝ → M := fun s => expMap (I := I) g p (s • X)
  let Pcu : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX (c • u)
  let Pu : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX u
  let Y₁ : ℝ → E := chartRepAt (I := I) γ Pcu 0
  let Y₂ : ℝ → E := c • chartRepAt (I := I) γ Pu 0
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro s hs
    exact ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) hs.1,
      le_trans hs.2 (by norm_num : (1 : ℝ) ≤ 2)⟩
  let U : Set ℝ := {s : ℝ | ‖s • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p}
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := by
    intro s hs
    exact Geodesic.norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX (hIcc_sub hs)
  have hcd : ContDiffOn ℝ 2 (chartCurve (I := I) p γ) U :=
    Geodesic.radialCurve_chartCurve_contDiffOn (I := I) g p (v := X)
  have hcd1 : ContDiffOn ℝ 1 (chartCurve (I := I) p γ) U :=
    hcd.of_le (WithTop.coe_le_coe.2 (by norm_num : (1 : ℕ∞) ≤ (2 : ℕ∞)))
  have hu : ContinuousOn (fun τ : ℝ => deriv (chartCurve (I := I) p γ) τ) (Set.Icc 0 1) := by
    have hd : ContDiffOn ℝ 0 (deriv (chartCurve (I := I) p γ)) U :=
      hcd1.deriv_of_isOpen (Geodesic.radialCurve_domain_isOpen (I := I) g p X)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ (1 : WithTop ℕ∞))
    exact hd.continuousOn.mono hsub
  have hγ : ContinuousOn (chartCurve (I := I) p γ) (Set.Icc 0 1) :=
    hcd.continuousOn.mono hsub
  have hsrc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ (chartAt H p).source := by
    intro τ hτ
    exact Geodesic.radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc_sub hτ)
  have hODE : ∀ (η₀ : TangentSpace I p), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0)
        (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ)
          (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0 τ)
          (chartCurve (I := I) p γ τ))
        (Set.Icc (0 : ℝ) 1) τ := by
    intro η₀ τ hτ
    exact (radialParallelTransportSection_ode (I := I) g p hX η₀ (hIcc_sub hτ)).mono hIcc_sub
  have hY₁ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₁
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γ) τ) (Y₁ τ) (chartCurve (I := I) p γ τ))
      (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    exact hODE (c • u) τ hτ
  have hY₂ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₂
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γ) τ) (Y₂ τ) (chartCurve (I := I) p γ τ))
      (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    change HasDerivWithinAt (c • chartRepAt (I := I) γ Pu 0)
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γ) τ)
        (c • chartRepAt (I := I) γ Pu 0 τ) (chartCurve (I := I) p γ τ))
      (Set.Icc (0 : ℝ) 1) τ
    rw [ParallelTransport.contraction_smul_right, ← smul_neg]
    exact (hODE u τ hτ).const_smul c
  have h0eq : Y₁ 0 = Y₂ 0 := by
    change (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
        (radialParallelTransportSection (I := I) g p hX (c • u) 0) =
      c • (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
        (radialParallelTransportSection (I := I) g p hX u 0)
    rw [radialParallelTransportSection_initial (I := I) g p hX (c • u),
      radialParallelTransportSection_initial (I := I) g p hX u]
    exact map_smul
      ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)) c u
  have hEq01 : Set.EqOn Y₁ Y₂ (Set.Icc (0 : ℝ) 1) :=
    ParallelTransport.Construction.parallel_local_uniqueness_on_Icc (I := I) g p γ
      (fun τ => deriv (chartCurve (I := I) p γ) τ) ⟨le_rfl, by norm_num⟩
      hu hγ hsrc hY₁ hY₂ h0eq
  have hchart : chartRepAt (I := I) γ Pcu 0 t = c • chartRepAt (I := I) γ Pu 0 t :=
    hEq01 ht
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc t ht
  have hsec : Pcu t = c • Pu t := by
    change (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pcu t) =
      c • (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pu t) at hchart
    rw [show γ 0 = p from (Geodesic.radialCurve_zero (I := I) g p X)] at hchart
    have hround := congrArg ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)) hchart
    rw [(trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pcu t),
      map_smul,
      (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pu t)] at hround
    exact hround
  exact hsec

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialTransportSection_linear_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    (u w : TangentSpace I p) (y : M) :
    radialTransportSection g p (u + w) y =
      radialTransportSection g p u y + radialTransportSection g p w y := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain (I := I) g p
  · rw [radialTransportSection]
    have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < Geodesic.radialRadius (I := I) g p := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_left hcond]
    exact radialParallelTransportSection_add (I := I) g p hcond.2 u w (t := 1)
      ⟨by norm_num, by norm_num⟩
  · have hnot : ¬(y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < Geodesic.radialRadius (I := I) g p) := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_right hnot]
    simp

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialTransportSection_linear_smul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    (c : ℝ) (u : TangentSpace I p) (y : M) :
    radialTransportSection g p (c • u) y = c • radialTransportSection g p u y := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain (I := I) g p
  · rw [radialTransportSection]
    have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < Geodesic.radialRadius (I := I) g p := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_left hcond]
    exact radialParallelTransportSection_smul (I := I) g p hcond.2 c u (t := 1)
      ⟨by norm_num, by norm_num⟩
  · have hnot : ¬(y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < Geodesic.radialRadius (I := I) g p) := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_right hnot]
    simp

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private lemma radialParallelTransportSection_chartGram_hasDerivAt_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < Geodesic.radialRadius (I := I) g p)
    (u w : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    let _ := manifoldOne
    let _ := boundaryless
    HasDerivAt (fun τ : ℝ =>
      chartGramAlongCurve (I := I) g p (fun τ0 : ℝ => expMap (I := I) g p (τ0 • X))
        (chartRepAt (I := I) (fun τ0 : ℝ => expMap (I := I) g p (τ0 • X))
          (radialParallelTransportSection (I := I) g p hX u) 0)
        (chartRepAt (I := I) (fun τ0 : ℝ => expMap (I := I) g p (τ0 • X))
          (radialParallelTransportSection (I := I) g p hX w) 0) τ) 0 t := by
  dsimp only
  classical
  let γ : ℝ → M := fun t0 => expMap (I := I) g p (t0 • X)
  let Pu : ∀ t0, TangentSpace I (γ t0) := radialParallelTransportSection (I := I) g p hX u
  let Pw : ∀ t0, TangentSpace I (γ t0) := radialParallelTransportSection (I := I) g p hX w
  let V : ℝ → E := chartRepAt (I := I) γ Pu 0
  let W : ℝ → E := chartRepAt (I := I) γ Pw 0
  let uPrime : ℝ → E := fun t0 => deriv (chartCurve (I := I) p γ) t0
  let o : Set ℝ := Set.Ioo (-1 : ℝ) 2
  have hdom : ∀ t0 : ℝ, t0 ∈ o → ‖t0 • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    intro t0 ht0
    exact Geodesic.norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX ⟨ht0.1.le, ht0.2.le⟩
  have hIcc : ∀ t0 : ℝ, t0 ∈ o → t0 ∈ Set.Icc (-1 : ℝ) 2 := by
    intro t0 ht0
    exact ⟨ht0.1.le, ht0.2.le⟩
  have hγdiff : ∀ t0 : ℝ, t0 ∈ o → DifferentiableAt ℝ (chartCurve (I := I) p γ) t0 := by
    intro t0 ht0
    let U : Set ℝ := {u0 : ℝ | ‖u0 • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p}
    have hcd : ContDiffOn ℝ 2 (chartCurve (I := I) p γ) U := by
      simpa [γ, U] using (Geodesic.radialCurve_chartCurve_contDiffOn (I := I) g p (v := X))
    have hUnhd : U ∈ 𝓝 t0 := (Geodesic.radialCurve_domain_isOpen (I := I) g p X).mem_nhds (hdom t0 ht0)
    exact (hcd.contDiffAt hUnhd).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hsrc_o : ∀ t0 ∈ o, γ t0 ∈ (chartAt H p).source := by
    intro t0 ht0
    exact Geodesic.radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc t0 ht0)
  have hmem : ∀ t0 ∈ o, chartCurve (I := I) p γ t0 ∈ interior (extChartAt I p).target := by
    intro t0 ht0
    have hxsrc : γ t0 ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact hsrc_o t0 ht0
    have hxtarget : chartCurve (I := I) p γ t0 ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source hxsrc
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p hxtarget
  have hVpar : IsParallelChart (I := I) g p γ uPrime V o := by
    constructor
    · intro t0 ht0
      exact (hγdiff t0 ht0).hasDerivAt
    · intro t0 ht0
      have hd := radialParallelTransportSection_ode (I := I) g p hX u (hIcc t0 ht0)
      have hd' : HasDerivAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0)
          (- chartChristoffelContraction (I := I) g p (uPrime t0)
            (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 t0)
            (chartCurve (I := I) p γ t0)) t0 :=
        hd.hasDerivAt (Icc_mem_nhds ht0.1 ht0.2)
      simpa [V, Pu] using hd'
  have hWpar : IsParallelChart (I := I) g p γ uPrime W o := by
    constructor
    · intro t0 ht0
      exact (hγdiff t0 ht0).hasDerivAt
    · intro t0 ht0
      have hd := radialParallelTransportSection_ode (I := I) g p hX w (hIcc t0 ht0)
      have hd' : HasDerivAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0)
          (- chartChristoffelContraction (I := I) g p (uPrime t0)
            (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0 t0)
            (chartCurve (I := I) p γ t0)) t0 :=
        hd.hasDerivAt (Icc_mem_nhds ht0.1 ht0.2)
      simpa [W, Pw] using hd'
  have hderiv : ∀ t0 ∈ o, HasDerivAt
      (fun τ : ℝ => chartGramAlongCurve (I := I) g p γ V W τ) 0 t0 := by
    intro t0 ht0
    let Vprime : ℝ → E := fun _ => - chartChristoffelContraction (I := I) g p (uPrime t0) (V t0)
      (chartCurve (I := I) p γ t0)
    let Wprime : ℝ → E := fun _ => - chartChristoffelContraction (I := I) g p (uPrime t0) (W t0)
      (chartCurve (I := I) p γ t0)
    have hV : HasDerivAt V (Vprime t0) t0 := by
      simpa [Vprime] using (hVpar.hasDerivAt ht0)
    have hW : HasDerivAt W (Wprime t0) t0 := by
      simpa [Wprime] using (hWpar.hasDerivAt ht0)
    have hmain := chartGramAlongCurve_hasDerivAt_covariant (I := I) g p γ V W
      (uPrime := uPrime) (Vprime := Vprime) (Wprime := Wprime) (t := t0)
      ((hγdiff t0 ht0).hasDerivAt) (hmem t0 ht0) hV hW
    have hVzero : Vprime t0 + chartChristoffelContraction (I := I) g p (uPrime t0) (V t0)
        (chartCurve (I := I) p γ t0) = 0 := by
      simp [Vprime]
    have hWzero : Wprime t0 + chartChristoffelContraction (I := I) g p (uPrime t0) (W t0)
        (chartCurve (I := I) p γ t0) = 0 := by
      simp [Wprime]
    rw [hVzero, hWzero] at hmain
    simpa [hVzero, hWzero] using hmain
  have hgoal : HasDerivAt (fun τ : ℝ =>
      chartGramAlongCurve (I := I) g p γ V W τ) 0 t := hderiv t ht
  simpa [γ, Pu, Pw, V, W] using hgoal

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M]
  [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] in
private lemma chartGramAlongCurve_eq_inner
    (g : SmoothRiemannianMetric I M) (p : M)
    (γ : ℝ → M) (V W : ℝ → E) (t : ℝ)
    (hsrc : γ t ∈ (chartAt H p).source) :
    chartGramAlongCurve (I := I) g p γ V W t =
      g.inner (γ t) ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t) (V t))
        ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t) (W t)) := by
  rw [chartGramAlongCurve_def]
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g p i j (chartCurve (I := I) p γ t) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g p (γ t) i j := by
    intro i j
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
    rw [chartCurve_def]
    rw [(extChartAt I p).left_inv (by rw [extChartAt_source]; exact hsrc)]
  simp_rw [hgram]
  have hmain := inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g p (x := γ t) (V t) (W t)
  exact hmain.symm

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialParallelTransportSection_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < Geodesic.radialRadius (I := I) g p)
    (u w : TangentSpace I p) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 2) :
    let _ := manifoldOne
    let _ := boundaryless
    g.inner (expMap (I := I) g p (s • X))
      (radialParallelTransportSection (I := I) g p hX u s)
      (radialParallelTransportSection (I := I) g p hX w s) = g.inner p u w := by
  dsimp only
  classical
  let γ : ℝ → M := fun t => expMap (I := I) g p (t • X)
  let Pu : ∀ t, TangentSpace I (γ t) := radialParallelTransportSection (I := I) g p hX u
  let Pw : ∀ t, TangentSpace I (γ t) := radialParallelTransportSection (I := I) g p hX w
  let V : ℝ → E := chartRepAt (I := I) γ Pu 0
  let W : ℝ → E := chartRepAt (I := I) γ Pw 0
  let f : ℝ → ℝ := fun t => chartGramAlongCurve (I := I) g p γ V W t
  let o : Set ℝ := Set.Ioo (-1 : ℝ) 2
  have hγ0 : γ 0 = p := by
    dsimp [γ]
    exact Geodesic.radialCurve_zero (I := I) g p X
  have hsrc_o : ∀ t ∈ o, γ t ∈ (chartAt H p).source := by
    intro t ht
    exact Geodesic.radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX ⟨ht.1.le, ht.2.le⟩
  have hderiv : ∀ t ∈ o, HasDerivAt f 0 t := by
    intro t ht
    have h := radialParallelTransportSection_chartGram_hasDerivAt_zero (I := I) g p hX u w ht
    simpa [f, γ, Pu, Pw, V, W] using h
  have hconst : f s = f 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) hs ⟨by norm_num, by norm_num⟩
  have hfs : f s = g.inner (expMap (I := I) g p (s • X))
      (radialParallelTransportSection (I := I) g p hX u s)
      (radialParallelTransportSection (I := I) g p hX w s) := by
    have hb : (γ s) ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrc_o s hs
    have hV₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s) (V s) = radialParallelTransportSection (I := I) g p hX u s := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s)
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ s)
            (radialParallelTransportSection (I := I) g p hX u s)) =
        radialParallelTransportSection (I := I) g p hX u s
      rw [hγ0]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb
        (radialParallelTransportSection (I := I) g p hX u s)
    have hW₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s) (W s) = radialParallelTransportSection (I := I) g p hX w s := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s)
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ s)
            (radialParallelTransportSection (I := I) g p hX w s)) =
        radialParallelTransportSection (I := I) g p hX w s
      rw [hγ0]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb
        (radialParallelTransportSection (I := I) g p hX w s)
    unfold f
    rw [← hV₀, ← hW₀]
    exact chartGramAlongCurve_eq_inner (I := I) g p γ V W s (hsrc_o s hs)
  have hf0 : f 0 = g.inner p u w := by
    have hb : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H p
    have hV₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ p (V 0) = u := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ p
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
            (radialParallelTransportSection (I := I) g p hX u 0)) = u
      rw [hγ0]
      rw [radialParallelTransportSection_initial (I := I) g p hX u]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb u
    have hW₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ p (W 0) = w := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ p
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
            (radialParallelTransportSection (I := I) g p hX w 0)) = w
      rw [hγ0]
      rw [radialParallelTransportSection_initial (I := I) g p hX w]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb w
    unfold f
    rw [← hV₀, ← hW₀]
    have h := chartGramAlongCurve_eq_inner (I := I) g p γ V W 0 (hsrc_o 0 ⟨by norm_num, by norm_num⟩)
    rw [hγ0] at h
    exact h
  rw [← hfs, ← hf0]
  exact hconst

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSection_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M) (u w : TangentSpace I p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    let _ := manifoldOne
    let _ := boundaryless
    g.inner y (radialTransportSection g p u y) (radialTransportSection g p w y) = g.inner p u w := by
  dsimp only
  classical
  have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
      ‖normalChartAt (I := I) g p y‖ < Geodesic.radialRadius (I := I) g p := by
    simpa [radialTransportSectionDomain] using hy
  let x : E := normalChartAt (I := I) g p y
  have hEq : y = expMap (I := I) g p ((1 : ℝ) • x) := by
    have hsymm : (normalChartAt (I := I) g p).symm x = y := by
      rw [show x = normalChartAt (I := I) g p y by rfl]
      exact normalChartAt_left_inv (I := I) g p hcond.1
    have htgt : x ∈ (normalChartAt (I := I) g p).symm.source := by
      rw [show x = normalChartAt (I := I) g p y by rfl]
      have hmap : normalChartAt (I := I) g p y ∈ (normalChartAt (I := I) g p).target :=
        (normalChartAt (I := I) g p).map_source hcond.1
      simpa using hmap
    have hexp : (normalChartAt (I := I) g p).symm x = expMap (I := I) g p x :=
      normalChartAt_symm_apply (I := I) g p htgt
    rw [← hsymm, hexp]
    simp
  have hval_u : radialTransportSection g p u y = radialParallelTransportSection (I := I) g p hcond.2 u 1 := by
    simp_rw [radialTransportSection, dite_eq_left hcond]
    with_unfolding_all rfl
  have hval_w : radialTransportSection g p w y = radialParallelTransportSection (I := I) g p hcond.2 w 1 := by
    simp_rw [radialTransportSection, dite_eq_left hcond]
    with_unfolding_all rfl
  have hmain := radialParallelTransportSection_inner_eq (I := I) g p hcond.2 u w (s := 1)
    ⟨by norm_num, by norm_num⟩
  rw [hval_u, hval_w]
  have hbase : g.inner y (radialParallelTransportSection (I := I) g p hcond.2 u 1)
        (radialParallelTransportSection (I := I) g p hcond.2 w 1) =
      g.inner (expMap (I := I) g p ((1 : ℝ) • x))
        (radialParallelTransportSection (I := I) g p hcond.2 u 1)
        (radialParallelTransportSection (I := I) g p hcond.2 w 1) := by
    exact congrArg (fun z : M => g.inner z (radialParallelTransportSection (I := I) g p hcond.2 u 1)
      (radialParallelTransportSection (I := I) g p hcond.2 w 1)) hEq
  rw [hbase]
  with_unfolding_all exact hmain

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialTransportSection_injective [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    Function.Injective (fun v : TangentSpace I p => radialTransportSection g p v y) := by
  intro v w hvw
  have hmain := radialTransportSection_inner_eq (I := I) g p (v - w) (v - w) y hy
  have hv : radialTransportSection g p (v - w) y = 0 := by
    have hlin : radialTransportSection g p (v - w) y = radialTransportSection g p v y - radialTransportSection g p w y := by
      have h1 := radialTransportSection_linear_add (I := I) g p v (-w) y
      have h2 := radialTransportSection_linear_smul (I := I) g p (-1) w y
      rw [show -w = (-1 : ℝ) • w by simp] at h1
      rw [h2] at h1
      simpa [sub_eq_add_neg] using h1
    simpa [sub_eq_add_neg, hvw] using hlin
  have hzero : g.inner p (v - w) (v - w) = 0 := by
    rw [← hmain]
    rw [hv]
    simp
  exact sub_eq_zero.mp (by
    by_contra hne
    have hpos' : 0 < g.inner p (v - w) (v - w) := g.pos p (v - w) hne
    linarith)

section TensorTransport

noncomputable def radialTransportLinearMapAt (g : SmoothRiemannianMetric I M) (p y : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I y :=
  { toFun := fun v => radialTransportSection g p v y
    map_add' := by
      intro a b
      exact radialTransportSection_linear_add (I := I) g p a b y
    map_smul' := by
      intro a b
      exact radialTransportSection_linear_smul (I := I) g p a b y }

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportLinearMapAt_surjective
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    Function.Surjective (radialTransportLinearMapAt g p y) := by
  have hT := radialTransportSection_injective (I := I) g p y hy
  with_unfolding_all
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := E) (V₂ := E) rfl).mp hT

noncomputable def radialTransportInverseAt
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    TangentSpace I y →L[ℝ] TangentSpace I p :=
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I y := radialTransportLinearMapAt g p y
  let hT : Function.Injective T := by
    intro a b hab
    change radialTransportSection (I := I) g p a y =
      radialTransportSection (I := I) g p b y at hab
    exact radialTransportSection_injective (I := I) g p y hy hab
  let hsurj : Function.Surjective T :=
    radialTransportLinearMapAt_surjective (I := I) g p y hy
  let e : TangentSpace I p ≃ₗ[ℝ] TangentSpace I y := LinearEquiv.ofBijective T ⟨hT, hsurj⟩
  (e.symm.toContinuousLinearEquiv).toContinuousLinearMap

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem radialTransportInverseAt_apply
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I y) :
    let _ := manifoldOne
    let _ := boundaryless
    radialTransportInverseAt g p y hy v =
      (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
        (by
          have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
            intro a b hab
            exact radialTransportSection_injective (I := I) g p y hy hab
          have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
            radialTransportLinearMapAt_surjective (I := I) g p y hy
          exact ⟨hT, hsurj⟩)).symm v := by
  dsimp only
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportInverseAt_left_inverse
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I p) :
    radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y v) = v := by
  rw [radialTransportInverseAt_apply]
  exact (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y) (by
    have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hT, hsurj⟩)).symm_apply_apply v

private noncomputable def radialTransportEquiv
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    TangentSpace I p ≃L[Real] TangentSpace I y :=
  (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y) (by
    have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hT, hsurj⟩)).toContinuousLinearEquiv

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)] in
@[simp] private theorem radialTransportEquiv_apply
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I p) :
    radialTransportEquiv (I := I) g p y hy v =
      radialTransportSection (I := I) g p v y := rfl

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)] in
@[simp] private theorem radialTransportEquiv_symm_apply
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I y) :
    (radialTransportEquiv (I := I) g p y hy).symm v =
      radialTransportInverseAt (I := I) g p y hy v := by
  rw [radialTransportInverseAt_apply]
  rfl

noncomputable def radialTransportSectionTensor
    (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : Tensor04At (I := I) (M := M) p) : ∀ y : M, Tensor04At (I := I) (M := M) y := by
  classical
  exact fun y =>
    if h : y ∈ radialTransportSectionDomain (I := I) g p then
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 y).symm
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 p η₀).compContinuousLinearMap
          (fun _ : Fin 4 => radialTransportInverseAt g p y h))
    else 0

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
lemma mem_radialTransportSectionDomain_expMap
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < Geodesic.radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    let _ := manifoldOne
    let _ := boundaryless
    expMap (I := I) g p (s • X) ∈ radialTransportSectionDomain (I := I) g p := by
  dsimp only
  classical
  have hs_norm : ‖s • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p :=
    Geodesic.norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX ⟨hs.1.le, by linarith [hs.2]⟩
  have hs_rad : ‖s • (X : E)‖ < Geodesic.radialRadius (I := I) g p := by
    have hnorm : ‖s • (X : E)‖ ≤ ‖(X : E)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |s| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (X : E))).trans_eq (one_mul _)
    exact lt_of_le_of_lt hnorm hX
  unfold radialTransportSectionDomain
  constructor
  · exact expMap_mem_normalChartAt_source_of_norm_lt_radialRadius (I := I) g p hs_norm
  · have hv : normalChartAt (I := I) g p (expMap (I := I) g p (s • X)) = s • (X : E) :=
      normalChartAt_expMap_smul (I := I) g p (X : E) s (GaussLemma.ball_subset_normalChartAt_target
        (I := I) g p hs_norm)
    rw [hv]
    exact hs_rad

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportInverseAt_transport_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < Geodesic.radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (v : TangentSpace I p) :
    radialTransportInverseAt g p (expMap (I := I) g p (s • X))
      (mem_radialTransportSectionDomain_expMap (I := I) g p hX hs)
      (radialParallelTransportSection (I := I) g p hX v s) = v := by
  classical
  let y : M := expMap (I := I) g p (s • X)
  have hmem : y ∈ radialTransportSectionDomain (I := I) g p :=
    mem_radialTransportSectionDomain_expMap (I := I) g p hX hs
  have h := radialTransportInverseAt_left_inverse (I := I) g p y hmem v
  have hval : radialTransportLinearMapAt g p y v = radialParallelTransportSection (I := I) g p hX v s := by
    dsimp [radialTransportLinearMapAt, y]
    exact radialTransportSection_pullback_eq (I := I) g p v hX hs
  rw [hval] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSectionTensor_initial
    (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : Tensor04At (I := I) (M := M) p) :
    radialTransportSectionTensor g p η₀ p = η₀ := by
  classical
  have hmem : p ∈ radialTransportSectionDomain (I := I) g p :=
    mem_radialTransportSectionDomain_self (I := I) g p
  rw [radialTransportSectionTensor]
  rw [dite_eq_left hmem]
  have hid : radialTransportInverseAt g p p hmem =
      ContinuousLinearMap.id ℝ (TangentSpace I p) := by
    ext v
    have hc : radialTransportSection g p v p = v :=
      radialTransportSection_center (I := I) g p v 0 (by
        rw [norm_zero]
        exact Geodesic.radialRadius_pos (I := I) g p)
    have hlin : radialTransportLinearMapAt g p p v = v := by
      simpa [radialTransportLinearMapAt] using hc
    have h := radialTransportInverseAt_left_inverse (I := I) g p p hmem v
    simpa [hlin] using h
  rw [hid]
  apply tensor0SSpace_ext 4 p
  intro v
  change ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 p η₀).compContinuousLinearMap
      (fun _ : Fin 4 => ContinuousLinearMap.id ℝ (TangentSpace I p))) v =
    tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 p η₀ v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] in
private theorem tensor04Field_sum_apply
    {ι : Type*} [Fintype ι]
    (A : ι → Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) 4)
    (y : M) :
    (∑ i, A i) y = ∑ i, A i y := by
  let L :
      Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 4 →+
        ((z : M) → Tensor0SSpace 4 I z) :=
    { toFun := fun B z => B z
      map_zero' := by rfl
      map_add' := by intro B C; rfl }
  have h := congrFun (map_sum L A Finset.univ) y
  change (∑ i, A i) y = (∑ i, fun z => A i z) y at h
  rw [Finset.sum_apply] at h
  exact h

noncomputable def radialTransportTensorExtension
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (η₀ : Tensor04At (I := I) (M := M) p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 4 :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
    η₀ (fun a => basis (slots4 i j k l a)) •
      metricFormSection (I := I) (M := M) g 4 (fun a => W (slots4 i j k l a))

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M]
  [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] in
theorem radialTransportTensorExtension_apply
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (η₀ : Tensor04At (I := I) (M := M) p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (y : M) (v : Fin 4 → TangentSpace I y) :
    radialTransportTensorExtension g p basis η₀ W y v =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        η₀ (fun a => basis (slots4 i j k l a)) *
          ∏ a : Fin 4, g.inner y (W (slots4 i j k l a) y) (v a) := by
  rw [radialTransportTensorExtension, tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  change (η₀ (fun a => basis (slots4 i j k l a)) •
    metricFormSection (I := I) (M := M) g 4
      (fun a => W (slots4 i j k l a)) y) v = _
  rw [Tensor0SSpace.smul_apply]
  change η₀ (fun a => basis (slots4 i j k l a)) * Tensor0SSpace.toModel
    (metricFormSection (I := I) (M := M) g 4
      (fun a => W (slots4 i j k l a)) y)
      (fun a => tangentSpaceModelContinuousLinearEquiv (I := I) y (v a)) = _
  rw [toModel_metricFormSection,
    DifferentialGeometry.Geometry.Metric.PointwiseInner.separableFormAt_apply]
  simp only [DifferentialGeometry.Geometry.Metric.PointwiseInner.modelInnerAt_apply,
    ContinuousLinearEquiv.symm_apply_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem radialTransportSectionTensor_apply_eq_sum
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p)
    (v : Fin 4 → TangentSpace I y) :
    radialTransportSectionTensor g p η₀ y v =
      ∑ J : Fin 4 → Fin 3,
        η₀ (fun a => basis (J a)) *
          ∏ a : Fin 4, g.inner y
            (radialTransportSection (I := I) g p (basis (J a)) y) (v a) := by
  classical
  let T : TangentSpace I p ≃ₗ[ℝ] TangentSpace I y :=
    LinearEquiv.ofBijective (radialTransportLinearMapAt g p y) (by
    have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hT, hsurj⟩)
  let basisY : Module.Basis (Fin 3) ℝ (TangentSpace I y) := basis.map T
  have horthY : OrthonormalBasisAt (I := I) g y basisY := by
    intro a b
    have hinner := radialTransportSection_inner_eq (I := I) g p (basis a) (basis b) y hy
    have hTa : (basisY a : TangentSpace I y) =
        radialTransportSection (I := I) g p (basis a) y := by
      dsimp [basisY]
      change (T (basis a) : TangentSpace I y) = _
      rfl
    have hTb : (basisY b : TangentSpace I y) =
        radialTransportSection (I := I) g p (basis b) y := by
      dsimp [basisY]
      change (T (basis b) : TangentSpace I y) = _
      rfl
    rw [hTa, hTb]
    simpa [horth a b] using hinner
  rw [Coordinates.tensor0S_apply_eq_sum (I := I) basisY (radialTransportSectionTensor g p η₀ y) v]
  apply Finset.sum_congr rfl
  intro J _
  have hcoeff : radialTransportSectionTensor g p η₀ y (fun a => basisY (J a)) =
      η₀ (fun a => basis (J a)) := by
    rw [radialTransportSectionTensor, dite_eq_left hy]
    change η₀ (fun a => radialTransportInverseAt g p y hy (basisY (J a))) = _
    congr 1
    funext a
    change radialTransportInverseAt g p y hy
        (radialTransportLinearMapAt g p y (basis (J a))) = basis (J a)
    exact radialTransportInverseAt_left_inverse (I := I) g p y hy (basis (J a))
  rw [Coordinates.component0S_apply, hcoeff]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g y basisY
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basisY
      (by simpa [OrthonormalBasisAt, delta3] using horthY)
  rw [DifferentialGeometry.Geometry.Curvature.basis_coord_eq_sum_inv_inner
    (I := I) g basisY (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) hinv]
  rw [Finset.sum_eq_single (J a)]
  · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    rfl
  · intro b _ hba
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hba.symm, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ (J a)) ha

private def fin4SlotsEquiv : (Fin 4 → Fin 3) ≃ (((Fin 3 × Fin 3) × Fin 3) × Fin 3) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := slots4 p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [slots4]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slots4]

private lemma sum_fin_four_fun {α : Type*} [AddCommMonoid α]
    (F : (Fin 4 → Fin 3) → α) :
    (∑ I0 : Fin 4 → Fin 3, F I0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) := by
  classical
  rw [Fintype.sum_equiv fin4SlotsEquiv F
    (fun p : (((Fin 3 × Fin 3) × Fin 3) × Fin 3) =>
      F (slots4 p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [fin4SlotsEquiv, slots4]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_eq_smul
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (y : M) :
    radialTransportTensorExtension g p basis η₀ W y =
      (χ y) ^ 4 • radialTransportSectionTensor g p η₀ y := by
  classical
  apply tensor0SSpace_ext
  intro v
  rw [radialTransportTensorExtension_apply, Tensor0SSpace.smul_apply]
  by_cases hχ : χ y = 0
  · simp_rw [hW]
    simp [hχ]
  · have hySupport : y ∈ Function.support (χ : M → ℝ) := hχ
    have hyTsupport : y ∈ tsupport (χ : M → ℝ) := subset_closure hySupport
    have hy : y ∈ radialTransportSectionDomain (I := I) g p := hsupport hyTsupport
    rw [radialTransportSectionTensor_apply_eq_sum g p basis horth η₀ y hy v]
    rw [sum_fin_four_fun]
    simp_rw [hW, map_smul (g.inner y), smul_apply, smul_eq_mul,
      Fin.prod_univ_four]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_eventually_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y) :
    ∀ᶠ y in 𝓝 p,
      radialTransportTensorExtension g p basis η₀ W y =
        radialTransportSectionTensor g p η₀ y := by
  filter_upwards [χ.eventuallyEq_one] with y hy
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW y]
  simp [hy]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_initial
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y) :
    radialTransportTensorExtension g p basis η₀ W p = η₀ := by
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW p,
    χ.eq_one, one_pow, one_smul, radialTransportSectionTensor_initial]

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)] in
private theorem radialTransportSectionTensor_eq_comp
    (g : SmoothRiemannianMetric I M) (p : M)
    (A : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    radialTransportSectionTensor g p A y =
      A.compContinuousLinearMap (fun _ : Fin 4 =>
        (radialTransportEquiv (I := I) g p y hy).symm.toContinuousLinearMap) := by
  rw [radialTransportSectionTensor, dite_eq_left hy]
  change A.compContinuousLinearMap
      (fun _ : Fin 4 => radialTransportInverseAt (I := I) g p y hy) = _
  congr 1

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSectionTensor_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    (A B : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y 4 (radialTransportSectionTensor g p A y)
        (radialTransportSectionTensor g p B y) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 A B := by
  let e : TangentSpace I p ≃L[Real] TangentSpace I y :=
    radialTransportEquiv (I := I) g p y hy
  have he : ∀ v w : TangentSpace I p,
      g.inner y (e v) (e w) = g.inner p v w := by
    intro v w
    simp only [e, radialTransportEquiv_apply]
    exact radialTransportSection_inner_eq (I := I) g p v w y hy
  rw [radialTransportSectionTensor_eq_comp (I := I) g p A y hy,
    radialTransportSectionTensor_eq_comp (I := I) g p B y hy]
  exact (algebraicCurvatureTensorProjection_comp_linearIsometry (I := I) (M := M)
    g p y e he A B).1

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSectionTensor_isometry
    (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y 4 (radialTransportSectionTensor g p η₀ y)
        (radialTransportSectionTensor g p η₀ y) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 η₀ η₀ :=
  radialTransportSectionTensor_inner_eq (I := I) g p η₀ η₀ y hy

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
  [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem algebraicCurvatureTensorProjection_radialTransport_commute
    (g : SmoothRiemannianMetric I M) (p : M)
    [hboundaryless : I.Boundaryless]
    (A : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    (algebraicCurvatureTensorProjection (I := I) g y (radialTransportSectionTensor g p A y) :
        Tensor04At (I := I) (M := M) y) =
      radialTransportSectionTensor g p
        (algebraicCurvatureTensorProjection (I := I) g p A : Tensor04At (I := I) (M := M) p) y := by
  let e : TangentSpace I p ≃L[Real] TangentSpace I y :=
    radialTransportEquiv (I := I) g p y hy
  have he : ∀ v w : TangentSpace I p,
      g.inner y (e v) (e w) = g.inner p v w := by
    intro v w
    simp only [e, radialTransportEquiv_apply]
    exact radialTransportSection_inner_eq (I := I) g p v w y hy
  rw [radialTransportSectionTensor_eq_comp (I := I) g p A y hy,
    radialTransportSectionTensor_eq_comp (I := I) g p
      (algebraicCurvatureTensorProjection (I := I) g p A : Tensor04At (I := I) (M := M) p) y hy]
  exact (algebraicCurvatureTensorProjection_comp_linearIsometry (I := I) (M := M)
    g p y e he A (0 : Tensor04At (I := I) (M := M) p)).2

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_inner_self_le
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (y : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y 4 (radialTransportTensorExtension g p basis η₀ W y)
        (radialTransportTensorExtension g p basis η₀ W y) ≤
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 η₀ η₀ := by
  classical
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW y]
  by_cases hχ : χ y = 0
  · have hinner : 0 ≤ DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 η₀ η₀ :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.inner_nonneg (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g p 4) η₀
    simpa [hχ, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner] using hinner
  · have hySupport : y ∈ Function.support (χ : M → ℝ) := hχ
    have hyTsupport : y ∈ tsupport (χ : M → ℝ) := subset_closure hySupport
    have hy : y ∈ radialTransportSectionDomain (I := I) g p := hsupport hyTsupport
    let c : ℝ := (χ y) ^ 4
    have hscale : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y 4
          (c • radialTransportSectionTensor g p η₀ y)
          (c • radialTransportSectionTensor g p η₀ y) =
        c * c * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y 4
          (radialTransportSectionTensor g p η₀ y)
          (radialTransportSectionTensor g p η₀ y) := by
      unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S DifferentialGeometry.Geometry.Metric.MetricFiberData.inner
      simp [map_smul, smul_eq_mul]
      ring
    rw [show (χ y) ^ 4 = c by rfl, hscale,
      radialTransportSectionTensor_isometry (I := I) g p η₀ y hy]
    have hc0 : 0 ≤ c := pow_nonneg (χ.nonneg : 0 ≤ χ y) 4
    have hc1 : c ≤ 1 := by
      dsimp [c]
      exact pow_le_one₀ (χ.nonneg : 0 ≤ χ y) (χ.le_one : χ y ≤ 1)
    have hcc : c * c ≤ 1 := by nlinarith
    have hinner : 0 ≤ DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 η₀ η₀ :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.inner_nonneg (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g p 4) η₀
    calc
      c * c * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 η₀ η₀ ≤
          1 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 η₀ η₀ :=
        mul_le_mul_of_nonneg_right hcc hinner
      _ = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p 4 η₀ η₀ := one_mul _

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem localizedRadialTransportSection_nabla_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : (fun y => W y) =ᶠ[𝓝 p] radialTransportSection (I := I) g p v)
    (X : TangentSpace I p) :
    (leviCivitaConnection (I := I) g).toFun (fun y => W y) p X = 0 := by
  have hWtotal : (T% fun y => W y) =ᶠ[𝓝 p]
      (T% fun y => radialTransportSection (I := I) g p v y) := by
    filter_upwards [hW] with y hy
    rw [hy]
  have hRsm : ContMDiffAt I I.tangent ∞
      (T% fun y => radialTransportSection (I := I) g p v y) p :=
    W.contMDiff.contMDiffAt.congr_of_eventuallyEq hWtotal.symm
  have hWmd : MDiffAt (T% fun y => W y) p :=
    W.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hRmd : MDiffAt (T% fun y => radialTransportSection (I := I) g p v y) p :=
    hRsm.mdifferentiableAt (by simp)
  have heq := (leviCivitaConnection (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hWmd hRmd Filter.univ_mem hW
  rw [heq]
  exact radialTransportSection_nabla_center_zero (I := I) g p v X hRmd

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem localizedRadialTransportSection_nabla2_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p)
    (W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : (fun y => W y) =ᶠ[𝓝 p] radialTransportSection (I := I) g p v) :
    (leviCivitaConnection (I := I) g).toFun
      (covApply (leviCivitaConnection (I := I) g) (linearExtensionTangent (I := I) p w)
        (fun y => W y)) p w = 0 := by
  let X := linearExtensionTangent (I := I) p w
  let R := radialTransportSection (I := I) g p v
  let D := covApply (leviCivitaConnection (I := I) g) X (fun y => W y)
  let D0 := fun y => (leviCivitaConnection (I := I) g).toFun R y
    (coordExtensionTangent (I := I) p w y)
  have hWtotal : (T% fun y => W y) =ᶠ[𝓝 p] (T% fun y => R y) := by
    filter_upwards [hW] with y hy
    rw [hy]
  have hRsm : ContMDiffAt I I.tangent ∞ (T% fun y => R y) p :=
    W.contMDiff.contMDiffAt.congr_of_eventuallyEq hWtotal.symm
  have hXsm : ContMDiff I I.tangent ∞ (T% X) :=
    linearExtensionTangent_smooth (I := I) p w
  have hDsm : ContMDiff I I.tangent ∞ (T% D) := by
    rw [← contMDiffOn_univ]
    apply covApply_contMDiffOn (cov := leviCivitaConnection (I := I) g) hXsm
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ by rw [ENat.coe_top_add_one]]
    exact W.contMDiff
  have hXeq : X =ᶠ[𝓝 p] coordExtensionTangent (I := I) p w := by
    filter_upwards [(linExtBump (I := I) p).eventuallyEq_one] with y hy
    simp only [Pi.one_apply] at hy
    change linearExtensionTangent (I := I) p w y = coordExtensionTangent (I := I) p w y
    rw [linearExtensionTangent_apply, hy, one_smul]
  have hEqSet : {y : M | W y = R y} ∈ 𝓝 p := by
    change ∀ᶠ y in 𝓝 p, W y = R y
    exact hW
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hEqSet
  have hUnhds : U ∈ 𝓝 p := hUopen.mem_nhds hpU
  have hD : D =ᶠ[𝓝 p] D0 := by
    filter_upwards [hUnhds, hXeq] with y hyU hXy
    have hWRy : (fun z => W z) =ᶠ[𝓝 y] R := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      exact hUsub hz
    have hWRtotal_y : (T% fun z => W z) =ᶠ[𝓝 y] (T% fun z => R z) := by
      filter_upwards [hWRy] with z hz
      rw [hz]
    have hWmd_y : MDiffAt (T% fun z => W z) y :=
      W.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hRsm_y : ContMDiffAt I I.tangent ∞ (T% fun z => R z) y :=
      W.contMDiff.contMDiffAt.congr_of_eventuallyEq hWRtotal_y.symm
    have hRmd_y : MDiffAt (T% fun z => R z) y :=
      hRsm_y.mdifferentiableAt (by simp)
    have hcov_y := (leviCivitaConnection (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hWmd_y hRmd_y Filter.univ_mem hWRy
    simp only [D, D0, covApply_apply]
    rw [hcov_y, hXy]
  have hDtotal : (T% D) =ᶠ[𝓝 p] (T% D0) := by
    filter_upwards [hD] with y hy
    rw [hy]
  have hD0sm : ContMDiffAt I I.tangent ∞ (T% D0) p :=
    hDsm.contMDiffAt.congr_of_eventuallyEq hDtotal.symm
  have hDmd : MDiffAt (T% D) p :=
    hDsm.contMDiffAt.mdifferentiableAt (by simp)
  have hD0md : MDiffAt (T% D0) p := hD0sm.mdifferentiableAt (by simp)
  have heq := (leviCivitaConnection (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hDmd hD0md Filter.univ_mem hD
  change (leviCivitaConnection (I := I) g).toFun D p w = 0
  rw [heq]
  exact radialTransportSection_nabla2_center_zero (I := I) g p v w hRsm

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem radialTransportTensorExtension_eval_eventually_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (J : Fin 4 → Fin 3) :
    (fun y => radialTransportTensorExtension g p basis η₀ W y
      (fun a => W (J a) y)) =ᶠ[𝓝 p]
      fun _ => η₀ (fun a => basis (J a)) := by
  have hA := radialTransportTensorExtension_eventually_eq
    (I := I) g p basis horth η₀ χ W hsupport hW
  have hD : radialTransportSectionDomain (I := I) g p ∈ 𝓝 p :=
    (radialTransportSectionDomain_isOpen (I := I) g p).mem_nhds
      (mem_radialTransportSectionDomain_self (I := I) g p)
  filter_upwards [hA, χ.eventuallyEq_one, hD] with y hAy hχy hy
  simp only [Pi.one_apply] at hχy
  rw [hAy, radialTransportSectionTensor, dite_eq_left hy]
  change η₀ (fun a => radialTransportInverseAt g p y hy (W (J a) y)) = _
  congr 1
  funext a
  rw [hW, hχy, one_smul]
  change radialTransportInverseAt g p y hy
      (radialTransportLinearMapAt g p y (basis (J a))) = basis (J a)
  exact radialTransportInverseAt_left_inverse (I := I) g p y hy (basis (J a))

omit [IsManifold I 3 M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem radialTransportTensorExtension_nabla_center_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g)
      (radialTransportTensorExtension g p basis η₀ W)) :
    d.nablaA p = 0 := by
  apply Coordinates.ext0S_basis (I := I) basis
  intro idx
  change d.nablaA p (fun a => basis (idx a)) = 0
  let X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := W (idx 0)
  let V : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun a => W (idx a.succ)
  have hWp : ∀ i : Fin 3, W i p = basis i := by
    intro i
    rw [hW, χ.eq_one, one_smul]
    exact radialTransportSection_center (I := I) g p (basis i) 0 (by
      rw [norm_zero]
      exact Geodesic.radialRadius_pos (I := I) g p)
  have hslots : (fun a : Fin 5 => basis (idx a)) =
      Fin.cons (X p) (fun a : Fin 4 => V a p) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [X, hWp]
    · simp [V, hWp]
  have hfirst := d.first.eval_smooth_slots (I := I) X V p
  have hscalar := radialTransportTensorExtension_eval_eventually_eq
    (I := I) g p basis horth η₀ χ W hsupport hW (fun a => idx a.succ)
  have hderiv : mvfderiv (I := I)
      (fun y : M => radialTransportTensorExtension g p basis η₀ W y
        (fun a : Fin 4 => V a y)) p (X p) = 0 := by
    rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
      (I := I) (v := X p) (by simpa [V] using hscalar)]
    simp [mvfderiv]
  have hconn : ∀ a : Fin 4,
      (leviCivitaConnection (I := I) g).toFun (fun y => V a y) p (X p) = 0 := by
    intro a
    have hVi : (fun y => V a y) =ᶠ[𝓝 p]
        radialTransportSection (I := I) g p (basis (idx a.succ)) := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp only [Pi.one_apply] at hy
      simp [V, hW, hy]
      rfl
    exact localizedRadialTransportSection_nabla_center_zero
      (I := I) g p (basis (idx a.succ)) (V a) hVi (X p)
  rw [hslots, hfirst, hderiv]
  have hsum : (∑ a : Fin 4,
      radialTransportTensorExtension g p basis η₀ W p
        (Function.update (fun b : Fin 4 => V b p) a
          ((leviCivitaConnection (I := I) g).toFun (fun y => V a y) p (X p)))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [hconn a]
    exact (radialTransportTensorExtension g p basis η₀ W p).toMultilinearMap.map_update_zero
      (fun b => V b p) a
  rw [hsum, sub_zero]

omit [IsManifold I 3 M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem radialTransportTensorExtension_nabla2_diagonal_center_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g)
      (radialTransportTensorExtension g p basis η₀ W))
    (a : Fin 3) (J : Fin 4 → Fin 3) :
    d.nabla2A p (Fin.cons (basis a) (Fin.cons (basis a) (fun j => basis (J j)))) = 0 := by
  let A := radialTransportTensorExtension g p basis η₀ W
  let X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨linearExtensionTangent (I := I) p (basis a),
      linearExtensionTangent_smooth (I := I) p (basis a)⟩
  let V : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun j => W (J j)
  have hXp : X p = basis a := by
    exact linearExtensionTangent_eq (I := I) p (basis a)
  have hWp : ∀ i : Fin 3, W i p = basis i := by
    intro i
    rw [hW, χ.eq_one, one_smul]
    exact radialTransportSection_center (I := I) g p (basis i) 0 (by
      rw [norm_zero]
      exact Geodesic.radialRadius_pos (I := I) g p)
  have hVp : ∀ j : Fin 4, V j p = basis (J j) := by
    intro j
    exact hWp (J j)
  have hVi : ∀ j : Fin 4, (fun y => V j y) =ᶠ[𝓝 p]
      radialTransportSection (I := I) g p (basis (J j)) := by
    intro j
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp only [Pi.one_apply] at hy
    simp [V, hW, hy]
    rfl
  let D : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun j =>
    ⟨covApply (leviCivitaConnection (I := I) g) (fun y => X y) (fun y => V j y), by
      rw [← contMDiffOn_univ]
      apply covApply_contMDiffOn (cov := leviCivitaConnection (I := I) g) X.contMDiff
      rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ by rw [ENat.coe_top_add_one]]
      exact (V j).contMDiff⟩
  have hD0 : ∀ j : Fin 4, D j p = 0 := by
    intro j
    change (leviCivitaConnection (I := I) g).toFun (fun y => V j y) p (X p) = 0
    exact localizedRadialTransportSection_nabla_center_zero
      (I := I) g p (basis (J j)) (V j) (hVi j) (X p)
  have hD2 : ∀ j : Fin 4,
      (leviCivitaConnection (I := I) g).toFun (fun y => D j y) p (X p) = 0 := by
    intro j
    have hmain := localizedRadialTransportSection_nabla2_center_zero
      (I := I) g p (basis (J j)) (basis a) (V j) (hVi j)
    change (leviCivitaConnection (I := I) g).toFun
      (covApply (leviCivitaConnection (I := I) g)
        (linearExtensionTangent (I := I) p (basis a)) (fun y => V j y)) p (X p) = 0
    rw [hXp]
    exact hmain
  have hnabla : d.nablaA p = 0 :=
    radialTransportTensorExtension_nabla_center_zero
      (I := I) g p basis horth η₀ χ W hsupport hW d
  let q : Fin 4 → M → ℝ := fun j y =>
    A y (fun b => (Function.update V j (D j)) b y)
  have hqsm : ∀ j : Fin 4, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q j) := by
    intro j
    let Vj : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      Function.update V j (D j)
    have hsm := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiff_tensor0SField_apply
      (I := I) (M := M) A Vj
    simpa only [q, Vj] using hsm
  have hqderiv : ∀ j : Fin 4, mvfderiv (I := I) (q j) p (X p) = 0 := by
    intro j
    let Vj : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      Function.update V j (D j)
    have hfirst := d.first.eval_smooth_slots (I := I) X Vj p
    have hsum : (∑ k : Fin 4, A p
        (Function.update (fun b : Fin 4 => Vj b p) k
          ((leviCivitaConnection (I := I) g).toFun (fun y => Vj k y) p (X p)))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkj : k = j
      · subst k
        have hcov : (leviCivitaConnection (I := I) g).toFun (fun y => Vj j y) p (X p) = 0 := by
          simpa [Vj] using hD2 j
        rw [hcov]
        exact (A p).map_update_zero (fun b => Vj b p) j
      · apply (A p).map_coord_zero j
        rw [Function.update_of_ne (Ne.symm hkj)]
        simp [Vj, hD0]
    rw [hnabla] at hfirst
    simp only [Tensor0SSpace.zero_apply] at hfirst
    rw [hsum, sub_zero] at hfirst
    simpa [q, Vj] using hfirst.symm
  let f : M → ℝ := fun y => A y (fun j => V j y)
  have hfconst : f =ᶠ[𝓝 p] fun _ => η₀ (fun j => basis (J j)) := by
    simpa [f, A, V] using radialTransportTensorExtension_eval_eventually_eq
      (I := I) g p basis horth η₀ χ W hsupport hW J
  have hEqSet : {y : M | f y = η₀ (fun j => basis (J j))} ∈ 𝓝 p := by
    change ∀ᶠ y in 𝓝 p, f y = η₀ (fun j => basis (J j))
    exact hfconst
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hEqSet
  have hzeroFirst : (fun y => mvfderiv (I := I) f y (X y)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hUopen.mem_nhds hpU] with y hy
    have hfy : f =ᶠ[𝓝 y] fun _ => η₀ (fun j => basis (J j)) := by
      filter_upwards [hUopen.mem_nhds hy] with z hz
      exact hUsub hz
    rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
      (I := I) (v := X y) hfy]
    simp [mvfderiv]
  let V5 : Fin 5 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := Fin.cons X V
  let G : M → ℝ := fun y => d.nablaA y (fun j => V5 j y)
  have hG : G =ᶠ[𝓝 p] fun y => -(∑ j : Fin 4, q j y) := by
    filter_upwards [hzeroFirst] with y hy
    simp only [Pi.zero_apply] at hy
    have hfirst := d.first.eval_smooth_slots (I := I) X V y
    have hXV : (fun j : Fin 5 => V5 j y) =
        Fin.cons (X y) (fun j => V j y) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    change d.nablaA y (fun j : Fin 5 => V5 j y) = _
    rw [hXV]
    rw [hfirst, hy, zero_sub]
    simp only [q, A]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext b
    by_cases hbj : b = j
    · subst b
      simp [D, covApply_apply]
    · simp [Function.update_of_ne hbj]
  have hsumqmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ∑ j : Fin 4, q j y) p := by
    change MDifferentiableAt I 𝓘(ℝ, ℝ) (Finset.univ.sum q) p
    apply MDifferentiableAt.sum
    intro j _
    exact (hqsm j).contMDiffAt.mdifferentiableAt (by simp)
  have hGderiv : mvfderiv (I := I) G p (X p) = 0 := by
    rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
      (I := I) (v := X p) hG]
    rw [DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.mvfderiv_neg_at
      (I := I) (x := p) (X p)]
    change -mvfderiv (I := I) (Finset.univ.sum q) p (X p) = 0
    rw [DifferentialGeometry.mvfderiv_finset_sum_at
      (I := I) Finset.univ q (X p) (fun j _ =>
        (hqsm j).contMDiffAt.mdifferentiableAt (by simp))]
    simp [hqderiv]
  have hV5p : ∀ j : Fin 5,
      V5 j p = Fin.cases (basis a) (fun k => basis (J k)) j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [V5] using hXp
    · simpa [V5] using hVp k
  have hslots :
      (Fin.cons (basis a) (Fin.cons (basis a) (fun j => basis (J j))) :
        Fin 6 → TangentSpace I p) =
      (Fin.cons (X p) (fun j : Fin 5 => V5 j p) : Fin 6 → TangentSpace I p) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using hXp.symm
    · rw [Fin.cons_succ, Fin.cons_succ, hV5p k]
      fin_cases k <;> rfl
  have hsecond := d.second.eval_smooth_slots (I := I) X V5 p
  have hsum2 : (∑ k : Fin 5, d.nablaA p
      (Function.update (fun b : Fin 5 => V5 b p) k
        ((leviCivitaConnection (I := I) g).toFun (fun y => V5 k y) p (X p)))) = 0 := by
    rw [hnabla]
    simp
  rw [hslots, hsecond]
  change mvfderiv (I := I) G p (X p) - _ = 0
  rw [hGderiv, hsum2, sub_zero]

omit [IsManifold I 3 M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialTransportTensorExtension_metricTrace_center_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g)
      (radialTransportTensorExtension g p basis η₀ W)) :
    metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) (d.nabla2A p) = 0 := by
  apply Coordinates.ext0S_basis (I := I) basis
  intro J
  change metricTrace0S2TensorInBasis (I := I) basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) (d.nabla2A p)
      (fun a => basis (J a)) = 0
  rw [metricTrace0S2TensorInBasis_apply]
  unfold metricTrace0S2InBasis
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    exact radialTransportTensorExtension_nabla2_diagonal_center_zero
      (I := I) g p basis horth η₀ χ W hsupport hW d i J
  · intro j _ hji
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem basis_coord_eq_inner_of_orthonormal
    {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (a : Idx) (V : TangentSpace I x) :
    basis.coord a V = g.inner x (basis a) V := by
  classical
  let : Fintype Idx := Fintype.ofFinite Idx
  symm
  have hsum : (∑ j : Idx, basis.coord j V • basis j) = V := basis.sum_repr V
  calc
    g.inner x (basis a) V =
        g.inner x (basis a) (∑ j : Idx, basis.coord j V • basis j) := by
          rw [hsum]
    _ = ∑ j : Idx, basis.coord j V * g.inner x (basis a) (basis j) := by
          rw [map_sum]
          simp only [map_smul, smul_eq_mul]
    _ = basis.coord a V := by
          rw [Finset.sum_eq_single a]
          · simp [horth]
          · intro b _ hba
            have hab : a ≠ b := fun h => hba h.symm
            simp [horth, hab]
          · intro ha
            exact absurd (Finset.mem_univ a) ha

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
omit manifoldOne in
private theorem tensor0S_apply_eq_sum_inner
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    {s : ℕ} (A : Tensor0SSpace s I x) (v : Fin s → TangentSpace I x) :
    A v = ∑ J : Fin s → Idx,
      A (fun a => basis (J a)) * ∏ a : Fin s, g.inner x (basis (J a)) (v a) := by
  classical
  rw [Coordinates.tensor0S_apply_eq_sum basis A v]
  refine Finset.sum_congr rfl ?_
  intro J _
  congr 1
  refine Finset.prod_congr rfl ?_
  intro a _
  exact basis_coord_eq_inner_of_orthonormal (I := I) g x basis horth (J a) (v a)

private noncomputable def flatTensorExtension
    {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    {s : ℕ} (A : Tensor0SSpace s I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s :=
  ∑ J : Fin s → Idx,
    A (fun a => basis (J a)) •
      metricFormSection (I := I) (M := M) g s (fun a => W (J a))

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem tensor0SField_sum_apply
    {ι : Type*} [Fintype ι] {s : ℕ}
    (A : ι → Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) s) (y : M) :
    (∑ i, A i) y = ∑ i, A i y := by
  let L :
      Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s →+
        ((z : M) → Tensor0SSpace s I z) :=
    { toFun := fun B z => B z
      map_zero' := by rfl
      map_add' := by intro B C; rfl }
  have h := congrFun (map_sum L A Finset.univ) y
  change (∑ i, A i) y = (∑ i, fun z => A i z) y at h
  rw [Finset.sum_apply] at h
  exact h

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem flatTensorExtension_apply
    {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    {s : ℕ} (A : Tensor0SSpace s I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (y : M) (v : Fin s → TangentSpace I y) :
    flatTensorExtension (I := I) (M := M) g p basis A W y v =
      ∑ J : Fin s → Idx,
        A (fun a => basis (J a)) *
          ∏ a : Fin s, g.inner y (W (J a) y) (v a) := by
  classical
  rw [flatTensorExtension, tensor0SField_sum_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro J _
  rw [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply]
  change A (fun a => basis (J a)) * Tensor0SSpace.toModel
      (metricFormSection (I := I) (M := M) g s (fun a => W (J a)) y)
      (fun a => tangentSpaceModelContinuousLinearEquiv (I := I) y (v a)) = _
  rw [toModel_metricFormSection,
    DifferentialGeometry.Geometry.Metric.PointwiseInner.separableFormAt_apply]
  simp only [DifferentialGeometry.Geometry.Metric.PointwiseInner.modelInnerAt_apply,
    ContinuousLinearEquiv.symm_apply_apply]

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M]
  [T2Space M] [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]
  [I.Boundaryless] in
private theorem flatTensorExtension_initial
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    (horth : ∀ i j, g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    {s : ℕ} (A : Tensor0SSpace s I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : ∀ i, W i p = basis i) :
    flatTensorExtension (I := I) (M := M) g p basis A W p = A := by
  classical
  apply tensor0SSpace_ext s p
  intro v
  rw [flatTensorExtension_apply]
  have hleft : (∑ J : Fin s → Idx,
        A (fun a => basis (J a)) *
          ∏ a : Fin s, g.inner p (W (J a) p) (v a)) =
      ∑ J : Fin s → Idx,
        A (fun a => basis (J a)) *
          ∏ a : Fin s, g.inner p (basis (J a)) (v a) := by
    refine Finset.sum_congr rfl ?_
    intro J _
    congr 1
    refine Finset.prod_congr rfl ?_
    intro a _
    rw [hW]
  rw [hleft]
  exact (tensor0S_apply_eq_sum_inner (I := I) g p basis horth A v).symm

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M]
  [T2Space M] [NeZero (Module.finrank ℝ E)] in
private theorem flatTensorExtension_eval_eventually_eq
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    (horth : ∀ i j, g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    {s : ℕ} (A : Tensor0SSpace s I p)
    (χ : SmoothBumpFunction I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (J : Fin s → Idx) :
    (fun y => flatTensorExtension (I := I) (M := M) g p basis A W y
      (fun a => W (J a) y)) =ᶠ[𝓝 p]
      fun _ => A (fun a => basis (J a)) := by
  classical
  have hdom : radialTransportSectionDomain (I := I) g p ∈ 𝓝 p :=
    (radialTransportSectionDomain_isOpen (I := I) g p).mem_nhds
      (mem_radialTransportSectionDomain_self (I := I) g p)
  filter_upwards [χ.eventuallyEq_one, hdom] with y hχ hy
  simp only [Pi.one_apply] at hχ
  rw [flatTensorExtension_apply]
  have hinner : ∀ (K : Fin s → Idx) (a : Fin s),
      g.inner y (radialTransportSection (I := I) g p (basis (K a)) y)
        (radialTransportSection (I := I) g p (basis (J a)) y) =
        if K a = J a then (1 : ℝ) else 0 := by
    intro K a
    rw [radialTransportSection_inner_eq (I := I) g p (basis (K a)) (basis (J a)) y hy]
    exact horth (K a) (J a)
  have hterm : ∀ K : Fin s → Idx,
      A (fun a => basis (K a)) *
          ∏ a : Fin s, g.inner y (W (K a) y) (W (J a) y) =
        A (fun a => basis (K a)) * (if K = J then (1 : ℝ) else 0) := by
    intro K
    congr 1
    have hprod : (∏ a : Fin s, g.inner y (W (K a) y) (W (J a) y)) =
        ∏ a : Fin s, (if K a = J a then (1 : ℝ) else 0) := by
      refine Finset.prod_congr rfl ?_
      intro a _
      rw [hW, hW, hχ, one_smul, one_smul]
      exact hinner K a
    rw [hprod]
    by_cases hKJ : K = J
    · subst J
      simp
    · have hne : ∃ a : Fin s, K a ≠ J a := by
        by_contra hforall
        apply hKJ
        funext a
        by_contra ha
        exact hforall ⟨a, ha⟩
      obtain ⟨a, ha⟩ := hne
      rw [ite_eq_right hKJ]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
  simp_rw [hterm]
  rw [Finset.sum_eq_single J]
  · simp
  · intro I _ hIJ
    simp [hIJ]
  · intro hJ
    exact absurd (Finset.mem_univ J) hJ

omit [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
private theorem flatTensorExtension_nabla_center_zero
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    (horth : ∀ i j, g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    {s : ℕ} (A : Tensor0SSpace s I p)
    (χ : SmoothBumpFunction I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g)
      (flatTensorExtension (I := I) (M := M) g p basis A W)) :
    d.nablaA p = 0 := by
  classical
  apply Coordinates.ext0S_basis (I := I) basis
  intro idx
  change d.nablaA p (fun a => basis (idx a)) = 0
  let X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := W (idx 0)
  let V : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun a => W (idx a.succ)
  have hWp : ∀ i : Idx, W i p = basis i := by
    intro i
    rw [hW, χ.eq_one, one_smul]
    exact radialTransportSection_center (I := I) g p (basis i) 0 (by
      rw [norm_zero]
      exact Geodesic.radialRadius_pos (I := I) g p)
  have hslots : (fun a : Fin (s + 1) => basis (idx a)) =
      Fin.cons (X p) (fun a : Fin s => V a p) := by
    funext a
    cases a using Fin.cases with
    | zero => simp [X, hWp]
    | succ a => simp [V, hWp]
  have hfirst := d.first.eval_smooth_slots (I := I) X V p
  have hscalar := flatTensorExtension_eval_eventually_eq (I := I) (M := M)
    g p basis horth A χ W hW (fun a : Fin s => idx a.succ)
  have hderiv : mvfderiv (I := I)
      (fun y : M => flatTensorExtension (I := I) (M := M) g p basis A W y
        (fun a : Fin s => V a y)) p (X p) = 0 := by
    rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
      (I := I) (v := X p) (by simpa [V] using hscalar)]
    simp [mvfderiv]
  have hconn : ∀ a : Fin s,
      (leviCivitaConnection (I := I) g).toFun (fun y => V a y) p (X p) = 0 := by
    intro a
    have hVi : (fun y => V a y) =ᶠ[𝓝 p]
        radialTransportSection (I := I) g p (basis (idx a.succ)) := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp only [Pi.one_apply] at hy
      simp [V, hW, hy]
      rfl
    exact localizedRadialTransportSection_nabla_center_zero
      (I := I) g p (basis (idx a.succ)) (V a) hVi (X p)
  rw [hslots, hfirst, hderiv]
  have hsum : (∑ a : Fin s,
      flatTensorExtension (I := I) (M := M) g p basis A W p
        (Function.update (fun b : Fin s => V b p) a
          ((leviCivitaConnection (I := I) g).toFun (fun y => V a y) p (X p)))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [hconn a]
    exact (flatTensorExtension (I := I) (M := M) g p basis A W p).toMultilinearMap.map_update_zero
      (fun b => V b p) a
  rw [hsum, sub_zero]

omit [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
private theorem flatTensorExtension_nabla2_diagonal_center_zero
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    (horth : ∀ i j, g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    {s : ℕ} (η₀ : Tensor0SSpace s I p)
    (χ : SmoothBumpFunction I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g)
      (flatTensorExtension (I := I) (M := M) g p basis η₀ W))
    (a : Idx) (J : Fin s → Idx) :
    d.nabla2A p (Fin.cons (basis a) (Fin.cons (basis a) (fun j => basis (J j)))) = 0 := by
  classical
  let A := flatTensorExtension (I := I) (M := M) g p basis η₀ W
  let X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨linearExtensionTangent (I := I) p (basis a),
      linearExtensionTangent_smooth (I := I) p (basis a)⟩
  let V : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun j => W (J j)
  have hXp : X p = basis a := by
    exact linearExtensionTangent_eq (I := I) p (basis a)
  have hWp : ∀ i : Idx, W i p = basis i := by
    intro i
    rw [hW, χ.eq_one, one_smul]
    exact radialTransportSection_center (I := I) g p (basis i) 0 (by
      rw [norm_zero]
      exact Geodesic.radialRadius_pos (I := I) g p)
  have hVp : ∀ j : Fin s, V j p = basis (J j) := by
    intro j
    exact hWp (J j)
  have hVi : ∀ j : Fin s, (fun y => V j y) =ᶠ[𝓝 p]
      radialTransportSection (I := I) g p (basis (J j)) := by
    intro j
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp only [Pi.one_apply] at hy
    simp [V, hW, hy]
    rfl
  let D : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun j =>
    ⟨covApply (leviCivitaConnection (I := I) g) (fun y => X y) (fun y => V j y), by
      rw [← contMDiffOn_univ]
      apply covApply_contMDiffOn (cov := leviCivitaConnection (I := I) g) X.contMDiff
      rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ by rw [ENat.coe_top_add_one]]
      exact (V j).contMDiff⟩
  have hD0 : ∀ j : Fin s, D j p = 0 := by
    intro j
    change (leviCivitaConnection (I := I) g).toFun (fun y => V j y) p (X p) = 0
    exact localizedRadialTransportSection_nabla_center_zero
      (I := I) g p (basis (J j)) (V j) (hVi j) (X p)
  have hD2 : ∀ j : Fin s,
      (leviCivitaConnection (I := I) g).toFun (fun y => D j y) p (X p) = 0 := by
    intro j
    have hmain := localizedRadialTransportSection_nabla2_center_zero
      (I := I) g p (basis (J j)) (basis a) (V j) (hVi j)
    change (leviCivitaConnection (I := I) g).toFun
      (covApply (leviCivitaConnection (I := I) g)
        (linearExtensionTangent (I := I) p (basis a)) (fun y => V j y)) p (X p) = 0
    rw [hXp]
    exact hmain
  have hnabla : d.nablaA p = 0 :=
    flatTensorExtension_nabla_center_zero
      (I := I) g p basis horth η₀ χ W hW d
  let q : Fin s → M → ℝ := fun j y =>
    A y (fun b => (Function.update V j (D j)) b y)
  have hqsm : ∀ j : Fin s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q j) := by
    intro j
    let Vj : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      Function.update V j (D j)
    have hsm := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiff_tensor0SField_apply
      (I := I) (M := M) A Vj
    simpa only [q, Vj] using hsm
  have hqderiv : ∀ j : Fin s, mvfderiv (I := I) (q j) p (X p) = 0 := by
    intro j
    let Vj : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      Function.update V j (D j)
    have hfirst := d.first.eval_smooth_slots (I := I) X Vj p
    have hsum : (∑ k : Fin s, A p
        (Function.update (fun b : Fin s => Vj b p) k
          ((leviCivitaConnection (I := I) g).toFun (fun y => Vj k y) p (X p)))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkj : k = j
      · subst k
        have hcov : (leviCivitaConnection (I := I) g).toFun (fun y => Vj j y) p (X p) = 0 := by
          simpa [Vj] using hD2 j
        rw [hcov]
        exact (A p).map_update_zero (fun b => Vj b p) j
      · apply (A p).map_coord_zero j
        rw [Function.update_of_ne (Ne.symm hkj)]
        simp [Vj, hD0]
    rw [hnabla] at hfirst
    simp only [Tensor0SSpace.zero_apply] at hfirst
    rw [hsum, sub_zero] at hfirst
    simpa [q, Vj] using hfirst.symm
  let f : M → ℝ := fun y => A y (fun j => V j y)
  have hfconst : f =ᶠ[𝓝 p] fun _ => η₀ (fun j => basis (J j)) := by
    simpa [f, A, V] using flatTensorExtension_eval_eventually_eq
      (I := I) (M := M) g p basis horth η₀ χ W hW J
  have hEqSet : {y : M | f y = η₀ (fun j => basis (J j))} ∈ 𝓝 p := by
    change ∀ᶠ y in 𝓝 p, f y = η₀ (fun j => basis (J j))
    exact hfconst
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hEqSet
  have hzeroFirst : (fun y => mvfderiv (I := I) f y (X y)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hUopen.mem_nhds hpU] with y hy
    have hfy : f =ᶠ[𝓝 y] fun _ => η₀ (fun j => basis (J j)) := by
      filter_upwards [hUopen.mem_nhds hy] with z hz
      exact hUsub hz
    rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
      (I := I) (v := X y) hfy]
    simp [mvfderiv]
  let V5 : Fin (s + 1) → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := Fin.cons X V
  let G : M → ℝ := fun y => d.nablaA y (fun j => V5 j y)
  have hG : G =ᶠ[𝓝 p] fun y => -(∑ j : Fin s, q j y) := by
    filter_upwards [hzeroFirst] with y hy
    simp only [Pi.zero_apply] at hy
    have hfirst := d.first.eval_smooth_slots (I := I) X V y
    have hXV : (fun j : Fin (s + 1) => V5 j y) =
        Fin.cons (X y) (fun j => V j y) := by
      funext j
      exact Fin.cases rfl (fun k => rfl) j
    change d.nablaA y (fun j : Fin (s + 1) => V5 j y) = _
    rw [hXV]
    rw [hfirst, hy, zero_sub]
    simp only [q, A]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext b
    by_cases hbj : b = j
    · subst b
      simp [D, covApply_apply]
    · simp [Function.update_of_ne hbj]
  have hqsum : (fun y : M => ∑ j : Fin s, q j y) = Finset.univ.sum q := by
    funext y
    simp [Finset.sum_apply]
  have hsumqmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ∑ j : Fin s, q j y) p := by
    rw [hqsum]
    apply MDifferentiableAt.sum
    intro j _
    exact (hqsm j).contMDiffAt.mdifferentiableAt (by simp)
  have hGderiv : mvfderiv (I := I) G p (X p) = 0 := by
    rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
      (I := I) (v := X p) hG]
    rw [DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.mvfderiv_neg_at
      (I := I) (x := p) (X p)]
    rw [hqsum]
    rw [DifferentialGeometry.mvfderiv_finset_sum_at
      (I := I) Finset.univ q (X p) (fun j _ =>
        (hqsm j).contMDiffAt.mdifferentiableAt (by simp))]
    simp [hqderiv]
  have hV5p : ∀ j : Fin (s + 1),
      V5 j p = Fin.cases (basis a) (fun k => basis (J k)) j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [V5] using hXp
    · simpa [V5] using hVp k
  have hslots :
      (Fin.cons (basis a) (Fin.cons (basis a) (fun j => basis (J j))) :
        Fin (s + 2) → TangentSpace I p) =
      (Fin.cons (X p) (fun j : Fin (s + 1) => V5 j p) : Fin (s + 2) → TangentSpace I p) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using hXp.symm
    · rw [Fin.cons_succ, Fin.cons_succ, hV5p k]
      rfl
  have hsecond := d.second.eval_smooth_slots (I := I) X V5 p
  have hsum2 : (∑ k : Fin (s + 1), d.nablaA p
      (Function.update (fun b : Fin (s + 1) => V5 b p) k
        ((leviCivitaConnection (I := I) g).toFun (fun y => V5 k y) p (X p)))) = 0 := by
    rw [hnabla]
    simp
  rw [hslots, hsecond]
  change mvfderiv (I := I) G p (X p) - _ = 0
  rw [hGderiv, hsum2, sub_zero]

omit [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
private theorem flatTensorExtension_metricTrace_center_zero
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    (horth : ∀ i j, g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    {s : ℕ} (η₀ : Tensor0SSpace s I p)
    (χ : SmoothBumpFunction I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g)
      (flatTensorExtension (I := I) (M := M) g p basis η₀ W)) :
    metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (d.nabla2A p) = 0 := by
  apply Coordinates.ext0S_basis (I := I) basis
  intro J
  change metricTrace0S2TensorInBasis (I := I) basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (d.nabla2A p)
      (fun a => basis (J a)) = 0
  rw [metricTrace0S2TensorInBasis_apply]
  unfold metricTrace0S2InBasis
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    exact flatTensorExtension_nabla2_diagonal_center_zero
      (I := I) g p basis horth η₀ χ W hW d i J
  · intro j _ hji
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
private theorem flatTensorExtension_hasCompactSupport
    {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    {s : ℕ} (A : Tensor0SSpace (s + 1) I p)
    (χ : SmoothBumpFunction I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y) :
    HasCompactSupport (fun y : M =>
      Tensor0SSpace.toModel (flatTensorExtension (I := I) (M := M) g p basis A W y)) := by
  classical
  refine χ.hasCompactSupport.mono ?_
  intro y hy
  by_contra hχ
  have hχ0 : χ y = 0 := by simpa using hχ
  apply hy
  have heta : flatTensorExtension (I := I) (M := M) g p basis A W y = 0 := by
    apply tensor0SSpace_ext (s + 1) y
    intro v
    rw [flatTensorExtension_apply]
    simp [hW, hχ0]
  have h := congrArg Tensor0SSpace.toModel heta
  simpa using h

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
  [NeZero (Module.finrank ℝ E)] in
private theorem flatTensorExtension_inner_self_le
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I p))
    (horth : ∀ i j : Idx, g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    {s : ℕ} (A : Tensor0SSpace (s + 1) I p)
    (χ : SmoothBumpFunction I p)
    (W : Idx → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (y : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y (s + 1)
        (flatTensorExtension (I := I) (M := M) g p basis A W y)
        (flatTensorExtension (I := I) (M := M) g p basis A W y) ≤
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p (s + 1) A A := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain (I := I) g p
  · let e : TangentSpace I p ≃L[ℝ] TangentSpace I y :=
      radialTransportEquiv (I := I) g p y hy
    let basisY : Module.Basis Idx ℝ (TangentSpace I y) := basis.map e.toLinearEquiv
    have hbasisY : ∀ i : Idx, basisY i =
        radialTransportSection (I := I) g p (basis i) y := by
      intro i
      change e (basis i) = radialTransportSection (I := I) g p (basis i) y
      rw [radialTransportEquiv_apply]
    have horthY : ∀ i j : Idx,
        g.inner y (basisY i) (basisY j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      rw [hbasisY i, hbasisY j]
      rw [radialTransportSection_inner_eq (I := I) g p (basis i) (basis j) y hy]
      exact horth i j
    have hinvY : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g y basisY
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basisY horthY
    have hinv0 : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g p basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
    have hcomp : ∀ J : Fin (s + 1) → Idx,
        Coordinates.component0S (I := I) basisY
            (flatTensorExtension (I := I) (M := M) g p basis A W y) J =
          (χ y) ^ (s + 1) * A (fun a => basis (J a)) := by
      intro J
      rw [Coordinates.component0S_apply, flatTensorExtension_apply]
      have hprod : ∀ K : Fin (s + 1) → Idx,
          (∏ a : Fin (s + 1), g.inner y (W (K a) y) (basisY (J a))) =
            (χ y) ^ (s + 1) * (if K = J then (1 : ℝ) else 0) := by
        intro K
        have hterm : ∀ a : Fin (s + 1),
            g.inner y (W (K a) y) (basisY (J a)) =
              χ y * (if K a = J a then (1 : ℝ) else 0) := by
          intro a
          rw [hW, ← hbasisY (K a)]
          rw [map_smul (g.inner y), smul_apply, smul_eq_mul]
          rw [horthY (K a) (J a)]
        calc
          (∏ a : Fin (s + 1), g.inner y (W (K a) y) (basisY (J a)))
              = ∏ a : Fin (s + 1), χ y * (if K a = J a then (1 : ℝ) else 0) := by
                simp_rw [hterm]
          _ = (χ y) ^ Fintype.card (Fin (s + 1)) *
                ∏ a : Fin (s + 1), (if K a = J a then (1 : ℝ) else 0) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
          _ = (χ y) ^ (s + 1) * (if K = J then (1 : ℝ) else 0) := by
                rw [Fintype.card_fin]
                congr 1
                by_cases hKJ : K = J
                case pos =>
                  subst J
                  simp
                case neg =>
                  have hne : ∃ a : Fin (s + 1), K a ≠ J a := by
                    by_contra hforall
                    apply hKJ
                    funext a
                    by_contra ha
                    exact hforall ⟨a, ha⟩
                  obtain ⟨a, ha⟩ := hne
                  rw [ite_eq_right hKJ]
                  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      have hsum :
          (∑ x : Fin (s + 1) → Idx,
            A (fun a => basis (x a)) *
              ∏ a : Fin (s + 1), g.inner y (W (x a) y) (basisY (J a))) =
          ∑ x : Fin (s + 1) → Idx,
            A (fun a => basis (x a)) *
              ((χ y) ^ (s + 1) * if x = J then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hprod]
      rw [hsum]
      have hfactor : (∑ x : Fin (s + 1) → Idx,
          A (fun a => basis (x a)) * ((χ y) ^ (s + 1) * if x = J then (1 : ℝ) else 0)) =
          (χ y) ^ (s + 1) * ∑ x : Fin (s + 1) → Idx,
            A (fun a => basis (x a)) * if x = J then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hfactor]
      congr 1
      rw [Finset.sum_eq_single J]
      · simp
      · intro K _ hKJ
        simp [hKJ]
      · intro hJ
        exact absurd (Finset.mem_univ J) hJ
    have hnormY := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g y (s + 1) basisY hinvY
      (flatTensorExtension (I := I) (M := M) g p basis A W y)
    have hnorm0 := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g p (s + 1) basis hinv0 A
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner (I := I) g y (s + 1)
      (flatTensorExtension (I := I) (M := M) g p basis A W y),
      ← DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner (I := I) g p (s + 1) A, hnormY, hnorm0]
    have hsum_nonneg : 0 ≤ ∑ J : Fin (s + 1) → Idx,
        (Coordinates.component0S (I := I) basis A J) ^ 2 :=
      Finset.sum_nonneg (fun J _ => sq_nonneg _)
    calc
      (∑ J : Fin (s + 1) → Idx,
          (Coordinates.component0S (I := I) basisY
            (flatTensorExtension (I := I) (M := M) g p basis A W y) J) ^ 2)
          = ∑ J : Fin (s + 1) → Idx,
              ((χ y) ^ (s + 1) * A (fun a => basis (J a))) ^ 2 := by
            simp_rw [hcomp]
      _ = ((χ y) ^ (s + 1)) ^ 2 *
            ∑ J : Fin (s + 1) → Idx, (A (fun a => basis (J a))) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro J _
            ring
      _ ≤ 1 * ∑ J : Fin (s + 1) → Idx, (A (fun a => basis (J a))) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ hsum_nonneg
            have hχ0 : 0 ≤ χ y := χ.nonneg
            have hχ1 : χ y ≤ 1 := χ.le_one
            have hpow0 : 0 ≤ (χ y) ^ (s + 1) := pow_nonneg hχ0 (s + 1)
            have hpow1 : (χ y) ^ (s + 1) ≤ 1 := pow_le_one₀ hχ0 hχ1
            nlinarith
      _ = ∑ J : Fin (s + 1) → Idx, (A (fun a => basis (J a))) ^ 2 := by
            rw [one_mul]
      _ = ∑ J : Fin (s + 1) → Idx,
            (Coordinates.component0S (I := I) basis A J) ^ 2 := by
            rfl
  · have hχ0 : χ y = 0 := by
      by_contra hχ
      exact hy (hsupport (subset_tsupport (χ : M → ℝ)
        (Function.mem_support.mpr hχ)))
    have hzero : flatTensorExtension (I := I) (M := M) g p basis A W y = 0 := by
      apply tensor0SSpace_ext (s + 1) y
      intro v
      rw [flatTensorExtension_apply]
      simp [hW, hχ0, pow_succ]
    rw [hzero]
    have hnonneg : 0 ≤ DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g p (s + 1) A A :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.inner_nonneg (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g p (s + 1)) A
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S] using hnonneg

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
private noncomputable def orthonormalBasisGeneralData
    (g : SmoothRiemannianMetric I M) (x : M) :
    { b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x) //
      ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 } := by
  classical
  let D := DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x
  letI : InnerProductSpace.Core ℝ (TangentSpace I x) := D.metric.toCore
  letI : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.metric.toCore
  letI : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.metric.toCore.toCore
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  refine ⟨b.toBasis, ?_⟩
  intro i j
  calc
    g.inner x (b.toBasis i) (b.toBasis j) =
        D.metric.inner (b.toBasis i) (b.toBasis j) :=
      (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner D (b.toBasis i) (b.toBasis j)).symm
    _ = inner ℝ (b.toBasis i) (b.toBasis j) :=
      (DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D.metric (b.toBasis i) (b.toBasis j)).symm
    _ = if i = j then (1 : ℝ) else 0 := b.inner_eq_ite i j

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem exists_orthonormalBasisAt_general
    (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ (d : ℕ) (basis : Module.Basis (Fin d) ℝ (TangentSpace I x)),
      ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
  classical
  let b := orthonormalBasisGeneralData (I := I) g x
  exact ⟨_, b.1, b.2⟩

omit [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
private theorem exists_tensorField_flat_at_succ
    {s : ℕ} (g : SmoothRiemannianMetric I M) (x₀ : M)
    (A : Tensor0SSpace (s + 1) I x₀) :
    ∃ (η : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := ∞) (s + 1))
      (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) η),
      HasCompactSupport (fun y : M => Tensor0SSpace.toModel (η y)) ∧
      η x₀ = A ∧
      d.nablaA x₀ = 0 ∧
      (∀ (Idx : Type*) [Fintype Idx] [DecidableEq Idx]
        (basis : Module.Basis Idx ℝ (TangentSpace I x₀))
        (gInv : Idx → Idx → ℝ), DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x₀ basis gInv →
        metricTrace0S2TensorInBasis (I := I) basis gInv (d.nabla2A x₀) = 0) ∧
      ∀ y : M, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y (s + 1) (η y) (η y) ≤
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x₀ (s + 1) A A := by
  classical
  obtain ⟨d0, basis, horth⟩ := exists_orthonormalBasisAt_general (I := I) g x₀
  obtain ⟨χ, W, hsupport, hW, _⟩ :=
    exists_localized_radial_transport_sections (I := I) g x₀ basis
  let η : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) (s + 1) :=
    flatTensorExtension (I := I) (M := M) g x₀ basis A W
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) (leviCivitaConnection (I := I) g) (∞ : WithTop ℕ∞) := by
    simpa [leviCivitaConnection, metricCov] using metricCov_smooth (I := I) (M := M) g
  let d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) η :=
    TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) (M := M)
      (leviCivitaConnection (I := I) g) hcov η
  have hWp : ∀ i : Fin d0, W i x₀ = basis i := by
    intro i
    rw [hW, χ.eq_one, one_smul]
    exact radialTransportSection_center (I := I) g x₀ (basis i) 0 (by
      rw [norm_zero]
      exact Geodesic.radialRadius_pos (I := I) g x₀)
  have hinv0 : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x₀ basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin d0)) := by
    intro i j
    constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, horth i j]
  refine ⟨η, d, ?_, ?_, ?_, ?_, ?_⟩
  · exact flatTensorExtension_hasCompactSupport (I := I) g x₀ basis A χ W hW
  · exact flatTensorExtension_initial (I := I) (M := M) g x₀ basis horth A W hWp
  · exact flatTensorExtension_nabla_center_zero (I := I) g x₀ basis horth A χ W hW d
  · intro Idx _ _ basis' gInv hinv'
    ext tail
    rw [metricTrace0S2TensorInBasis_apply]
    rw [metricTrace0S2InBasis_eq_metricTrace0S2InBasis (I := I) g basis' gInv hinv'
      basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin d0)) hinv0 (d.nabla2A x₀) tail]
    rw [← metricTrace0S2TensorInBasis_apply]
    exact congrArg (fun T => T tail)
      (flatTensorExtension_metricTrace_center_zero
        (I := I) g x₀ basis horth A χ W hW d)
  · exact flatTensorExtension_inner_self_le (I := I) (M := M) g x₀ basis horth A χ W hsupport hW

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem eventuallyConst_nabla_at_zero
    (g : SmoothRiemannianMetric I M)
    {η : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 0}
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) η)
    {y : M} {A : Tensor0SSpace 0 I y}
    (hη : η =ᶠ[𝓝 y] fun _ => A) :
    d.nablaA y = 0 := by
  classical
  apply tensor0SSpace_ext 1 y
  intro v
  have hv : v = Fin.cons (v 0) Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) y (v 0)
  have hfirst := d.first.eval_smooth_slots (I := I) X Fin.elim0 y
  rw [hX] at hfirst
  let emptySec : Fin 0 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := Fin.elim0
  change d.nablaA y (Fin.cons (v 0) Fin.elim0) = 0
  have htail : (fun a : Fin 0 => emptySec a y) = Fin.elim0 := by
    funext a
    exact Fin.elim0 a
  rw [← htail]
  rw [hfirst]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have hscalar : (fun p : M => η p (fun a : Fin 0 => emptySec a p)) =ᶠ[𝓝 y]
      fun _ => A Fin.elim0 := by
    filter_upwards [hη] with z hz
    rw [hz]
    congr 1
    funext a
    exact Fin.elim0 a
  rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
    (I := I) (v := v 0) hscalar]
  simp [mvfderiv, mfderiv_const]

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem eventuallyConst_nabla2_at_zero
    (g : SmoothRiemannianMetric I M)
    {η : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 0}
    (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) η)
    {y : M} {A : Tensor0SSpace 0 I y}
    (hη : η =ᶠ[𝓝 y] fun _ => A) :
    d.nabla2A y = 0 := by
  classical
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp hη
  apply tensor0SSpace_ext 2 y
  intro v
  have hv : v = Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0) := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change d.nabla2A y (Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0)) = 0
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) y (v 0)
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) y (v 1)
  let V : Fin 1 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun _ => Y
  have hsecond := d.second.eval_smooth_slots (I := I) X V y
  have hV : (fun j : Fin 1 => V j y) = Fin.cons (v 1) Fin.elim0 := by
    funext j
    fin_cases j
    simp [V, hY]
  have hXy : X y = v 0 := hX
  rw [hV, hXy] at hsecond
  rw [hsecond]
  have hscalar : (fun z : M => d.nablaA z (fun j : Fin 1 => V j z)) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hUopen.mem_nhds hyU] with z hz
    have hηz : η =ᶠ[𝓝 z] fun _ => A := by
      filter_upwards [hUopen.mem_nhds hz] with w hw
      exact hUsub hw
    have hz0 := eventuallyConst_nabla_at_zero (I := I) (M := M) g d hηz
    rw [hz0]
    simp
  have hzero := eventuallyConst_nabla_at_zero (I := I) (M := M) g d hη
  rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
    (I := I) (v := v 0) hscalar]
  rw [hzero]
  simp only [Tensor0SSpace.zero_apply, Finset.sum_const_zero]
  rw [sub_zero]
  change (mfderiv% (fun _ : M => (0 : ℝ)) y) (v 0) = 0
  rw [mfderiv_const]
  simp

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem inner0S_zero_eq
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B : Tensor0SSpace 0 I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 0 A B = A Fin.elim0 * B Fin.elim0 := by
  unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.scalarMetricData DifferentialGeometry.Geometry.Metric.MetricFiberData.inner
    DifferentialGeometry.Geometry.Metric.MetricFiberData.pullback DifferentialGeometry.Geometry.Metric.MetricFiberData.real DifferentialGeometry.Geometry.Metric.MetricFiberData.ofFlat
    DifferentialGeometry.Geometry.Metric.MetricFiberData.realFlatLinear
  change
    ((continuousMultilinearCurryFin0 Real (TangentSpace I x) Real)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x) A)) *
      ((continuousMultilinearCurryFin0 Real (TangentSpace I x) Real)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x) B)) =
      A Fin.elim0 * B Fin.elim0
  rw [continuousMultilinearCurryFin0_apply, continuousMultilinearCurryFin0_apply]
  rw [tensor0SSpaceFiberContinuousLinearEquiv_apply,
    tensor0SSpaceFiberContinuousLinearEquiv_apply]
  have hzero : (0 : Fin 0 → TangentSpace I x) = Fin.elim0 := Subsingleton.elim _ _
  rw [hzero]
  rfl

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem exists_tensorField_flat_at_zero
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (A : Tensor0SSpace 0 I x₀) :
    ∃ (η : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := ∞) 0)
      (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) η),
      HasCompactSupport (fun y : M => Tensor0SSpace.toModel (η y)) ∧
      η x₀ = A ∧
      d.nablaA x₀ = 0 ∧
      (∀ (Idx : Type*) [Fintype Idx] [DecidableEq Idx]
        (basis : Module.Basis Idx ℝ (TangentSpace I x₀))
        (gInv : Idx → Idx → ℝ), DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x₀ basis gInv →
        metricTrace0S2TensorInBasis (I := I) basis gInv (d.nabla2A x₀) = 0) ∧
      ∀ y : M, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y 0 (η y) (η y) ≤
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x₀ 0 A A := by
  classical
  let a : ℝ := A Fin.elim0
  let χ : SmoothBumpFunction I x₀ := linExtBump (I := I) x₀
  let f : M → ℝ := fun y => χ y * a
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    dsimp [f]
    exact χ.contMDiff.mul contMDiff_const
  let η : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 0 :=
    Coordinates.Field.Tensor0SField.fromScalarField (n := ∞) f hf
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) (leviCivitaConnection (I := I) g) (∞ : WithTop ℕ∞) := by
    simpa [leviCivitaConnection, metricCov] using metricCov_smooth (I := I) (M := M) g
  let d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) η :=
    TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) (M := M)
      (leviCivitaConnection (I := I) g) hcov η
  have hη : η =ᶠ[𝓝 x₀] fun _ => A := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    apply tensor0SSpace_ext 0 y
    intro v
    rw [Coordinates.Field.Tensor0SField.fromScalarField_apply]
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    rw [hv]
    simp [f, hy, a]
    rfl
  refine ⟨η, d, ?_, hη.eq_of_nhds, eventuallyConst_nabla_at_zero (I := I) (M := M) g d hη, ?_, ?_⟩
  · refine χ.hasCompactSupport.mono ?_
    intro y hy
    by_contra hχ
    have hχ0 : χ y = 0 := by simpa using hχ
    apply hy
    have heta : η y = 0 := by
      apply tensor0SSpace_ext 0 y
      intro v
      rw [Coordinates.Field.Tensor0SField.fromScalarField_apply]
      simp [f, hχ0]
    have h := congrArg Tensor0SSpace.toModel heta
    simpa using h
  · intro Idx _ _ basis gInv hinv
    have h2 := eventuallyConst_nabla2_at_zero (I := I) (M := M) g d hη
    rw [h2]
    apply tensor0SSpace_ext 0 x₀
    intro tail
    rw [metricTrace0S2TensorInBasis_apply]
    simp [metricTrace0S2InBasis]
  · intro y
    rw [inner0S_zero_eq (I := I) (M := M) g y, inner0S_zero_eq (I := I) (M := M) g x₀]
    have hηy : η y Fin.elim0 = χ y * a := by
      rw [Coordinates.Field.Tensor0SField.fromScalarField_apply]
    rw [hηy]
    have hχ0 : 0 ≤ χ y := χ.nonneg
    have hχ1 : χ y ≤ 1 := χ.le_one
    have hχ2 : (χ y) ^ 2 ≤ 1 := by nlinarith
    calc
      (χ y * a) * (χ y * a) = (χ y) ^ 2 * a ^ 2 := by ring
      _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right hχ2 (sq_nonneg a)
      _ = a * a := by ring

omit [IsManifold I 3 M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
theorem exists_tensorField_flat_at {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (A : Tensor0SSpace s I x₀) :
    ∃ (η : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := ∞) s)
      (d : TensorNabla.Iterated.CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) η),
      HasCompactSupport (fun y : M => Tensor0SSpace.toModel (η y)) ∧
      η x₀ = A ∧
      d.nablaA x₀ = 0 ∧
      (∀ (Idx : Type*) [Fintype Idx] [DecidableEq Idx]
        (basis : Module.Basis Idx ℝ (TangentSpace I x₀))
        (gInv : Idx → Idx → ℝ), DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x₀ basis gInv →
        metricTrace0S2TensorInBasis (I := I) basis gInv (d.nabla2A x₀) = 0) ∧
      ∀ y : M, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s (η y) (η y) ≤
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x₀ s A A := by
  cases s with
  | zero => exact exists_tensorField_flat_at_zero (I := I) (M := M) g x₀ A
  | succ s => exact exists_tensorField_flat_at_succ (I := I) (M := M) g x₀ A

end TensorTransport
end RadialTransportLinear

end DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial

end

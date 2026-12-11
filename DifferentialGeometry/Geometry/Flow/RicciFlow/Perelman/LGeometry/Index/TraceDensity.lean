module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Regularized
public import DifferentialGeometry.Geometry.Curvature.MetricPairing
public import DifferentialGeometry.Geometry.Metric.OrthonormalBasis
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem sum_diag_eq_trace
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (B : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) :
    ∑ i, B (vec2 (e i) (e i)) = metricTracePair0SAt (I := I) g B := by
  classical
  obtain ⟨basis, hbasis⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_basis_of_metric_orthonormal
      (I := I) g x e hON
  have hONbasis : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    exact hON i j
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hONbasis
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real E))) hinv]
  simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hbasis]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem sum_ricciSharp_sq
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, g.inner x (ricciSharp (I := I) g x (e i))
        (ricciSharp (I := I) g x (e i)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 (metricRicci (I := I) (M := M) g x) := by
  classical
  obtain ⟨basis, hbasis⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_basis_of_metric_orthonormal
      (I := I) g x e hON
  have hONbasis : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    exact hON i j
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hONbasis
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x 2 basis hinv]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sum_fin_two_fun]
  apply Finset.sum_congr rfl
  intro i _
  rw [g_inner_eq_orthonormal_parseval_sum (I := I) g x
    (ricciSharp (I := I) g x (e i)) (ricciSharp (I := I) g x (e i)) e hON]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_ricciSharp (I := I) g x (e i) (e j),
    inner_ricciSharp_right (I := I) g x (e i) (e j)]
  simp only [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, hbasis, metricRicci_apply]
  have hslots : (fun a : Fin 2 => e (if a = 0 then i else j)) =
      vec2 (e i) (e j) := by
    funext a
    fin_cases a <;> rfl
  rw [hslots, metricRicciAt_apply_eq_ricciTensor]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem sum_rm04_diag
    (g : SmoothRiemannianMetric I M) (x : M) (A : TangentSpace I x)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, metricRm04 (I := I) (M := M) g x (vec4 (e i) A A (e i)) =
      metricRicci (I := I) (M := M) g x (vec2 A A) := by
  classical
  rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x A A e hON]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [metricRm04_apply]
  exact DifferentialGeometry.Geometry.Curvature.metricRm04At_inner
    (I := I) g x (e i) A A (e i)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem sum_hessian_diag
    (g : SmoothRiemannianMetric I M) (x : M) (f : M → Real)
    (hf : ContMDiff I (modelWithCornersSelf Real Real) ∞ f)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, hessianSec (I := I) (leviCivitaConnection (I := I) g)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g)
        f hf x (vec2 (e i) (e i)) =
      laplacian (I := I) (leviCivitaConnection (I := I) g) g f x := by
  have hmc : IsMetricCompatible (I := I) (leviCivitaConnection (I := I) g) g := by
    simpa [leviCivitaConnection] using
      (leviCivitaConnection_isMetricCompatible (I := I) g)
  have hreal := scalarLap_smooth (I := I) (M := M)
    (leviCivitaConnection (I := I) g)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g)
    g hmc f hf (x := x)
  exact (sum_diag_eq_trace (I := I) g x e hON
    (hessianSec (I := I) (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g) f hf x)).trans
    (ScalarLaplacianRealizesTraceAt.eq_trace
      (I := I) (leviCivitaConnection (I := I) g) g f _ hreal).symm

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem totalNabla_ricci_apply
    (g : SmoothRiemannianMetric I M)
    (X V W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) :
    totalNabla0SFun (𝕜 := Real) (I := I) 2 (leviCivitaConnection (I := I) g)
        (metricRicci (I := I) (M := M) g) x (vec3 (X x) (V x) (W x)) =
      nablaRicci (I := I) g X V W x := by
  have htotal := totalNabla0SFun_apply_section (𝕜 := Real) (I := I) 2
    (leviCivitaConnection (I := I) g) X (metricRicci (I := I) (M := M) g) x
    (vec2 (V x) (W x))
  have hslots : Fin.cons (X x) (vec2 (V x) (W x)) =
      vec3 (X x) (V x) (W x) := by
    funext i
    fin_cases i <;> rfl
  rw [← hslots, htotal]
  rw [nabla0S_two_apply (I := I) (leviCivitaConnection (I := I) g) X V W
    (metricRicci (I := I) (M := M) g) x]
  unfold nablaRicci
  have hfun :
      (fun p : M => metricRicci (I := I) (M := M) g p
        (vec2 (V p) (W p))) =
      (fun p : M => ricciTensor (I := I) g p (V p) (W p)) := by
    funext p
    rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  rw [hfun]
  simp only [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
private theorem sum_nablaRicci_first
    (g : SmoothRiemannianMetric I M) (x : M) (A : TangentSpace I x)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2 (leviCivitaConnection (I := I) g)
        (metricRicci (I := I) (M := M) g) x (vec3 A (e i) (e i)) =
      nablaScalar (I := I) g
        (ContMDiffSection.exists_eq_at
          (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
  classical
  let X := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose
  have hX : X x = A := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose_spec
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I) 2 (leviCivitaConnection (I := I) g)
    (metricRicci (I := I) (M := M) g) x
  let Q : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x := DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) 2 x dRic A
  let B : Fin (Module.finrank Real E) → TangentSpace I x :=
    fun i ↦ smoothOrthoFrame (I := I) g x i x
  have hBON : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0 :=
    fun i j ↦ smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have htrace := (sum_diag_eq_trace (I := I) g x e hON Q).trans
    (sum_diag_eq_trace (I := I) g x B hBON Q).symm
  have hQ (v : TangentSpace I x) : Q (vec2 v v) = dRic (vec3 A v v) := by
    change (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) 2 x dRic A) (vec2 v v) = _
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ hQ (e i)),
    Finset.sum_congr rfl (fun i _ ↦ hQ (B i))] at htrace
  rw [htrace]
  rw [nablaScalar_eq_frame_trace_nablaRicci (I := I) g]
  apply Finset.sum_congr rfl
  intro i _
  let Bi : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨smoothOrthoFrame (I := I) g x i,
      smoothOrthoFrame_smooth (I := I) g x i⟩
  simpa only [hX, Bi, B, ContMDiffSection.coeFn_mk] using
    (totalNabla_ricci_apply (I := I) g X Bi Bi x)

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
private theorem sum_nablaRicci_div
    (g : SmoothRiemannianMetric I M) (x : M) (A : TangentSpace I x)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2 (leviCivitaConnection (I := I) g)
        (metricRicci (I := I) (M := M) g) x (vec3 (e i) (e i) A) =
      (1 / 2 : Real) * nablaScalar (I := I) g
        (ContMDiffSection.exists_eq_at
          (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
  classical
  let X := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose
  have hX : X x = A := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose_spec
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I) 2 (leviCivitaConnection (I := I) g)
    (metricRicci (I := I) (M := M) g) x
  let dRic' : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x := dRic.domDomCongr (Equiv.swap 0 2)
  let Q : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x := DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) 2 x dRic' A
  let B : Fin (Module.finrank Real E) → TangentSpace I x :=
    fun i ↦ smoothOrthoFrame (I := I) g x i x
  have hBON : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0 :=
    fun i j ↦ smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have htrace := (sum_diag_eq_trace (I := I) g x e hON Q).trans
    (sum_diag_eq_trace (I := I) g x B hBON Q).symm
  have hQ (v : TangentSpace I x) : Q (vec2 v v) = dRic (vec3 v v A) := by
    change (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) 2 x dRic' A) (vec2 v v) = _
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
    change dRic.domDomCongr (Equiv.swap 0 2) _ = _
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.domDomCongr_apply]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ hQ (e i)),
    Finset.sum_congr rfl (fun i _ ↦ hQ (B i))] at htrace
  rw [htrace]
  rw [← contracted_second_bianchi (I := I) g X.contMDiff]
  apply Finset.sum_congr rfl
  intro i _
  let Bi : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨smoothOrthoFrame (I := I) g x i,
      smoothOrthoFrame_smooth (I := I) g x i⟩
  simpa only [hX, Bi, B, ContMDiffSection.coeFn_mk] using
    (totalNabla_ricci_apply (I := I) g Bi Bi X x)

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_trace
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M)
    (P : Fin (Module.finrank Real E) → ∀ r, TangentSpace I (alpha r))
    (s : Real)
    (hDP : ∀ i,
      covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (alpha s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - s ^ 2)).inner (alpha s) (P i s) (P j s) =
        if i = j then 1 else 0) :
    ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndexIntegrand S T alpha (P i) (P i) s =
      2 * s ^ 2 * DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (T - s ^ 2) (alpha s) -
        (1 / 2 : Real) * S.ricciAt (T - s ^ 2) (alpha s)
          (vec2 (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) +
        s ^ 2 * laplacian (I := I)
          (leviCivitaConnection (I := I) (S.metric (T - s ^ 2)))
          (S.metric (T - s ^ 2)) (S.scalar (T - s ^ 2)) (alpha s) := by
  classical
  let t := T - s ^ 2
  let g := S.metric t
  let x := alpha s
  let A := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.connection t) (S.ricci t) x
  have hD :
      ∑ i, g.inner x
          (covDerivAlong (I := I) g alpha (P i) s)
          (covDerivAlong (I := I) g alpha (P i) s) =
        4 * s ^ 2 * DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x := by
    simp_rw [g, t, x, hDP]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsharp :
        ∑ i, (S.metric (T - s ^ 2)).inner (alpha s)
            (ricciSharp (I := I) (S.metric (T - s ^ 2)) (alpha s) (P i s))
            (ricciSharp (I := I) (S.metric (T - s ^ 2)) (alpha s) (P i s)) =
          DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (T - s ^ 2) (alpha s) := by
      simpa only [g, t, x, DifferentialGeometry.Geometry.Metric.Family.ricciNorm, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci] using
        (sum_ricciSharp_sq (I := I) g x (fun i ↦ P i s) hON)
    rw [hsharp]
    ring
  have hRm :
      ∑ i, S.rm04 t x (vec4 (P i s) A A (P i s)) =
        S.ricciAt t x (vec2 A A) := by
    change ∑ i, metricRm04 (I := I) (M := M) g x
        (vec4 (P i s) A A (P i s)) =
      metricRicciAt (I := I) (M := M) g x (vec2 A A)
    simpa only [metricRicci_apply] using
      (sum_rm04_diag (I := I) g x A (fun i ↦ P i s) hON)
  have hHess :
      ∑ i, hessianSec (I := I) (S.connection t)
          (metricCov_smooth (I := I) g) (S.scalar t)
          (scalarSmoothOfSolution (I := I) S t) x (vec2 (P i s) (P i s)) =
        laplacian (I := I) (leviCivitaConnection (I := I) g) g (S.scalar t) x := by
    change ∑ i, hessianSec (I := I) (leviCivitaConnection (I := I) g)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t) x
        (vec2 (P i s) (P i s)) =
      laplacian (I := I) (leviCivitaConnection (I := I) g) g (S.scalar t) x
    exact sum_hessian_diag (I := I) g x (S.scalar t)
      (scalarSmoothOfSolution (I := I) S t) (fun i ↦ P i s) hON
  have hFirst :
      ∑ i, dRic (vec3 A (P i s) (P i s)) =
        nablaScalar (I := I) g
          (ContMDiffSection.exists_eq_at
            (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
    change ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2
        (leviCivitaConnection (I := I) g) (metricRicci (I := I) (M := M) g) x
        (vec3 A (P i s) (P i s)) = _
    exact sum_nablaRicci_first (I := I) g x A (fun i ↦ P i s) hON
  have hDiv :
      ∑ i, dRic (vec3 (P i s) (P i s) A) =
        (1 / 2 : Real) * nablaScalar (I := I) g
          (ContMDiffSection.exists_eq_at
            (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
    change ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2
        (leviCivitaConnection (I := I) g) (metricRicci (I := I) (M := M) g) x
        (vec3 (P i s) (P i s) A) = _
    exact sum_nablaRicci_div (I := I) g x A (fun i ↦ P i s) hON
  have hSymm (i : Fin (Module.finrank Real E)) :
      dRic (vec3 (P i s) A (P i s)) = dRic (vec3 (P i s) (P i s) A) := by
    change totalNabla0SFun (𝕜 := Real) (I := I) 2
        (leviCivitaConnection (I := I) g) (metricRicci (I := I) (M := M) g) x
          (vec3 (P i s) A (P i s)) =
      totalNabla0SFun (𝕜 := Real) (I := I) 2
        (leviCivitaConnection (I := I) g) (metricRicci (I := I) (M := M) g) x
          (vec3 (P i s) (P i s) A)
    exact metricNablaSymm (I := I) (M := M) g x (P i s) A (P i s)
  have hMid :
      (∑ i, dRic (vec3 (P i s) A (P i s))) =
        ∑ i, dRic (vec3 (P i s) (P i s) A) := by
    exact Finset.sum_congr rfl (fun i _ ↦ hSymm i)
  have hDeriv :
      (∑ i, dRic (vec3 A (P i s) (P i s))) -
          (∑ i, dRic (vec3 (P i s) A (P i s))) -
          (∑ i, dRic (vec3 (P i s) A (P i s))) = 0 := by
    rw [hMid]
    rw [hFirst, hDiv]
    ring
  change
    ∑ i, ((1 / 2 : Real) *
          (g.inner x (covDerivAlong (I := I) g alpha (P i) s)
              (covDerivAlong (I := I) g alpha (P i) s) -
            S.rm04 t x (vec4 (P i s) A A (P i s))) +
        s ^ 2 * hessianSec (I := I) (S.connection t)
          (metricCov_smooth (I := I) g) (S.scalar t)
          (scalarSmoothOfSolution (I := I) S t) x (vec2 (P i s) (P i s)) +
        s * (dRic (vec3 A (P i s) (P i s)) -
          dRic (vec3 (P i s) A (P i s)) -
          dRic (vec3 (P i s) A (P i s)))) =
      2 * s ^ 2 * DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x -
        (1 / 2 : Real) * S.ricciAt t x (vec2 A A) +
        s ^ 2 * laplacian (I := I) (leviCivitaConnection (I := I) g) g (S.scalar t) x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hD, hRm, hHess, hDeriv]
  ring

end DifferentialGeometry.RicciFlow.Perelman

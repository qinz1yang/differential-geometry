module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Analysis.Calculus.ContDiff.AnisotropicJoint
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.Naturality
section

open scoped Manifold ContDiff BigOperators

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F] [CompleteSpace F] [NeZero (Module.finrank Real F)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [FiniteDimensional ℝ F] [CompleteSpace F] [NeZero (Module.finrank ℝ F)] [IsManifold I ∞ M]
  [IsManifold J ∞ N] in
private theorem mvfderiv_comp_diffeomorphCross
    (f : N → Real) (Phi : M ≃ₘ⟮I, J⟯ N) (x : M)
    (v : TangentSpace I x)
    (hf : MDifferentiableAt J 𝓘(Real, Real) f (Phi x)) :
    mvfderiv (I := I) (fun y : M => f (Phi y)) x v =
      mvfderiv (I := J) f (Phi x)
        (mfderiv I J (Phi : M → N) x v) := by
  have hPhi : MDifferentiableAt I J (Phi : M → N) x :=
    Phi.mdifferentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  rw [mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv]
  simpa [Function.comp_def] using
    mfderiv_comp_apply (I := I) (I' := J) (I'' := 𝓘(Real, Real)) x hf hPhi v

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
theorem metricCovDeriv_pullbackCross
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold J 1 N] [IsManifold J 2 N]
    [IsManifold J ((∞ : WithTop ℕ∞) + 1) N]
    (h gRef : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) :
    ∀ a : Nat, ∀ x : M, ∀ slots : Fin (a + 2) → TangentSpace I x,
      Convergence.CovariantDerivative.metricCovDeriv (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) h Phi)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) a x slots =
        Convergence.CovariantDerivative.metricCovDeriv (I := J) h gRef a (Phi x)
          (fun q : Fin (a + 2) => mfderiv I J (Phi : M → N) x (slots q)) := by
  intro a x slots
  rw [Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField (I := I) (M := M)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) h Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) a,
      Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField (I := J) h gRef a]
  exact DifferentialGeometry.Geometry.Connection.covDerivOfField_pullbackMetricCross
    gRef Phi (MetricCompatibility.Tensor.metricTensorField
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) h Phi))
    (MetricCompatibility.Tensor.metricTensorField h)
    (fun x v => by
      rw [MetricCompatibility.Tensor.metricTensorField_apply, MetricCompatibility.Tensor.metricTensorField_apply,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]) a x slots

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
theorem metricDiffCovDerivAt_pullbackCross
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold J 1 N] [IsManifold J 2 N]
    [IsManifold J ((∞ : WithTop ℕ∞) + 1) N]
    (gk gInf gRef : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (a : Nat) (x : M) (slots : Fin (a + 2) → TangentSpace I x) :
    metricDiffCovDerivAt (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gk Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gInf Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) x slots =
      metricDiffCovDerivAt (I := J) a gk gInf gRef (Phi x)
        (fun q : Fin (a + 2) => mfderiv I J (Phi : M → N) x (slots q)) := by
  unfold metricDiffCovDerivAt
  calc
    (Convergence.CovariantDerivative.metricCovDeriv (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gk Phi)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) a x -
        Convergence.CovariantDerivative.metricCovDeriv (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gInf Phi)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) a x) slots =
        Convergence.CovariantDerivative.metricCovDeriv (I := I)
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gk Phi)
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) a x slots -
          Convergence.CovariantDerivative.metricCovDeriv (I := I)
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gInf Phi)
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) a x slots :=
      TensorField.Tensor0SSpace.sub_apply (a + 2) x _ _ slots
    _ = Convergence.CovariantDerivative.metricCovDeriv (I := J) gk gRef a (Phi x)
          (fun q : Fin (a + 2) => mfderiv I J (Phi : M → N) x (slots q)) -
        Convergence.CovariantDerivative.metricCovDeriv (I := J) gInf gRef a (Phi x)
          (fun q : Fin (a + 2) => mfderiv I J (Phi : M → N) x (slots q)) := by
      rw [metricCovDeriv_pullbackCross, metricCovDeriv_pullbackCross]
    _ = (Convergence.CovariantDerivative.metricCovDeriv (I := J) gk gRef a (Phi x) -
          Convergence.CovariantDerivative.metricCovDeriv (I := J) gInf gRef a (Phi x))
        (fun q : Fin (a + 2) => mfderiv I J (Phi : M → N) x (slots q)) :=
      (TensorField.Tensor0SSpace.sub_apply (a + 2) (Phi x) _ _ _).symm

omit [NeZero (Module.finrank ℝ E)]
  [NeZero (Module.finrank ℝ F)] in
theorem ricciTensor_cross
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x v w =
      ricciTensor (I := J) g (Phi x)
        (mfderiv I J (Phi : M → N) x v)
        (mfderiv I J (Phi : M → N) x w) := by
  classical
  let _ : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := J) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := J) g
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x
  let dPhi : TangentSpace I x ≃L[Real] TangentSpace J (Phi x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv Phi (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  let idxEquiv :
      Fin (Module.finrank Real (TangentSpace I x)) ≃
        Fin (Module.finrank Real (TangentSpace J (Phi x))) :=
    finCongr dPhi.toLinearEquiv.finrank_eq
  let basis' :
      Module.Basis (Fin (Module.finrank Real (TangentSpace J (Phi x))))
        Real (TangentSpace J (Phi x)) :=
    (basis.map dPhi.toLinearEquiv).reindex idxEquiv
  have hdPhi_apply : ∀ u : TangentSpace I x,
      dPhi u = mfderiv I J (Phi : M → N) x u := by
    intro u
    have hco :=
      Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := Phi) (x := x) (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    exact congrArg
      (fun f : TangentSpace I x →L[Real] TangentSpace J (Phi x) => f u) hco
  have hbasis'_apply : ∀ j,
      basis' j =
        mfderiv I J (Phi : M → N) x (basis (idxEquiv.symm j)) := by
    intro j
    change ((basis.map dPhi.toLinearEquiv).reindex idxEquiv) j = _
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change dPhi (basis (idxEquiv.symm j)) =
      mfderiv I J (Phi : M → N) x (basis (idxEquiv.symm j))
    exact hdPhi_apply _
  have hON' : ∀ i j,
      g.inner (Phi x) (basis' i) (basis' j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    rw [hbasis'_apply i, hbasis'_apply j,
      ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
        (I := I) (J := J) g Phi x
        (basis (idxEquiv.symm i)) (basis (idxEquiv.symm j))]
    simpa using hON (idxEquiv.symm i) (idxEquiv.symm j)
  rw [ricciTensor_eq_orthonormal_trace
        (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
        x v w (fun i => basis i) hON,
      ricciTensor_eq_orthonormal_trace
        (I := J) g (Phi x)
        (mfderiv I J (Phi : M → N) x v)
        (mfderiv I J (Phi : M → N) x w)
        (fun i => basis' i) hON']
  refine Fintype.sum_equiv idxEquiv _ _ ?_
  intro i
  have hbasis'_comp :
      basis' (idxEquiv i) =
        mfderiv I J (Phi : M → N) x (basis i) := by
    simpa using hbasis'_apply (idxEquiv i)
  rw [hbasis'_comp]
  rw [(DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi).symm x
        (riemannOp
          (cov := leviCivitaConnection (I := I)
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi))
          x (basis i) v w) (basis i),
      ← Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp
        (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
        x (basis i) v w (basis i),
      metricRm04Standard_pullbackCross
        (I := I) (J := J) g Phi x (basis i) v w (basis i),
      Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp
        (I := J) g (Phi x)
        (mfderiv I J (Phi : M → N) x (basis i))
        (mfderiv I J (Phi : M → N) x v)
        (mfderiv I J (Phi : M → N) x w)
        (mfderiv I J (Phi : M → N) x (basis i)),
      g.symm (Phi x)
        (mfderiv I J (Phi : M → N) x (basis i))
        (riemannOp (cov := leviCivitaConnection (I := J) g) (Phi x)
          (mfderiv I J (Phi : M → N) x (basis i))
          (mfderiv I J (Phi : M → N) x v)
          (mfderiv I J (Phi : M → N) x w))]

omit [NeZero (Module.finrank ℝ E)]
  [NeZero (Module.finrank ℝ F)] in
theorem metricRicci_cross
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (slots : Fin 2 → TangentSpace I x) :
    metricRicci (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x slots =
      metricRicci (I := J) g (Phi x)
        (fun q : Fin 2 => mfderiv I J (Phi : M → N) x (slots q)) := by
  have hleft :
      metricRicci (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x
          (vec2 (slots 0) (slots 1)) =
        ricciTensor (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
          x (slots 0) (slots 1) := by
    rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  have hright :
      metricRicci (I := J) g (Phi x)
          (vec2
            (mfderiv I J (Phi : M → N) x (slots 0))
            (mfderiv I J (Phi : M → N) x (slots 1))) =
        ricciTensor (I := J) g (Phi x)
          (mfderiv I J (Phi : M → N) x (slots 0))
          (mfderiv I J (Phi : M → N) x (slots 1)) := by
    rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  rw [show vec2 (slots 0) (slots 1) = slots from by
    funext i
    fin_cases i <;> rfl] at hleft
  rw [show
      vec2
          (mfderiv I J (Phi : M → N) x (slots 0))
          (mfderiv I J (Phi : M → N) x (slots 1)) =
        (fun q : Fin 2 => mfderiv I J (Phi : M → N) x (slots q)) from by
    funext i
    fin_cases i <;> rfl] at hright
  rw [hleft, ricciTensor_cross (I := I) (J := J) g Phi x (slots 0) (slots 1),
    ← hright]

omit [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
  [CompleteSpace F]
  [NeZero (Module.finrank ℝ F)] in
theorem normSq0S_pullbackCross_eval_of_orthonormal
    [SigmaCompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (x : M) (s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j : Idx,
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi).inner x
          (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (Tpb : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s x)
    (T : TensorField.Tensor0SSpace (𝕜 := Real) (E := F) (H := G)
      (I := J) (M := N) s (Phi x))
    (hT : ∀ slots : Fin s → TangentSpace I x,
      Tpb slots = T (fun q : Fin s => mfderiv I J (Phi : M → N) x (slots q))) :
    TensorInner.FiberMetric.normSq0S (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x s Tpb =
      TensorInner.FiberMetric.normSq0S (I := J) g (Phi x) s T := by
  let _ := (inferInstance : (SigmaCompactSpace M))
  classical
  let : Fintype Idx := Fintype.ofFinite Idx
  let dPhi : TangentSpace I x ≃L[Real] TangentSpace J (Phi x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv Phi (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  let basis' : Module.Basis Idx Real (TangentSpace J (Phi x)) :=
    basis.map dPhi.toLinearEquiv
  have hdPhi_apply : ∀ v : TangentSpace I x,
      dPhi v = mfderiv I J (Phi : M → N) x v := by
    intro v
    have h :=
      Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := Phi) (x := x) (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    exact congrArg (fun f : TangentSpace I x →L[Real] TangentSpace J (Phi x) => f v) h
  have hbasis'_apply : ∀ i : Idx,
      basis' i = mfderiv I J (Phi : M → N) x (basis i) := by
    intro i
    have hmap : basis' i = dPhi (basis i) := by
      change (basis.map dPhi.toLinearEquiv) i = dPhi (basis i)
      rw [Module.Basis.map_apply]
      rfl
    rw [hmap, hdPhi_apply (basis i)]
  have hON' : ∀ i j : Idx,
      g.inner (Phi x) (basis' i) (basis' j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    have hsrc := hON i j
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner] at hsrc
    simpa [hbasis'_apply i, hbasis'_apply j] using hsrc
  have hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x basis
        (identityInvMetric (Idx := Idx)) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  have hinv' :
      TensorInner.Cotangent.MetricInverseInBasis (I := J) g (Phi x) basis'
        (identityInvMetric (Idx := Idx)) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := J) g basis' hON'
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  rw [normSq0S_identity_eq_sum_sq (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x s basis hinv Tpb,
    normSq0S_identity_eq_sum_sq (I := J) g (Phi x) s basis' hinv' T]
  apply Finset.sum_congr rfl
  intro slots _
  congr 1
  rw [TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply, hT]
  exact congrArg T (funext fun q => (hbasis'_apply (slots q)).symm)

omit [NeZero (Module.finrank ℝ E)]
  [NeZero (Module.finrank ℝ F)] in
theorem metricScalar_cross
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (x : M) :
    metricScalarAt (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x =
      metricScalarAt (I := J) g (Phi x) := by
  classical
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x
  let dPhi : TangentSpace I x ≃L[Real] TangentSpace J (Phi x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv Phi (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  let basis' : Module.Basis _ Real (TangentSpace J (Phi x)) :=
    basis.map dPhi.toLinearEquiv
  have hbasis'_apply : ∀ i,
      basis' i = mfderiv I J (Phi : M → N) x (basis i) := by
    intro i
    have hco :=
      Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := Phi) (x := x) (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    change (basis.map dPhi.toLinearEquiv) i = _
    rw [Module.Basis.map_apply]
    exact congrArg
      (fun f : TangentSpace I x →L[Real] TangentSpace J (Phi x) => f (basis i)) hco
  have hON' : ∀ i j,
      g.inner (Phi x) (basis' i) (basis' j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    have hsrc := hON i j
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner] at hsrc
    simpa [hbasis'_apply i, hbasis'_apply j] using hsrc
  have hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
        x basis identityInvMetric := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
        (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
        basis hON i j
  have hinv' :
      TensorInner.Cotangent.MetricInverseInBasis (I := J) g (Phi x) basis'
        identityInvMetric := by
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := J) g basis' hON' i j
  rw [metricScalarAt_def, metricScalarAt_def,
    metricTracePair0SAt_eq_sum_basis
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
      basis identityInvMetric hinv
      (metricRicciAt (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x),
    metricTracePair0SAt_eq_sum_basis
      (I := J) g basis' identityInvMetric hinv'
      (metricRicciAt (I := J) g (Phi x))]
  refine Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => ?_))
  have hric :
      metricRicciAt (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x
          (vec2 (basis i) (basis j)) =
        metricRicciAt (I := J) g (Phi x)
          (vec2 (basis' i) (basis' j)) := by
    rw [metricRicciAt_apply_eq_ricciTensor,
      metricRicciAt_apply_eq_ricciTensor,
      hbasis'_apply i, hbasis'_apply j]
    exact ricciTensor_cross (I := I) (J := J) g Phi x (basis i) (basis j)
  rw [hric]

omit [NeZero (Module.finrank ℝ E)]
  [NeZero (Module.finrank ℝ F)] in
theorem ricciNormSq_cross
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (x : M) :
    TensorInner.FiberMetric.normSq0S (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
        x 2
        (metricRicci (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x) =
      TensorInner.FiberMetric.normSq0S (I := J) g (Phi x) 2
        (metricRicci (I := J) g (Phi x)) := by
  classical
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x
  exact normSq0S_pullbackCross_eval_of_orthonormal
    (I := I) (J := J) g Phi x 2 basis hON
    (metricRicci (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x)
    (metricRicci (I := J) g (Phi x))
    (metricRicci_cross (I := I) (J := J) g Phi x)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem metricRm04At_cross
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (x : M)
    (slots : Fin 4 → TangentSpace I x) :
    metricRm04At (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x slots =
      metricRm04At (I := J) g (Phi x)
        (fun q : Fin 4 => mfderiv I J (Phi : M → N) x (slots q)) := by
  have hleft : vec4 (slots 0) (slots 1) (slots 2) (slots 3) = slots := by
    funext i
    fin_cases i <;> rfl
  have hright : vec4
      (mfderiv I J (Phi : M → N) x (slots 0))
      (mfderiv I J (Phi : M → N) x (slots 1))
      (mfderiv I J (Phi : M → N) x (slots 2))
      (mfderiv I J (Phi : M → N) x (slots 3)) =
      (fun q : Fin 4 => mfderiv I J (Phi : M → N) x (slots q)) := by
    funext i
    fin_cases i <;> rfl
  simpa only [metricRm04StandardAt_apply, hleft, hright] using
    metricRm04Standard_pullbackCross g Phi x (slots 0) (slots 1) (slots 2) (slots 3)

theorem metricRm04_cross
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (x : M)
    (slots : Fin 4 → TangentSpace I x) :
    metricRm04 (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x slots =
      metricRm04 (I := J) g (Phi x)
        (fun q : Fin 4 => mfderiv I J (Phi : M → N) x (slots q)) := by
  simpa only [metricRm04_apply] using metricRm04At_cross g Phi x slots

theorem riemannNormSq_cross
    [SigmaCompactSpace M] [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (x : M) :
    TensorInner.FiberMetric.normSq0S (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x 4
        (metricRm04At (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x) =
      TensorInner.FiberMetric.normSq0S (I := J) g (Phi x) 4 (metricRm04At (I := J) g (Phi x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x
  exact normSq0S_pullbackCross_eval_of_orthonormal
    g Phi x 4 basis hON _ _ (metricRm04At_cross g Phi x)

end

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
theorem metricDerivNorm_pullbackCross
    [SigmaCompactSpace M] [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold J 1 N] [IsManifold J 2 N]
    [IsManifold J ((∞ : WithTop ℕ∞) + 1) N]
    (gk gInf gRef : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (a : Nat) (x : M) :
    metricDerivNorm (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gk Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gInf Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) x =
      metricDerivNorm (I := J) a gk gInf gRef (Phi x) := by
  classical
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) x
  unfold metricDerivNorm
  rw [normSq0S_pullbackCross_eval_of_orthonormal (I := I) (J := J)
    (g := gRef) (Phi := Phi) (x := x) (s := a + 2)
    (basis := basis) hON
    (Tpb := metricDiffCovDerivAt (I := I) a
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gk Phi)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gInf Phi)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) gRef Phi) x)
    (T := metricDiffCovDerivAt (I := J) a gk gInf gRef (Phi x)) ?_]
  intro slots
  exact metricDiffCovDerivAt_pullbackCross
    (I := I) (J := J) gk gInf gRef Phi a x slots

section Local

open Set TopologicalSpace

variable [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [FiniteDimensional ℝ F] [CompleteSpace F] [NeZero (Module.finrank ℝ F)]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [SigmaCompactSpace M]
  [T2Space N] [SigmaCompactSpace N] in
abbrev partialImage (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) : Opens N :=
  ⟨(Φ : M → N) '' (U : Set M), DifferentialGeometry.image_opens_isOpen Φ hU⟩

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
def localPullbackMetric (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) (W : Opens N) (hW : (Φ : M → N) '' (U : Set M) ⊆ W)
    (g : SmoothRiemannianMetric J W) : SmoothRiemannianMetric I U :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
    (g.restrictOpenOfSubset (I := J) (V := partialImage Φ U hU) hW)
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [CompleteSpace F] [NeZero (Module.finrank ℝ F)] [SigmaCompactSpace N] in
theorem localPullbackMetric_inner
    (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) (W : Opens N) (hW : (Φ : M → N) '' (U : Set M) ⊆ W)
    (g : SmoothRiemannianMetric J W) (x : U) (v w : TangentSpace I x) :
    (localPullbackMetric Φ U hU W hW g).inner x v w =
      g.inner ⟨Φ x, hW ⟨x, x.2, rfl⟩⟩
        (mfderiv I J (Φ : M → N) (x : M) v) (mfderiv I J (Φ : M → N) (x : M) w) := by
  have hd (a : TangentSpace I x) :
      mfderiv I J (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU) x a =
        mfderiv I J (Φ : M → N) (x : M) a :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hU x a
  have hpull := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
    (g.restrictOpenOfSubset (I := J) (V := partialImage Φ U hU) hW)
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU) x v w
  have hrestrict := SmoothRiemannianMetric.restrictSubset_inner g hW
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU x)
    (mfderiv I J (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU) x v)
    (mfderiv I J (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU) x w)
  exact (hpull.trans hrestrict).trans (congrArg₂
    (fun V Z : F => g.inner ⟨Φ x, hW ⟨x, x.2, rfl⟩⟩ V Z) (hd v) (hd w))

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
theorem metricDerivNorm_localPullback
    (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) (W : Opens N) (hW : (Φ : M → N) '' (U : Set M) ⊆ W)
    (gk gInf gRef : SmoothRiemannianMetric J W) (a : ℕ) (x : U) :
    metricDerivNorm (I := I) a (localPullbackMetric Φ U hU W hW gk)
        (localPullbackMetric Φ U hU W hW gInf)
        (localPullbackMetric Φ U hU W hW gRef) x =
      metricDerivNorm (I := J) a gk gInf gRef ⟨Φ x, hW ⟨x, x.2, rfl⟩⟩ := by
  let V := partialImage Φ U hU
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen J W.isOpen)
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 2 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) U := by
    simpa using (inferInstance : IsManifold I ∞ U)
  let _ : IsManifold J 1 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J 2 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J ((∞ : WithTop ℕ∞) + 1) V := by
    simpa using (inferInstance : IsManifold J ∞ V)
  change metricDerivNorm (I := I) a
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gk.restrictOpenOfSubset (I := J) hW)
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU))
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gInf.restrictOpenOfSubset (I := J) hW)
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU))
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gRef.restrictOpenOfSubset (I := J) hW)
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU)) x = _
  rw [metricDerivNorm_pullbackCross]
  exact DerivativeNorm.Flat.metricDerivNorm_flat (I := J) (U := W) (V := V) hW
    gk gInf gRef a (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU x)

end Local

end


open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

section MetricRicciPullbackEval

variable {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
variable {H1 : Type*} [TopologicalSpace H1] {I1 : ModelWithCorners ℝ E1 H1}
variable {M1 : Type*} [TopologicalSpace M1] [ChartedSpace H1 M1] [IsManifold I1 ∞ M1]
variable {N1 : Type*} [TopologicalSpace N1] [ChartedSpace H1 N1] [IsManifold I1 ∞ N1]

theorem metricRicci_pullback_eval
    [T2Space M1] [BoundarylessManifold I1 M1]
    [T2Space N1] [BoundarylessManifold I1 N1]
    [IsManifold I1 1 M1]
    [IsManifold I1 1 N1]
    (g : SmoothRiemannianMetric I1 N1) (Φ : M1 ≃ₘ⟮I1, I1⟯ N1) (x : M1)
    (slots : Fin 2 → TangentSpace I1 x) :
    metricRicci (I := I1) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I1) g Φ) x slots
      = metricRicci (I := I1) g (Φ x)
          (fun q : Fin 2 => mfderiv I1 I1 (Φ : M1 → N1) x (slots q)) := by
  have hLHS : metricRicci (I := I1) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I1) g Φ) x
        (vec2 (slots 0) (slots 1))
      = ricciTensor (I := I1) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I1) g Φ) x (slots 0) (slots 1) := by
    rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  have hRHS : metricRicci (I := I1) g (Φ x)
        (vec2 (mfderiv I1 I1 (Φ : M1 → N1) x (slots 0)) (mfderiv I1 I1 (Φ : M1 → N1) x (slots 1)))
      = ricciTensor (I := I1) g (Φ x)
          (mfderiv I1 I1 (Φ : M1 → N1) x (slots 0)) (mfderiv I1 I1 (Φ : M1 → N1) x (slots 1)) := by
    rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  have hpb := Convergence.CovariantDerivative.ricciTensor_pullback (I := I1) g Φ x (slots 0) (slots 1)
  rw [show vec2 (slots 0) (slots 1) = slots from by funext i; fin_cases i <;> rfl] at hLHS
  rw [show vec2 (mfderiv I1 I1 (Φ : M1 → N1) x (slots 0)) (mfderiv I1 I1 (Φ : M1 → N1) x (slots 1))
        = (fun q : Fin 2 => mfderiv I1 I1 (Φ : M1 → N1) x (slots q)) from by
      funext i; fin_cases i <;> rfl] at hRHS
  rw [hLHS, hpb, ← hRHS]

end MetricRicciPullbackEval



end DifferentialGeometry.Geometry.Metric.Convergence.Naturality

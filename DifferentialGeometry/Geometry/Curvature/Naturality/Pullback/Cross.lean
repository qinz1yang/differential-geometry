module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross

@[expose] public section



noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Metric.TensorInner.Fiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [completeSpaceE : CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [NeZero (Module.finrank ℝ F)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private lemma infty_ne_zeroC : (∞ : WithTop ℕ∞) ≠ 0 := by
  decide

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    [CompleteSpace F] [NeZero (Module.finrank ℝ F)] [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem mfderiv_eq_cle_applyCross
    (Phi : M ≃ₘ⟮I, J⟯ N) (x : M) (v : TangentSpace I x) :
    Diffeomorph.mfderivToContinuousLinearEquiv Phi infty_ne_zeroC x v =
      mfderiv I J Phi x v := by
  have h :=
    Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Phi) (x := x) infty_ne_zeroC
  exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace J (Phi x) => f v) h

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    [CompleteSpace F] [NeZero (Module.finrank ℝ F)] [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem mpullback_symm_applyCross
    (Phi : M ≃ₘ⟮I, J⟯ N) (X : (p : M) -> TangentSpace I p) (x : M) :
    VectorField.mpullback J I (Phi.symm : N -> M) X (Phi x) =
      mfderiv I J (Phi : M -> N) x (X x) := by
  unfold VectorField.mpullback
  rw [Diffeomorph.symm_apply_apply Phi x]
  have hinv :
      (mfderiv J I (Phi.symm : N -> M) (Phi x)).inverse =
        mfderiv I J (Phi : M -> N) x := by
    apply ContinuousLinearMap.inverse_eq
    · have hPhi : MDifferentiableAt I J (Phi : M -> N) x :=
        Phi.mdifferentiable infty_ne_zeroC x
      have hPhiSymm : MDifferentiableAt J I (Phi.symm : N -> M) (Phi x) :=
        Phi.symm.mdifferentiable infty_ne_zeroC (Phi x)
      have hcomp : (Phi.symm : N -> M) ∘ (Phi : M -> N) = id := by
        funext y
        exact Phi.symm_apply_apply y
      have hchain := mfderiv_comp x hPhiSymm hPhi
      rw [hcomp, mfderiv_id] at hchain
      exact hchain.symm
    · have hPhiSymm : MDifferentiableAt J I (Phi.symm : N -> M) (Phi x) :=
        Phi.symm.mdifferentiable infty_ne_zeroC (Phi x)
      have hPhi : MDifferentiableAt I J (Phi : M -> N) (Phi.symm (Phi x)) := by
        rw [Phi.symm_apply_apply]
        exact Phi.mdifferentiable infty_ne_zeroC x
      have hcomp : (Phi : M -> N) ∘ (Phi.symm : N -> M) = id := by
        funext y
        exact Phi.apply_symm_apply y
      have hchain := mfderiv_comp (Phi x) hPhi hPhiSymm
      rw [hcomp, mfderiv_id] at hchain
      rw [Phi.symm_apply_apply] at hchain
      exact hchain.symm
  exact congrArg
    (fun f : TangentSpace I x →L[ℝ] TangentSpace J (Phi x) => f (X x)) hinv

abbrev pushFwdFieldCross
    (Phi : M ≃ₘ⟮I, J⟯ N) (X : (p : M) -> TangentSpace I p) :
    (q : N) -> TangentSpace J q :=
  VectorField.mpullback J I (Phi.symm : N -> M) X

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    [CompleteSpace F] [NeZero (Module.finrank ℝ F)] [IsManifold I ∞ M] [IsManifold J ∞ N] in
@[simp] private theorem pushFwdFieldCross_apply_at_image
    (Phi : M ≃ₘ⟮I, J⟯ N) (X : (p : M) -> TangentSpace I p) (x : M) :
    pushFwdFieldCross (I := I) (J := J) Phi X (Phi x) =
      mfderiv I J (Phi : M -> N) x (X x) :=
  mpullback_symm_applyCross (I := I) (J := J) Phi X x

noncomputable def pushFwdSectionCross
    [IsManifold I 1 M] [IsManifold J 1 N]
    (Phi : M ≃ₘ⟮I, J⟯ N)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    ContMDiffSection J F (∞ : WithTop ℕ∞) (TangentSpace J : N -> Type _) where
  toFun := pushFwdFieldCross (I := I) (J := J) Phi (fun p : M => X p)
  contMDiff_toFun := by
    refine ContMDiff.mpullback_vectorField
      (I := J) (I' := I) (f := (Phi.symm : N -> M))
      (V := fun p : M => X p) (m := ∞) (n := ∞)
      X.contMDiff Phi.symm.contMDiff ?_ ?_
    · intro q
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := Phi.symm) (x := q) infty_ne_zeroC]
      exact ContinuousLinearMap.isInvertible_equiv
    · simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    [NeZero (Module.finrank ℝ F)] [IsManifold I ∞ M] [IsManifold J ∞ N] in
@[simp] theorem pushFwdSectionCross_apply_at_image
    [IsManifold I 1 M] [IsManifold J 1 N]
    (Phi : M ≃ₘ⟮I, J⟯ N)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) (x : M) :
    pushFwdSectionCross (I := I) (J := J) Phi X (Phi x) =
      mfderiv I J (Phi : M -> N) x (X x) := by
  simp [pushFwdSectionCross]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    [NeZero (Module.finrank ℝ F)] in
theorem directionalDeriv_pullbackCross
    [T2Space M]
    [IsManifold I 1 M] [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (A P Q : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) (x : M) :
    mvfderiv (I := I) ((fun y : M =>
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi).inner y (P y) (Q y))) (x) (((fun p : M => A p)) (x)) =
      mvfderiv (I := J) ((fun q : N =>
          g.inner q (pushFwdSectionCross (I := I) (J := J) Phi P q)
            (pushFwdSectionCross (I := I) (J := J) Phi Q q))) ((Phi x)) (((fun q : N => pushFwdSectionCross (I := I) (J := J) Phi A q)) ((Phi x))) := by
  have hfun :
      (fun y : M =>
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi).inner y (P y) (Q y)) =
        fun y : M =>
          (fun q : N =>
            g.inner q (pushFwdSectionCross (I := I) (J := J) Phi P q)
              (pushFwdSectionCross (I := I) (J := J) Phi Q q)) (Phi y) := by
    funext y
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    simp only [pushFwdSectionCross_apply_at_image]
  rw [hfun]
  dsimp only
  rw [pushFwdSectionCross_apply_at_image]
  rw [mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv]
  have hG_diff :
      MDifferentiableAt J 𝓘(ℝ, ℝ)
        (fun q : N =>
          g.inner q (pushFwdSectionCross (I := I) (J := J) Phi P q)
            (pushFwdSectionCross (I := I) (J := J) Phi Q q)) (Phi x) :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt (I := J)
      (M := N) g
      (pushFwdSectionCross (I := I) (J := J) Phi P).contMDiff.contMDiffAt
      (pushFwdSectionCross (I := I) (J := J) Phi Q).contMDiff.contMDiffAt
      (by simp)).mdifferentiableAt (by simp)
  have hPhi_diff : MDifferentiableAt I J (Phi : M -> N) x :=
    Phi.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp :=
    mfderiv_comp_apply (I := I) (I' := J) (I'' := 𝓘(ℝ, ℝ))
      (g := fun q : N =>
        g.inner q (pushFwdSectionCross (I := I) (J := J) Phi P q)
          (pushFwdSectionCross (I := I) (J := J) Phi Q q))
      (f := (Phi : M -> N)) (x := x) hG_diff hPhi_diff (A x)
  simpa [Function.comp_def] using hcomp

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    [NeZero (Module.finrank ℝ F)] in
private theorem inner_bracket_pullback_pushFwdCross
    [T2Space M]
    [IsManifold I 1 M] [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (A P Q : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) (x : M) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi).inner x (A x)
        (VectorField.mlieBracket I (fun p : M => P p) (fun p : M => Q p) x) =
      g.inner (Phi x) (pushFwdSectionCross (I := I) (J := J) Phi A (Phi x))
        (VectorField.mlieBracket J
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi P q)
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Q q) (Phi x)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    exact IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have : IsManifold J (minSmoothness ℝ 2) N := by
    exact IsManifold.of_le (I := J) (M := N) (n := ∞)
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hbr :
      VectorField.mpullback J I (Phi.symm : N -> M)
          (VectorField.mlieBracket I (fun p : M => P p) (fun p : M => Q p))
          (Phi x) =
        VectorField.mlieBracket J
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi P q)
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Q q) (Phi x) := by
    have hbr' :=
      VectorField.mpullback_mlieBracket
        (I := J) (I' := I) (f := (Phi.symm : N -> M))
        (V := fun p : M => P p) (W := fun p : M => Q p) (x₀ := Phi x)
        (by simpa using P.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by simpa using Q.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        Phi.symm.contMDiff.contMDiffAt
        (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    simpa [pushFwdSectionCross, pushFwdFieldCross] using hbr'
  rw [← hbr]
  rw [mpullback_symm_applyCross]
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  rw [pushFwdSectionCross_apply_at_image]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
    [NeZero (Module.finrank ℝ F)] in
private theorem koszulScalar_pullback_pushFwdCross
    [T2Space M]
    [IsManifold I 1 M] [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (A B C : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) (x : M) :
    DifferentialGeometry.Geometry.Connection.koszulScalar (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
        (fun p : M => A p) (fun p : M => B p) (fun p : M => C p) x =
      DifferentialGeometry.Geometry.Connection.koszulScalar (I := J) g
        (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi A q)
        (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi B q)
        (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi C q) (Phi x) := by
  unfold DifferentialGeometry.Geometry.Connection.koszulScalar
  dsimp only
  rw [directionalDeriv_pullbackCross (I := I) (J := J) g Phi A B C x,
    directionalDeriv_pullbackCross (I := I) (J := J) g Phi B C A x,
    directionalDeriv_pullbackCross (I := I) (J := J) g Phi C A B x,
    inner_bracket_pullback_pushFwdCross (I := I) (J := J) g Phi A B C x,
    inner_bracket_pullback_pushFwdCross (I := I) (J := J) g Phi B C A x,
    inner_bracket_pullback_pushFwdCross (I := I) (J := J) g Phi C A B x]

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
omit completeSpaceE in
theorem metricCov_pullbackCross
    [T2Space M]
    [IsManifold I 1 M] [IsManifold J 1 N] (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) (x : M) (v : TangentSpace I x) :
    mfderiv I J (Phi : M -> N) x
        ((metricCov (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
          (fun p : M => Y p) x) v)
      =
      (metricCov (I := J) (M := N) g
        (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Y q) (Phi x))
        (mfderiv I J (Phi : M -> N) x v) := by
  apply tangentFlatLinear_injective (I := J) g (Phi x)
  ext u
  simp only [tangentFlatLinear_apply]
  set e := Diffeomorph.mfderivToContinuousLinearEquiv Phi infty_ne_zeroC x with he
  set w : TangentSpace I x := e.symm u with hw_def
  have hdw : mfderiv I J (Phi : M -> N) x w = u := by
    rw [← mfderiv_eq_cle_applyCross (I := I) (J := J) Phi x w, hw_def]
    exact e.apply_symm_apply u
  obtain ⟨Xv, hXv⟩ :=
    ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x v
  obtain ⟨Zw, hZw⟩ :=
    ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x w
  have hu : pushFwdSectionCross (I := I) (J := J) Phi Zw (Phi x) = u := by
    rw [pushFwdSectionCross_apply_at_image, hZw]; exact hdw
  have hv : pushFwdSectionCross (I := I) (J := J) Phi Xv (Phi x) = mfderiv I J (Phi : M -> N) x
    v := by
    rw [pushFwdSectionCross_apply_at_image, hXv]
  have hkoszul_h :
      g.inner (Phi x)
          (mfderiv I J (Phi : M -> N) x
            (metricCov (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
              (fun p : M => Y p) x v)) u
        = (1 / 2 : ℝ) *
            DifferentialGeometry.Geometry.Connection.koszulScalar (I := I)
              (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
              (fun p : M => Xv p) (fun p : M => Y p) (fun p : M => Zw p) x := by
    rw [← hdw, ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, ← hXv, ← hZw]
    exact
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_inner_eq_koszulScalar
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
      (fun p : M => Xv p) (fun p : M => Y p) (fun p : M => Zw p) x
      (Xv.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (Zw.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hkoszul_g :
      g.inner (Phi x)
          (metricCov (I := J) (M := N) g
            (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Y q) (Phi x)
            (mfderiv I J (Phi : M -> N) x v)) u
        = (1 / 2 : ℝ) *
            DifferentialGeometry.Geometry.Connection.koszulScalar (I := J) g
              (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Xv q)
              (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Y q)
              (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Zw q) (Phi x) := by
    rw [← hu, ← hv]
    exact
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_inner_eq_koszulScalar
      (I := J) g
      (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Xv q)
      (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Y q)
      (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Zw q) (Phi x)
      ((pushFwdSectionCross (I := I) (J := J) Phi Xv).contMDiff.contMDiffAt.mdifferentiableAt
        (by simp))
      ((pushFwdSectionCross (I := I) (J := J) Phi Y).contMDiff.contMDiffAt.mdifferentiableAt
        (by simp))
      ((pushFwdSectionCross (I := I) (J := J) Phi Zw).contMDiff.contMDiffAt.mdifferentiableAt
        (by simp))
  rw [hkoszul_h, hkoszul_g, koszulScalar_pullback_pushFwdCross (I := I) (J := J) g Phi Xv Y Zw x]

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
private theorem connectionRiemannCurvatureField_pullback_pushFwdCross
    [T2Space M]
    [IsManifold I 1 M] [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) (x : M) :
    mfderiv I J (Phi : M -> N) x
        (DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField
          (I := I)
          (metricCov (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi))
          (fun p : M => X p) (fun p : M => Y p) (fun p : M => Z p) x)
      =
      DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField
        (I := J) (metricCov (I := J) (M := N) g)
        (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi X q)
        (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Y q)
        (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Z q) (Phi x) := by
  let h : SmoothRiemannianMetric I M := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi
  let covh : CovariantDerivative I E (TangentSpace I : M -> Type _) :=
    metricCov (I := I) (M := M) h
  let covg : CovariantDerivative J F (TangentSpace J : N -> Type _) :=
    metricCov (I := J) (M := N) g
  let ZYh : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    ⟨fun p : M => (covh (fun q : M => Z q) p) (Y p),
      fun p
        => DifferentialGeometry.Geometry.Curvature.CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) covh (metricCov_smooth (I := I) (M := M) h) Y Z p⟩
  let ZXh : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    ⟨fun p : M => (covh (fun q : M => Z q) p) (X p),
      fun p
        => DifferentialGeometry.Geometry.Curvature.CovariantDerivative.cov_smooth_apply_contMDiffAt
        (I := I) covh (metricCov_smooth (I := I) (M := M) h) X Z p⟩
  have hZY :
      (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi ZYh q) =
        (fun q : N => (covg (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) q)
          (pushFwdSectionCross (I := I) (J := J) Phi Y q)) := by
    funext q
    obtain ⟨p, rfl⟩ := Phi.surjective q
    calc
      pushFwdSectionCross (I := I) (J := J) Phi ZYh (Phi p) =
          mfderiv I J (Phi : M -> N) p
            ((covh (fun q : M => Z q) p) (Y p)) := by
            rw [pushFwdSectionCross_apply_at_image]
            rfl
      _ =
          (metricCov (I := J) (M := N) g
            (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) (Phi p))
            (mfderiv I J (Phi : M -> N) p (Y p)) := by
            simpa [h, covh, covg] using
              metricCov_pullbackCross
                (I := I) (J := J) g Phi Z p (Y p)
      _ =
          (metricCov (I := J) (M := N) g
            (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) (Phi p))
            (pushFwdSectionCross (I := I) (J := J) Phi Y (Phi p)) := by
            rw [pushFwdSectionCross_apply_at_image]
  have hZX :
      (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi ZXh q) =
        (fun q : N => (covg (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) q)
          (pushFwdSectionCross (I := I) (J := J) Phi X q)) := by
    funext q
    obtain ⟨p, rfl⟩ := Phi.surjective q
    calc
      pushFwdSectionCross (I := I) (J := J) Phi ZXh (Phi p) =
          mfderiv I J (Phi : M -> N) p
            ((covh (fun q : M => Z q) p) (X p)) := by
            rw [pushFwdSectionCross_apply_at_image]
            rfl
      _ =
          (metricCov (I := J) (M := N) g
            (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) (Phi p))
            (mfderiv I J (Phi : M -> N) p (X p)) := by
            simpa [h, covh, covg] using
              metricCov_pullbackCross
                (I := I) (J := J) g Phi Z p (X p)
      _ =
          (metricCov (I := J) (M := N) g
            (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) (Phi p))
            (pushFwdSectionCross (I := I) (J := J) Phi X (Phi p)) := by
            rw [pushFwdSectionCross_apply_at_image]
  have hbr :
      mfderiv I J (Phi : M -> N) x
          (VectorField.mlieBracket I (fun p : M => X p) (fun p : M => Y p) x) =
        VectorField.mlieBracket J
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi X q)
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Y q) (Phi x) := by
    have : IsManifold I (minSmoothness ℝ 2) M := by
      exact IsManifold.of_le (I := I) (M := M) (n := ∞)
        (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have : IsManifold J (minSmoothness ℝ 2) N := by
      exact IsManifold.of_le (I := J) (M := N) (n := ∞)
        (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hbr' :=
      VectorField.mpullback_mlieBracket
        (I := J) (I' := I) (f := (Phi.symm : N -> M))
        (V := fun p : M => X p) (W := fun p : M => Y p)
        (x₀ := Phi x)
        (by
          simpa using
            X.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by
          simpa using
            Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        Phi.symm.contMDiff.contMDiffAt
        (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    simpa [pushFwdSectionCross, pushFwdFieldCross] using hbr'
  simp only [DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField]
  change
    mfderiv I J (Phi : M -> N) x
      ((covh (fun p : M => ZYh p) x) (X x) -
        (covh (fun p : M => ZXh p) x) (Y x) -
        (covh (fun p : M => Z p) x)
          (VectorField.mlieBracket I (fun p : M => X p) (fun p : M => Y p) x))
      =
      (covg (fun q : N =>
          (covg (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) q)
            (pushFwdSectionCross (I := I) (J := J) Phi Y q)) (Phi x))
        (pushFwdSectionCross (I := I) (J := J) Phi X (Phi x)) -
        (covg (fun q : N =>
          (covg (fun r : N => pushFwdSectionCross (I := I) (J := J) Phi Z r) q)
            (pushFwdSectionCross (I := I) (J := J) Phi X q)) (Phi x))
          (pushFwdSectionCross (I := I) (J := J) Phi Y (Phi x)) -
        (covg (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Z q) (Phi x))
          (VectorField.mlieBracket J
            (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi X q)
            (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Y q) (Phi x))
  rw [map_sub, map_sub]
  rw [metricCov_pullbackCross (I := I) (J := J) g Phi ZYh x (X x)]
  rw [metricCov_pullbackCross (I := I) (J := J) g Phi ZXh x (Y x)]
  rw [metricCov_pullbackCross
    (I := I) (J := J) g Phi Z x
    (VectorField.mlieBracket I (fun p : M => X p) (fun p : M => Y p) x)]
  rw [hZY, hZX, hbr]
  simp [covg]

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)] in
theorem metricRm04Standard_pullbackCross
    [T2Space M] [T2Space N]
    [IsManifold I 1 M] [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt (I := I) (M := M)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) x X Y Z W =
      metricRm04StandardAt (I := J) (M := N) g (Phi x)
        (mfderiv I J (Phi : M -> N) x X)
        (mfderiv I J (Phi : M -> N) x Y)
        (mfderiv I J (Phi : M -> N) x Z)
        (mfderiv I J (Phi : M -> N) x W) := by
  obtain ⟨Xs, hXs⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ys, hYs⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  obtain ⟨Zs, hZs⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Z
  obtain ⟨Ws, hWs⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x W
  rw [metricRm04StandardAt_apply, metricRm04StandardAt_apply]
  unfold metricRm04At
  have hleft :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_smooth
      (I := I)
      (g := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
      (cov := metricCov (I := I) (M := M)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi))
      (hcov := metricCov_smooth (I := I) (M := M)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi))
      Xs Ys Zs Ws x
  have hright :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_smooth
      (I := J)
      (g := g)
      (cov := metricCov (I := J) (M := N) g)
      (hcov := metricCov_smooth (I := J) (M := N) g)
      (pushFwdSectionCross (I := I) (J := J) Phi Xs)
      (pushFwdSectionCross (I := I) (J := J) Phi Ys)
      (pushFwdSectionCross (I := I) (J := J) Phi Zs)
      (pushFwdSectionCross (I := I) (J := J) Phi Ws) (Phi x)
  rw [show DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
        (metricCov (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi))
        (metricCov_smooth (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi))
        x (vec4 X Y Z W) =
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi).inner x W
        (DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField
          (I := I)
          (metricCov (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi))
          (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p) x) by
        simpa [hXs, hYs, hZs, hWs] using hleft]
  rw [show DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
        g (metricCov (I := J) (M := N) g)
        (metricCov_smooth (I := J) (M := N) g)
        (Phi x)
        (vec4 (mfderiv I J (Phi : M -> N) x X)
          (mfderiv I J (Phi : M -> N) x Y)
          (mfderiv I J (Phi : M -> N) x Z)
          (mfderiv I J (Phi : M -> N) x W)) =
      g.inner (Phi x) (mfderiv I J (Phi : M -> N) x W)
        (DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField
          (I := J) (metricCov (I := J) (M := N) g)
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Xs q)
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Ys q)
          (fun q : N => pushFwdSectionCross (I := I) (J := J) Phi Zs q) (Phi x)) by
        simpa [hXs, hYs, hZs, hWs] using hright]
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  rw [connectionRiemannCurvatureField_pullback_pushFwdCross
    (I := I) (J := J) g Phi Xs Ys Zs x]

end DifferentialGeometry.Geometry.Curvature

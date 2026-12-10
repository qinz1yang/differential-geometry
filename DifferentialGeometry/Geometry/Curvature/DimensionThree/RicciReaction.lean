module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorSpectrum
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {x : M}

noncomputable def ricciReactionDefectAt
    (g : SmoothRiemannianMetric I M) (x : M) : Real :=
  let Ric := metricRicci (I := I) (M := M) g
  normSq0S (I := I) g x 2 (Ric x) ^ 2 -
    metricScalarAt (I := I) g x *
      inner0S (I := I) g x 2
        (curvatureRicciContractionAt (I := I) (M := M) g x) (Ric x)

omit [I.Boundaryless] in
theorem metricRiemannFromRicci3DTraceDataAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) :
    RiemannFromRicci3DTraceDataAt (I := I) g
      (-(metricRicciAt (I := I) (M := M) g x))
      (-(metricScalarAt (I := I) (M := M) g x))
      (metricRm04At (I := I) (M := M) g x) basis := by
  let K := metricCurvatureSections (I := I) (M := M) g
  have hLower :
      Rm04LowersRm13At (I := I) g x
        (metricRm13At (I := I) (M := M) g x)
        (metricRm04At (I := I) (M := M) g x) := by
    exact rm04LowersRm13At_of_realizes
      (I := I) g
      (leviCivitaConnection (I := I) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.rm13Realizes K.rm04Realizes x
  have hcurv :
      AlgebraicCurvatureSymmetries3
        (standardRmCompAt (I := I) basis
          (metricRm04At (I := I) (M := M) g x)) :=
    algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
      (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes basis
  have hRicFirst :
      RicciRealizesRm04FirstTraceAt (I := I)
        (metricRicciAt (I := I) (M := M) g x)
        (metricRm04At (I := I) (M := M) g x) delta3 basis := by
    have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
      orthonormal_invBasis3 (I := I) g basis horth
    exact ricciFirstTraceAt_of_rm13 (I := I) g basis delta3 hinv
      (metricRicciAt (I := I) (M := M) g x)
      (metricRm13At (I := I) (M := M) g x)
      (metricRm04At (I := I) (M := M) g x)
      (metricRicciAt_eq_trace (I := I) (M := M) g x) hLower
  have hScalarTrace :
      ScalarRealizesRicciTraceAt (I := I)
        (metricScalarAt (I := I) (M := M) g x)
        (metricRicciAt (I := I) (M := M) g x) delta3 basis := by
    have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
      orthonormal_invBasis3 (I := I) g basis horth
    unfold ScalarRealizesRicciTraceAt
    rw [metricScalarAt_def]
    exact metricTracePair0SAt_eq_sum_basis (I := I) g basis delta3 hinv
      (metricRicciAt (I := I) (M := M) g x)
  exact traceDataOfFirst (I := I) horth hcurv hRicFirst hScalarTrace

omit [I.Boundaryless] in
theorem metricRm04StdAt_eq_ricci3
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt (I := I) (M := M) g x X Y Z W =
      -(metricRicciAt (I := I) (M := M) g x (vec2 X Z)) * g.inner x Y W +
        metricRicciAt (I := I) (M := M) g x (vec2 Y Z) * g.inner x X W +
        metricRicciAt (I := I) (M := M) g x (vec2 X W) * g.inner x Y Z -
        metricRicciAt (I := I) (M := M) g x (vec2 Y W) * g.inner x X Z +
        metricScalarAt (I := I) (M := M) g x / 2 *
          (g.inner x X Z * g.inner x Y W - g.inner x Y Z * g.inner x X W) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x hdim
  have htrace := metricRiemannFromRicci3DTraceDataAt
    (I := I) (M := M) g x basis horth
  have hformula := kn_gform (I := I) htrace X Y Z W
  rw [metricRm04StandardAt_apply]
  change metricRm04At (I := I) (M := M) g x (vec4 X Y Z W) = _
  rw [hformula]
  simp
  ring

private noncomputable def ricciReaction3 (l1 l2 l3 : Real) : Real :=
  l1 * l2 * (l1 + l2 - l3) +
    l1 * l3 * (l1 + l3 - l2) +
      l2 * l3 * (l2 + l3 - l1)

private theorem inner_curvatureRicciContraction_metricRicci_eq_ricciReaction3
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (l1 l2 l3 : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x) l1 l2 l3 basis) :
    inner0S (I := I) g x 2
        (curvatureRicciContractionAt (I := I) (M := M) g x)
        (metricRicciAt (I := I) (M := M) g x) =
      ricciReaction3 l1 l2 l3 := by
  classical
  let Ric := metricRicciAt (I := I) (M := M) g x
  let Rm := metricRm04At (I := I) (M := M) g x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
    orthonormal_invBasis3 (I := I) g basis horth
  have htrace := metricRiemannFromRicci3DTraceDataAt
    (I := I) (M := M) g x basis horth
  have hnegdiag :
      RicciDiagAt (I := I) (-Ric)
        (-(metricScalarAt (I := I) (M := M) g x))
        (-l1) (-l2) (-l3) basis := by
    rcases hdiag with ⟨hscalar, hric⟩
    constructor
    · unfold ricciEigenScalar3 at hscalar ⊢
      linarith
    · intro i j
      change -(ricciCompAt (I := I) basis Ric i j) =
        ricciDiag3 (-l1) (-l2) (-l3) i j
      rw [hric i j]
      fin_cases i <;> fin_cases j <;> simp [ricciDiag3]
  have hRm : forall i j k l : Fin 3,
      rm04CompAt (I := I) basis Rm i j k l =
        standardRmDiag3 (-l1) (-l2) (-l3) i j k l := by
    simpa [standardRmCompAt_apply] using
      standardRmComp_eq_diag (I := I) htrace hnegdiag
  have hRmRaw (i j k l : Fin 3) :
      metricRm04At (I := I) (M := M) g x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)) =
        standardRmDiag3 (-l1) (-l2) (-l3) i j k l := by
    simpa [rm04CompAt_apply] using hRm i j k l
  have hRicRaw (i j : Fin 3) :
      metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)) =
        ricciDiag3 l1 l2 l3 i j := by
    simpa [ricciCompAt_apply] using hdiag.2 i j
  have hP : forall i j : Fin 3,
      curvatureRicciContractionAt (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)) =
        -(∑ k : Fin 3, ∑ l : Fin 3,
          standardRmDiag3 (-l1) (-l2) (-l3) i k j l *
            ricciDiag3 l1 l2 l3 k l) := by
    intro i j
    rw [curvatureRicciContractionAt_eq_neg_rm04RicciContractionAt
      (I := I) (M := M) g x basis horth i j]
    unfold rm04RicciContractionAt raised02CompAt
    simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric]
    simp_rw [hRmRaw]
    simp_rw [hRicRaw]
    simp [Fin.sum_univ_three]
  rw [inner0S_two_eq_coord (I := I) g x basis delta3 hinv]
  have hvec (i j : Fin 3) :
      (fun a : Fin 2 => if a = 0 then basis i else basis j) =
        vec2 (I := I) (basis i) (basis j) := by
    funext a
    fin_cases a <;> simp [vec2]
  simp_rw [hvec]
  simp_rw [hP]
  simp_rw [hRicRaw]
  unfold ricciReaction3 standardRmDiag3 ricciDiag3 ricciEigenScalar3 delta3
  simp [Fin.sum_univ_three]
  ring

omit [I.Boundaryless] [T2Space M] in
theorem normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (l1 l2 l3 : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x) l1 l2 l3 basis) :
    normSq0S (I := I) g x 2
        (metricRicciAt (I := I) (M := M) g x) =
      ricciEigenNormSq3 l1 l2 l3 := by
  classical
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
    orthonormal_invBasis3 (I := I) g basis horth
  rw [normSq0S_two_eq_coord (I := I) g x basis delta3 hinv]
  have hvec (i j : Fin 3) :
      (fun a : Fin 2 => if a = 0 then basis i else basis j) =
        vec2 (I := I) (basis i) (basis j) := by
    funext a
    fin_cases a <;> simp [vec2]
  simp_rw [hvec]
  have hcomp (i j : Fin 3) :
      metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)) =
        ricciDiag3 l1 l2 l3 i j := by
    simpa [ricciCompAt_apply] using hdiag.2 i j
  simp_rw [hcomp]
  unfold ricciEigenNormSq3 ricciDiag3 delta3
  simp [Fin.sum_univ_three]
  ring

theorem ricciReactionDefectAt_eq_curvatureReactionPolynomial3
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (lambda mu nu : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x)
      ((mu + nu) / 2) ((lambda + nu) / 2) ((lambda + mu) / 2) basis) :
    ricciReactionDefectAt (I := I) g x =
      curvatureReactionPolynomial3 lambda mu nu := by
  let l1 := (mu + nu) / 2
  let l2 := (lambda + nu) / 2
  let l3 := (lambda + mu) / 2
  have hnorm := normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag
    (I := I) (M := M) g x basis horth l1 l2 l3 hdiag
  have hinner := inner_curvatureRicciContraction_metricRicci_eq_ricciReaction3
    (I := I) (M := M) g x basis horth l1 l2 l3 hdiag
  unfold ricciReactionDefectAt
  simp only [metricRicci_apply]
  rw [hnorm, hinner, hdiag.1]
  unfold curvatureReactionPolynomial3 ricciReaction3 ricciEigenScalar3
  dsimp [l1, l2, l3]
  ring

theorem ricciReactionDefectAt_nonneg_of_curvature_eigenframe
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (lambda mu nu : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x)
      ((mu + nu) / 2) ((lambda + nu) / 2) ((lambda + mu) / 2) basis) :
    0 ≤ ricciReactionDefectAt (I := I) g x := by
  rw [ricciReactionDefectAt_eq_curvatureReactionPolynomial3
    (I := I) (M := M) g x basis horth lambda mu nu hdiag]
  exact curvatureReactionPolynomial3_nonneg lambda mu nu

theorem ricciReactionDefectAt_eq_zero_iff_of_curvature_eigenframe
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (lambda mu nu : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x)
      ((mu + nu) / 2) ((lambda + nu) / 2) ((lambda + mu) / 2) basis)
    (hlambda : 0 < lambda) (hnu : 0 < nu) :
    ricciReactionDefectAt (I := I) g x = 0 ↔
      lambda = mu ∧ mu = nu := by
  rw [ricciReactionDefectAt_eq_curvatureReactionPolynomial3
    (I := I) (M := M) g x basis horth lambda mu nu hdiag]
  exact curvatureReactionPolynomial3_eq_zero_iff lambda mu nu hlambda hnu

omit [FiniteDimensional Real E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem linearIndependent_vec2_basis
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (i j : Fin 3) (hij : i ≠ j) :
    LinearIndependent Real (vec2 (I := I) (basis i) (basis j)) := by
  let e : Fin 2 → Fin 3 := fun q => if q = 0 then i else j
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have h := basis.linearIndependent.comp e he
  have heq : basis ∘ e = vec2 (I := I) (basis i) (basis j) := by
    funext q
    fin_cases q <;> simp [e, vec2]
  rw [heq] at h
  exact h

omit [I.Boundaryless] in
theorem curvature_eigenvalues_pos_of_sectional_pos
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (lambda mu nu : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x)
      ((mu + nu) / 2) ((lambda + nu) / 2) ((lambda + mu) / 2) basis)
    (hsec : ∀ (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    0 < lambda ∧ 0 < mu ∧ 0 < nu := by
  let Ric := metricRicciAt (I := I) (M := M) g x
  let Rm := metricRm04At (I := I) (M := M) g x
  have htrace := metricRiemannFromRicci3DTraceDataAt
    (I := I) (M := M) g x basis horth
  have hnegdiag :
      RicciDiagAt (I := I) (-Ric)
        (-(metricScalarAt (I := I) (M := M) g x))
        (-((mu + nu) / 2)) (-((lambda + nu) / 2)) (-((lambda + mu) / 2)) basis := by
    rcases hdiag with ⟨hscalar, hric⟩
    constructor
    · unfold ricciEigenScalar3 at hscalar ⊢
      linarith
    · intro i j
      change -(ricciCompAt (I := I) basis Ric i j) =
        ricciDiag3 (-((mu + nu) / 2)) (-((lambda + nu) / 2))
          (-((lambda + mu) / 2)) i j
      rw [hric i j]
      fin_cases i <;> fin_cases j <;> simp [ricciDiag3]
  have hcomp := standardRmComp_eq_diag (I := I) htrace hnegdiag
  have h01 :
      metricRm04StandardAt (I := I) (M := M) g x
          (basis 0) (basis 1) (basis 1) (basis 0) = nu / 2 := by
    change standardRmCompAt (I := I) basis Rm 0 1 1 0 = nu / 2
    rw [hcomp]
    simp [standardRmDiag3, ricciDiag3, ricciEigenScalar3, delta3]
    ring
  have h02 :
      metricRm04StandardAt (I := I) (M := M) g x
          (basis 0) (basis 2) (basis 2) (basis 0) = mu / 2 := by
    change standardRmCompAt (I := I) basis Rm 0 2 2 0 = mu / 2
    rw [hcomp]
    simp [standardRmDiag3, ricciDiag3, ricciEigenScalar3, delta3]
    ring
  have h12 :
      metricRm04StandardAt (I := I) (M := M) g x
          (basis 1) (basis 2) (basis 2) (basis 1) = lambda / 2 := by
    change standardRmCompAt (I := I) basis Rm 1 2 2 1 = lambda / 2
    rw [hcomp]
    simp [standardRmDiag3, ricciDiag3, ricciEigenScalar3, delta3]
    ring
  have hnu := hsec (basis 0) (basis 1)
    (linearIndependent_vec2_basis (I := I) basis 0 1 (by decide))
  have hmu := hsec (basis 0) (basis 2)
    (linearIndependent_vec2_basis (I := I) basis 0 2 (by decide))
  have hlambda := hsec (basis 1) (basis 2)
    (linearIndependent_vec2_basis (I := I) basis 1 2 (by decide))
  rw [h01] at hnu
  rw [h02] at hmu
  rw [h12] at hlambda
  exact ⟨by linarith, by linarith, by linarith⟩

omit [I.Boundaryless] in
theorem exists_orthonormal_curvature_eigenframe
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3) :
    ∃ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
      ∃ lambda mu nu : Real,
        OrthonormalBasisAt (I := I) g x basis ∧
          RicciDiagAt (I := I)
            (metricRicciAt (I := I) (M := M) g x)
            (metricScalarAt (I := I) (M := M) g x)
            ((mu + nu) / 2) ((lambda + nu) / 2) ((lambda + mu) / 2) basis := by
  classical
  have hsymm :
      RicciSymAt (I := I) (metricRicciAt (I := I) (M := M) g x) := by
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x hdim
    have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
      orthonormal_invBasis3 (I := I) g basis horth
    have hcomp : ∀ i j : Fin 3,
        metricRicciAt (I := I) (M := M) g x
            (fun q : Fin 2 => if q = 0 then basis i else basis j) =
          metricRicciAt (I := I) (M := M) g x
            (fun q : Fin 2 => if q = 0 then basis j else basis i) := by
      intro i j
      exact metricRicciSymm (I := I) (M := M) g basis delta3 hinv i j
    exact
      DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_two_symm_of_coordFrame
        (I := I) basis (metricRicciAt (I := I) (M := M) g x) hcomp
  obtain ⟨basis, l1, l2, l3, horth, hdiag⟩ :=
    ricciEigen3 (I := I) g
      (metricRicciAt (I := I) (M := M) g x) hdim hsymm
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
    orthonormal_invBasis3 (I := I) g basis horth
  have hcomp (i j : Fin 3) :
      metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)) =
        ricciDiag3 l1 l2 l3 i j := by
    simpa [ricciCompAt_apply] using hdiag.2 i j
  have hscalar :
      metricScalarAt (I := I) (M := M) g x =
        ricciEigenScalar3 l1 l2 l3 := by
    rw [metricScalarAt_def,
      metricTracePair0SAt_eq_sum_basis (I := I) g basis delta3 hinv]
    simp_rw [hcomp]
    unfold ricciEigenScalar3 ricciDiag3 delta3
    simp [Fin.sum_univ_three]
  let lambda := l2 + l3 - l1
  let mu := l1 + l3 - l2
  let nu := l1 + l2 - l3
  have hl1 : (mu + nu) / 2 = l1 := by
    dsimp [mu, nu]
    ring
  have hl2 : (lambda + nu) / 2 = l2 := by
    dsimp [lambda, nu]
    ring
  have hl3 : (lambda + mu) / 2 = l3 := by
    dsimp [lambda, mu]
    ring
  refine ⟨basis, lambda, mu, nu, horth, ?_⟩
  rw [hl1, hl2, hl3]
  exact ⟨hscalar, hdiag.2⟩

theorem ricciReactionDefectAt_nonneg_of_finrank_eq_three
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3) :
    0 ≤ ricciReactionDefectAt (I := I) g x := by
  obtain ⟨basis, lambda, mu, nu, horth, hdiag⟩ :=
    exists_orthonormal_curvature_eigenframe (I := I) (M := M) g x hdim
  exact ricciReactionDefectAt_nonneg_of_curvature_eigenframe
    (I := I) (M := M) g x basis horth lambda mu nu hdiag

omit [I.Boundaryless] in
theorem metricScalarAt_pos_of_sectional_pos_of_finrank_eq_three
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hsec : ∀ (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    0 < metricScalarAt (I := I) (M := M) g x := by
  obtain ⟨basis, lambda, mu, nu, horth, hdiag⟩ :=
    exists_orthonormal_curvature_eigenframe (I := I) (M := M) g x hdim
  obtain ⟨hlambda, hmu, hnu⟩ :=
    curvature_eigenvalues_pos_of_sectional_pos
      (I := I) (M := M) g x basis horth lambda mu nu hdiag hsec
  have hscalar := hdiag.1
  unfold ricciEigenScalar3 at hscalar
  nlinarith

theorem metricRicciAt_eq_scalar_div_three_of_ricciReactionDefectAt_eq_zero_of_sectional_pos
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hzero : ricciReactionDefectAt (I := I) g x = 0)
    (hsec : ∀ (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    ∀ v w : TangentSpace I x,
      metricRicciAt (I := I) (M := M) g x (vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g x / 3) * g.inner x v w := by
  obtain ⟨basis, lambda, mu, nu, horth, hdiag⟩ :=
    exists_orthonormal_curvature_eigenframe (I := I) (M := M) g x hdim
  obtain ⟨hlambda, _hmu, hnu⟩ :=
    curvature_eigenvalues_pos_of_sectional_pos
      (I := I) (M := M) g x basis horth lambda mu nu hdiag hsec
  obtain ⟨hlambda_mu, hmu_nu⟩ :=
    (ricciReactionDefectAt_eq_zero_iff_of_curvature_eigenframe
      (I := I) (M := M) g x basis horth lambda mu nu hdiag hlambda hnu).mp hzero
  subst mu
  subst nu
  have htensor :
      metricRicciAt (I := I) (M := M) g x =
        (metricScalarAt (I := I) (M := M) g x / 3) •
          metricTensor0S (I := I) g x := by
    apply TensorField.Coordinates.ext0S_basis (I := I) basis
    intro slots
    simp only [TensorField.Coordinates.component0S_apply, TensorField.Tensor0SSpace.smul_apply, metricTensor0S_apply]
    have hslots :
        (fun a : Fin 2 => basis (slots a)) =
          vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
      funext a
      fin_cases a <;> rfl
    rw [hslots]
    simp only [smul_eq_mul]
    have hric := hdiag.2 (slots 0) (slots 1)
    rw [ricciCompAt_apply] at hric
    rw [hric, horth]
    have hscalar := hdiag.1
    unfold ricciEigenScalar3 at hscalar
    generalize hi : slots 0 = i
    generalize hj : slots 1 = j
    fin_cases i <;> fin_cases j <;>
      simp [ricciDiag3, delta3] at hscalar ⊢ <;> nlinarith
  intro v w
  have happly := congrArg
    (fun A : Tensor02At (I := I) (M := M) x => A (vec2 (I := I) v w)) htensor
  simpa [TensorField.Tensor0SSpace.smul_apply, metricTensor0S_apply, vec2, smul_eq_mul] using happly

omit [I.Boundaryless] in
theorem metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hEin : ∀ v w : TangentSpace I x,
      metricRicciAt (I := I) (M := M) g x (vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g x / 3) * g.inner x v w) :
    ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        (metricScalarAt (I := I) (M := M) g x / 6) *
          (g.inner x X X * g.inner x Y Y -
            g.inner x X Y * g.inner x X Y) := by
  obtain ⟨basis, _lambda, _mu, _nu, horth, _hdiag⟩ :=
    exists_orthonormal_curvature_eigenframe (I := I) (M := M) g x hdim
  let K := metricCurvatureSections (I := I) (M := M) g
  have hcurv :
      AlgebraicCurvatureSymmetries3
        (standardRmCompAt (I := I) basis
          (metricRm04At (I := I) (M := M) g x)) :=
    algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
      (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes basis
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta3 :=
    orthonormal_invBasis3 (I := I) g basis horth
  have hLower :
      Rm04LowersRm13At (I := I) g x
        (metricRm13At (I := I) (M := M) g x)
        (metricRm04At (I := I) (M := M) g x) := by
    exact rm04LowersRm13At_of_realizes
      (I := I) g
      (leviCivitaConnection (I := I) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.rm13Realizes K.rm04Realizes x
  have hRic :
      RicciRealizesRm04FirstTraceAt (I := I)
        (metricRicciAt (I := I) (M := M) g x)
        (metricRm04At (I := I) (M := M) g x) delta3 basis :=
    ricciFirstTraceAt_of_rm13 (I := I) g basis delta3 hinv
      (metricRicciAt (I := I) (M := M) g x)
      (metricRm13At (I := I) (M := M) g x)
      (metricRm04At (I := I) (M := M) g x)
      (metricRicciAt_eq_trace (I := I) (M := M) g x) hLower
  have hScalar :
      ScalarRealizesRicciTraceAt (I := I)
        (metricScalarAt (I := I) (M := M) g x)
        (metricRicciAt (I := I) (M := M) g x) delta3 basis := by
    unfold ScalarRealizesRicciTraceAt
    rw [metricScalarAt_def]
    exact metricTracePair0SAt_eq_sum_basis (I := I) g basis delta3 hinv
      (metricRicciAt (I := I) (M := M) g x)
  have hEinComp : ∀ i j : Fin 3,
      ricciCompAt (I := I) basis
          (metricRicciAt (I := I) (M := M) g x) i j =
        (metricScalarAt (I := I) (M := M) g x / 3) * delta3 i j := by
    intro i j
    rw [ricciCompAt_apply, hEin, horth]
  intro X Y
  exact rm04Standard_ein3_at (I := I) horth hcurv hRic hScalar hEinComp X Y

theorem _root_.DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction.ricciReactionDefectAt_eq_curvatureReactionSumSquares3
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (lambda mu nu : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x)
      ((mu + nu) / 2) ((lambda + nu) / 2) ((lambda + mu) / 2) basis) :
    ricciReactionDefectAt (I := I) g x =
      curvatureReactionSumSquares3 lambda mu nu := by
  rw [ricciReactionDefectAt_eq_curvatureReactionPolynomial3 (I := I) (M := M) g x basis horth
    lambda mu nu hdiag, curvatureReactionPolynomial3_eq_sum_squares]

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra
open scoped RealInnerProductSpace

private theorem trace_reaction_matrix (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (curvatureOperatorReaction3 A).trace = (A.trace ^ 2 + (A * A).trace) / 2 := by
  rw [curvatureOperatorReaction3, Matrix.trace_add, Matrix.adjugate_fin_three]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private theorem trace_normalized_reaction_matrix
    (R : Fin 3 → Fin 3 → ℝ) (hR : ∀ i j, R i j = R j i) :
    (curvatureOperatorReaction3
      (traceNormalizedCurvatureOperatorMatrix3 (curvatureOperatorMatrixOfRicci R))).trace =
        2 * normSq R := by
  rw [trace_reaction_matrix]
  simp [traceNormalizedCurvatureOperatorMatrix3, curvatureOperatorMatrixOfRicci,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    Analysis.LinearAlgebra.bivectorIndex3, rm, kd, sc, normSq, hR 1 0, hR 2 0, hR 2 1]
  ring

private theorem trace_reaction_curvature_matrix
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hR : AlgebraicCurvatureSymmetries3 R) :
    (curvatureOperatorReaction3 (fun i j =>
      2 * R (Analysis.LinearAlgebra.bivectorIndex3 i).1 (Analysis.LinearAlgebra.bivectorIndex3 i).2
        (Analysis.LinearAlgebra.bivectorIndex3 j).2 (Analysis.LinearAlgebra.bivectorIndex3 j).1)).trace =
      2 * normSq (standardRicci3 R) := by
  let Ric := fun i j => -standardRicci3 R i j
  have hRic : ∀ i j, Ric i j = Ric j i := by
    intro i j
    dsimp [Ric, standardRicci3]
    rw [hR.block_symm 0 j 0 i, hR.block_symm 1 j 1 i, hR.block_symm 2 j 2 i]
  have hrep : R = rm Ric := by
    funext a b c d
    rw [standardRiemannFromRicci3D_of_algebraic_curvature_symmetries hR]
    dsimp [standardRiemannFromRicciRhs3, rm, Ric, kd, delta3, sc, standardScalar3]
    ring
  have h := trace_normalized_reaction_matrix Ric hRic
  change (curvatureOperatorReaction3 (fun i j =>
    2 * rm Ric (Analysis.LinearAlgebra.bivectorIndex3 i).1 (Analysis.LinearAlgebra.bivectorIndex3 i).2
      (Analysis.LinearAlgebra.bivectorIndex3 j).2 (Analysis.LinearAlgebra.bivectorIndex3 j).1)).trace = _ at h
  rw [← hrep] at h
  simpa [Ric, normSq] using h

section Metric

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem trace_reaction_metric_matrix
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt g x basis) :
    (curvatureOperatorReaction3
      (traceNormalizedMetricCurvatureOperatorMatrixAt g x basis)).trace =
        2 * normSq0S g x 2 (metricRicciAt g x) := by
  let R := standardRmCompAt basis (metricRm04At g x)
  have htrace := metricRiemannFromRicci3DTraceDataAt g x basis horth
  have h := trace_reaction_curvature_matrix R htrace.curvature_symmetries
  change (curvatureOperatorReaction3
    (traceNormalizedMetricCurvatureOperatorMatrixAt g x basis)).trace = _ at h
  rw [h]
  congr 1
  have hinv := orthonormal_invBasis3 g basis horth
  rw [normSq0S_two_eq_coord g x basis delta3 hinv]
  have hric (i j : Fin 3) : standardRicci3 R i j =
      -metricRicciAt g x (fun a : Fin 2 => if a = 0 then basis i else basis j) := by
    simpa [ricciCompAt, slots2, apply_ite] using (htrace.ricci_trace i j).symm
  simp only [normSq, hric, neg_mul_neg, delta3]
  simp

theorem trace_curvatureOperatorReactionEndomorphism3_metricRm04At
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := metricRm04At g x
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      exact mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
      fun y => (targetNorm y).toSeminormedAddCommGroup
    letI : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
      fun y => Bundle.instInnerProductSpaceReal y
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace I x))
      (curvatureOperatorReactionEndomorphism3
        (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap) =
      2 * normSq0S g x 2 (metricRicciAt g x) := by
  intro T hT
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  have horth : OrthonormalBasisAt g x b.toBasis := by
    intro i j
    exact b.inner_eq_ite i j
  rw [LinearMap.trace_eq_matrix_trace ℝ (curvatureBivectorBasis b).toBasis,
    curvatureOperatorReactionEndomorphism3_traceNormalizedCurvatureEndomorphism_toMatrix]
  exact trace_reaction_metric_matrix g x b.toBasis horth

end Metric

end DifferentialGeometry.Geometry.Curvature.DimensionThree

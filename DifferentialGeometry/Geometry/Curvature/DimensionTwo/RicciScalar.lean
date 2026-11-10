module

public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Sectional
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric

@[expose] public section

attribute [local instance]
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative

set_option autoImplicit false

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private def metricPairing0312 : Equiv.Perm (Fin 4) where
  toFun i := ![0, 3, 1, 2] i
  invFun i := ![0, 2, 3, 1] i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def metricPairing0213 : Equiv.Perm (Fin 4) where
  toFun i := ![0, 2, 1, 3] i
  invFun i := ![0, 2, 1, 3] i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

omit [I.Boundaryless] [T2Space M] in
theorem exists_orthonormalBasis_of_finrank_two
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real E = 2) :
    ∃ basis : Module.Basis (Fin 2) Real (TangentSpace I x),
      ∀ i j : Fin 2,
        g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
  have hdimT : Module.finrank Real (TangentSpace I x) = 2 :=
    (show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl).trans hdim
  let D := (tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _
      D.toCore
  let _ : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob : OrthonormalBasis (Fin 2) Real (TangentSpace I x) :=
    (stdOrthonormalBasis Real (TangentSpace I x)).reindex (finCongr hdimT)
  let basis : Module.Basis (Fin 2) Real (TangentSpace I x) := ob.toBasis
  refine ⟨basis, ?_⟩
  intro i j
  have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
    MetricFiberData.toCore_inner D (ob i) (ob j)
  change D.inner (ob i) (ob j) = if i = j then 1 else 0
  rw [← hinner]
  exact ob.inner_eq_ite i j

omit [FiniteDimensional Real E] in
private theorem algebraicCurvForm_smul_second
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
    {R : V → V → V → V → Real} (hR : IsAlgCurvForm R)
    (c : Real) (x y z w : V) : R x (c • y) z w = c * R x y z w := by
  rw [hR.anti_first x (c • y), hR.smul_left c y x, hR.anti_first y x]
  ring

omit [FiniteDimensional Real E] in
private theorem algebraicCurvForm_smul_third
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
    {R : V → V → V → V → Real} (hR : IsAlgCurvForm R)
    (c : Real) (x y z w : V) : R x y (c • z) w = c * R x y z w := by
  rw [hR.pair_swap x y (c • z) w, hR.smul_left c z w x y, hR.pair_swap z w x y]

omit [FiniteDimensional Real E] in
private theorem algebraicCurvForm_smul_fourth
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
    {R : V → V → V → V → Real} (hR : IsAlgCurvForm R)
    (c : Real) (x y z w : V) : R x y z (c • w) = c * R x y z w := by
  rw [hR.anti_last x y z (c • w), algebraicCurvForm_smul_third hR c x y w z,
    hR.anti_last x y z w]
  ring

omit [FiniteDimensional Real E] in
private theorem curvatureWedge_isAlgCurvForm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V] :
    IsAlgCurvForm (fun x y z w : V =>
      ⟪x, w⟫ * ⟪y, z⟫ - ⟪x, z⟫ * ⟪y, w⟫) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y z w
    simp only [inner_add_left, add_mul]
    ring
  · intro a x y z w
    simp [inner_smul_left]
    ring
  · intro x y z w
    ring
  · intro x y z w
    ring
  · intro x y z w
    rw [real_inner_comm x z, real_inner_comm x y, real_inner_comm y z]
    ring

omit [FiniteDimensional Real E] in
private theorem curvature_diag_eq_wedge
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
    (R : V → V → V → V → Real)
    (hR : IsAlgCurvForm R) (b : OrthonormalBasis (Fin 2) Real V)
    (C : Real) (hC : C = R (b 0) (b 1) (b 1) (b 0)) :
    ∀ x y : V, R x y x y =
      C * (⟪x, y⟫ * ⟪y, x⟫ - ⟪x, x⟫ * ⟪y, y⟫) := by
  classical
  have hsm2 := fun c x y z w => algebraicCurvForm_smul_second hR c x y z w
  have hsm3 := fun c x y z w => algebraicCurvForm_smul_third hR c x y z w
  have hsm4 := fun c x y z w => algebraicCurvForm_smul_fourth hR c x y z w
  intro x y
  let e : V := b 0
  let U : V := b.repr x 1 • b 1
  let V' : V := b.repr y 1 • b 1
  have hx : x = b.repr x 0 • e + U := by
    rw [← b.sum_repr x, Fin.sum_univ_two]
    simp [e, U]
  have hy : y = b.repr y 0 • e + V' := by
    rw [← b.sum_repr y, Fin.sum_univ_two]
    simp [e, V']
  have hU : U = b.repr x 1 • b 1 := rfl
  have hV : V' = b.repr y 1 • b 1 := rfl
  have hUVU : R U V' U e = 0 := by
    rw [hU, hV]
    simp only [hR.smul_left, hsm2, hsm3]
    have hz : R (b 1) (b 1) (b 1) (b 0) = 0 := by
      have hh := hR.anti_first (b 1) (b 1) (b 1) (b 0)
      linarith
    rw [hz]
    ring
  have hUVV : R U V' V' e = 0 := by
    rw [hU, hV]
    simp only [hR.smul_left, hsm2, hsm3]
    have hz : R (b 1) (b 1) (b 1) (b 0) = 0 := by
      have hh := hR.anti_first (b 1) (b 1) (b 1) (b 0)
      linarith
    rw [hz]
    ring
  have hsec := hR.sectional_expansion e U V' (b.repr x 0) (b.repr y 0) hUVU hUVV
  rw [← hx, ← hy] at hsec
  have hbase : R e (b 1) (b 1) e = C := by
    change R (b 0) (b 1) (b 1) (b 0) = C
    exact hC.symm
  have hterm1 : R e V' V' e = (b.repr y 1) ^ 2 * C := by
    rw [hV]
    simp only [hsm2, hsm3]
    rw [hbase]
    ring
  have hterm2 : R e U V' e = b.repr x 1 * b.repr y 1 * C := by
    rw [hU, hV]
    simp only [hsm2, hsm3]
    rw [hbase]
    ring
  have hterm3 : R e U U e = (b.repr x 1) ^ 2 * C := by
    rw [hU]
    simp only [hsm2, hsm3]
    rw [hbase]
    ring
  have hterm4 : R U V' V' U = 0 := by
    rw [hU, hV]
    simp only [hR.smul_left, hsm2, hsm3, hsm4]
    have hz : R (b 1) (b 1) (b 1) (b 1) = 0 := by
      have hh := hR.anti_first (b 1) (b 1) (b 1) (b 1)
      linarith
    rw [hz]
    ring
  rw [hterm1, hterm2, hterm3, hterm4] at hsec
  have hxyy : R x y y x =
      C * ((b.repr x 0 * b.repr y 1 - b.repr y 0 * b.repr x 1) ^ 2) := by
    rw [hsec]
    ring
  have hinner (p q : V) : ⟪p, q⟫ =
      b.repr p 0 * b.repr q 0 + b.repr p 1 * b.repr q 1 := by
    rw [← b.sum_inner_mul_inner p q, Fin.sum_univ_two]
    rw [b.repr_apply_apply p 0, b.repr_apply_apply p 1,
      b.repr_apply_apply q 0, b.repr_apply_apply q 1]
    rw [real_inner_comm p (b 0), real_inner_comm p (b 1)]
  have hW : (⟪x, y⟫ * ⟪y, x⟫ - ⟪x, x⟫ * ⟪y, y⟫) =
      -((b.repr x 0 * b.repr y 1 - b.repr y 0 * b.repr x 1) ^ 2) := by
    rw [hinner x y, hinner y x, hinner x x, hinner y y]
    ring
  calc
    R x y x y = -R x y y x := by
      have hh := hR.anti_last x y x y
      linarith
    _ = -(C * ((b.repr x 0 * b.repr y 1 - b.repr y 0 * b.repr x 1) ^ 2)) := by rw [hxyy]
    _ = C * (⟪x, y⟫ * ⟪y, x⟫ - ⟪x, x⟫ * ⟪y, y⟫) := by rw [hW]; ring

theorem eq_scalar_div_two_formula_of_finrank_eq_two
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
    (h : Module.finrank Real V = 2) (R : V → V → V → V → Real)
    (hR : IsAlgCurvForm R) (S : Real) (b : OrthonormalBasis (Fin 2) Real V)
    (hS : S = ∑ i, ∑ j, R (b i) (b j) (b j) (b i)) :
    ∀ x y z w, R x y z w =
      (S / 2) * (⟪x, w⟫ * ⟪y, z⟫ - ⟪x, z⟫ * ⟪y, w⟫) := by
  classical
  have hdim : Module.finrank Real V = 2 := h
  let C : Real := R (b 0) (b 1) (b 1) (b 0)
  have hS2 : S = 2 * C := by
    rw [hS]
    simp only [Fin.sum_univ_two]
    have h00 : R (b 0) (b 0) (b 0) (b 0) = 0 := by
      have hh := hR.anti_first (b 0) (b 0) (b 0) (b 0)
      linarith
    have h11 : R (b 1) (b 1) (b 1) (b 1) = 0 := by
      have hh := hR.anti_first (b 1) (b 1) (b 1) (b 1)
      linarith
    have h10 : R (b 1) (b 0) (b 0) (b 1) = C := by
      rw [hR.pair_swap (b 1) (b 0) (b 0) (b 1)]
    rw [h00, h11, h10]
    ring
  have hdiag := curvature_diag_eq_wedge R hR b C rfl
  have hW := curvatureWedge_isAlgCurvForm (V := V)
  have hRc : IsAlgCurvForm (fun x y z w : V =>
      (S / 2) * (⟪x, w⟫ * ⟪y, z⟫ - ⟪x, z⟫ * ⟪y, w⟫)) := hW.smul (S / 2)
  have hC : S / 2 = C := by rw [hS2]; ring
  intro x y z w
  exact hR.ext hRc (fun x y => by rw [hdiag x y, hC]) x y z w

theorem metricRicciAt_eq_half_metricScalarAt_smul_metric_of_finrank_eq_two
    (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank Real E = 2) (x : M) :
    metricRicciAt (I := I) (M := M) g x =
      (metricScalarAt (I := I) (M := M) g x / 2) •
        metricTensor0S (I := I) g x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞))
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : IsManifold I 3 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞))
      (by decide : (3 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  classical
  obtain ⟨basis, horth⟩ := exists_orthonormalBasis_of_finrank_two
    (I := I) g x hdim
  let Rm := fun X Y Z W : TangentSpace I x =>
    metricRm04StandardAt (I := I) (M := M) g x X Y Z W
  let K : Real := Rm (basis 1) (basis 0) (basis 0) (basis 1)
  have hinput : ∀ X Y Z W : TangentSpace I x,
      Rm Y X Z W = -Rm X Y Z W := by
    intro X Y Z W
    simpa [Rm, metricRm04StandardAt_apply, metricRm04_apply] using
      (rm04InputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g)
        (metricCurvatureSections (I := I) (M := M) g).rm04Realizes X Y Z W)
  have houtput : ∀ X Y Z W : TangentSpace I x,
      Rm X Y Z W = -Rm X Y W Z := by
    intro X Y Z W
    simpa [Rm, metricRm04StandardAt_apply, metricRm04_apply] using
      (rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g)
        (metricCurvatureSections (I := I) (M := M) g).rm04Realizes X Y Z W)
  have hpair : ∀ X Y Z W : TangentSpace I x,
      Rm X Y Z W = Rm Z W X Y := by
    intro X Y Z W
    simpa [Rm, metricRm04StandardAt_apply, metricRm04_apply] using
      (rm04PairSymmAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g)
        (metricCurvatureSections (I := I) (M := M) g).rm04Realizes X Y Z W)
  have htrace (v w : TangentSpace I x) :
      ricciTensor (I := I) g x v w =
        Rm (basis 0) v w (basis 0) +
          Rm (basis 1) v w (basis 1) := by
    let B : Fin (Module.finrank Real E) → TangentSpace I x :=
      fun i => basis (Fin.cast hdim i)
    have hB : ∀ i j : Fin (Module.finrank Real E),
        g.inner x (B i) (B j) = if i = j then 1 else 0 := by
      intro i j
      rw [horth]
      simp only [Fin.cast_inj]
    rw [ricciTensor_eq_orthonormal_trace (I := I) g x v w B hB]
    simp only [LeviCivita_eq_leviCivitaConnection]
    have hsum :
        (∑ i : Fin (Module.finrank Real E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) v w) (B i)) =
        ∑ i : Fin 2,
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (basis i) v w) (basis i) := by
      exact Fintype.sum_equiv (finCongr hdim)
        (fun i => g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) v w) (B i))
        (fun i => g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (basis i) v w) (basis i))
        (fun _ => rfl)
    rw [hsum, Fin.sum_univ_two]
    congr 1
    · rw [g.symm]
      exact (DifferentialGeometry.eq_inner_riem
        (I := I) g x (basis 0) v w (basis 0)).symm
    · rw [g.symm]
      exact (DifferentialGeometry.eq_inner_riem
        (I := I) g x (basis 1) v w (basis 1)).symm
  have hRicK : metricRicciAt (I := I) (M := M) g x =
      K • metricTensor0S (I := I) g x := by
    apply ext0S_basis (I := I) basis
    intro slots
    simp only [component0S_apply]
    have hslots : (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
      funext a
      fin_cases a <;> rfl
    rw [hslots, DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      Tensor0SSpace.smul_apply, metricTensor0S_apply, htrace]
    generalize h0 : slots 0 = i
    generalize h1 : slots 1 = j
    fin_cases i <;> fin_cases j
    · change Rm (basis 0) (basis 0) (basis 0) (basis 0) +
          Rm (basis 1) (basis 0) (basis 0) (basis 1) =
        K * g.inner x (basis 0) (basis 0)
      rw [horth 0 0, ite_eq_left rfl]
      have hz := hinput (basis 0) (basis 0) (basis 0) (basis 0)
      have hzero : Rm (basis 0) (basis 0) (basis 0) (basis 0) = 0 := by
        linarith
      rw [hzero, zero_add]
      ring
    · change Rm (basis 0) (basis 0) (basis 1) (basis 0) +
          Rm (basis 1) (basis 0) (basis 1) (basis 1) =
        K * g.inner x (basis 0) (basis 1)
      rw [horth 0 1, ite_eq_right (by decide)]
      have hz0 := hinput (basis 0) (basis 0) (basis 1) (basis 0)
      have hz1 := houtput (basis 1) (basis 0) (basis 1) (basis 1)
      have hzero0 : Rm (basis 0) (basis 0) (basis 1) (basis 0) = 0 := by
        linarith
      have hzero1 : Rm (basis 1) (basis 0) (basis 1) (basis 1) = 0 := by
        linarith
      rw [hzero0, hzero1]
      ring
    · change Rm (basis 0) (basis 1) (basis 0) (basis 0) +
          Rm (basis 1) (basis 1) (basis 0) (basis 1) =
        K * g.inner x (basis 1) (basis 0)
      rw [horth 1 0, ite_eq_right (by decide)]
      have hz0 := houtput (basis 0) (basis 1) (basis 0) (basis 0)
      have hz1 := hinput (basis 1) (basis 1) (basis 0) (basis 1)
      have hzero0 : Rm (basis 0) (basis 1) (basis 0) (basis 0) = 0 := by
        linarith
      have hzero1 : Rm (basis 1) (basis 1) (basis 0) (basis 1) = 0 := by
        linarith
      rw [hzero0, hzero1]
      ring
    · change Rm (basis 0) (basis 1) (basis 1) (basis 0) +
          Rm (basis 1) (basis 1) (basis 1) (basis 1) =
        K * g.inner x (basis 1) (basis 1)
      rw [horth 1 1, ite_eq_left rfl]
      have hz := hinput (basis 1) (basis 1) (basis 1) (basis 1)
      have hzero : Rm (basis 1) (basis 1) (basis 1) (basis 1) = 0 := by
        linarith
      rw [hzero, add_zero]
      rw [hpair (basis 0) (basis 1) (basis 1) (basis 0)]
      ring
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin 2)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have htraceMetric :
      metricTracePair0SAt (I := I) g (metricTensor0S (I := I) g x) = 2 := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Fin 2)) hinv]
    simp [identityInvMetric, diagonalInvMetric, metricTensor0S_apply,
      DifferentialGeometry.Geometry.Curvature.vec2, horth]
  have hscalar : metricScalarAt (I := I) (M := M) g x = 2 * K := by
    rw [metricScalarAt_def, hRicK, metricTracePair0SAt_smul, htraceMetric]
    ring
  rw [hRicK, hscalar]
  congr 1
  ring

theorem ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two
    (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank Real E = 2) (x : M)
    (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w =
      metricScalarAt (I := I) (M := M) g x / 2 * g.inner x v w := by
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := I) g x v w,
    metricRicciAt_eq_half_metricScalarAt_smul_metric_of_finrank_eq_two
      (I := I) g hdim x, Tensor0SSpace.smul_apply, metricTensor0S_apply]
  rfl

theorem metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two
    (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank Real E = 2) (x : M)
    (v w z u : TangentSpace I x) :
    metricRm04StandardAt (I := I) (M := M) g x v w z u =
      metricScalarAt (I := I) (M := M) g x / 2 *
        (g.inner x v u * g.inner x w z -
          g.inner x v z * g.inner x w u) := by
  classical
  have hdimT : Module.finrank Real (TangentSpace I x) = 2 :=
    (show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl).trans hdim
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _
      D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  obtain ⟨basis, horth⟩ := exists_orthonormalBasis_of_finrank_two (I := I) g x hdim
  have hinner (a b : TangentSpace I x) : inner Real a b = g.inner x a b := by
    change D.inner a b = g.inner x a b
    exact TangentMetricData.inner_eq (tangentMetricData (I := I) g x) a b
  have horth' : Orthonormal Real basis := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner, horth i j]
  let ob : OrthonormalBasis (Fin 2) Real (TangentSpace I x) :=
    basis.toOrthonormalBasis horth'
  have hobi : ∀ i : Fin 2, ob i = basis i := by
    intro i
    change ob.toBasis i = basis i
    rw [Module.Basis.toBasis_toOrthonormalBasis basis horth']
  let R : TangentSpace I x → TangentSpace I x → TangentSpace I x →
      TangentSpace I x → Real :=
    fun X Y Z W => metricRm04StandardAt (I := I) (M := M) g x X Y Z W
  have hR : IsAlgCurvForm R := by
    change IsAlgCurvForm (tensor04StandardAt (I := I) (M := M)
      (metricRm04At (I := I) (M := M) g x))
    exact (mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) (x := x)
      (A := metricRm04At (I := I) (M := M) g x)).mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) g x)
  have htrace (j : Fin 2) :
      metricRicciAt (I := I) (M := M) g x (vec2 (I := I) (ob j) (ob j)) =
        ∑ i : Fin 2, R (ob i) (ob j) (ob j) (ob i) := by
    let B : Fin (Module.finrank Real E) → TangentSpace I x :=
      fun i => basis (Fin.cast hdim i)
    have hB : ∀ i j : Fin (Module.finrank Real E),
        g.inner x (B i) (B j) = if i = j then 1 else 0 := by
      intro i j
      rw [horth]
      simp only [Fin.cast_inj]
    rw [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := I) g x
      (ob j) (ob j)]
    rw [ricciTensor_eq_orthonormal_trace (I := I) g x (ob j) (ob j) B hB]
    simp only [LeviCivita_eq_leviCivitaConnection]
    have hsum :
        (∑ i : Fin (Module.finrank Real E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) (ob j) (ob j)) (B i)) =
        ∑ i : Fin 2,
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (basis i) (ob j) (ob j))
            (basis i) := by
      exact Fintype.sum_equiv (finCongr hdim)
        (fun i => g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i)
          (ob j) (ob j)) (B i))
        (fun i => g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (basis i)
          (ob j) (ob j)) (basis i))
        (fun _ => rfl)
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hobi i, hobi j]
    change g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (basis i) (basis j)
      (basis j)) (basis i) =
      metricRm04StandardAt (I := I) (M := M) g x (basis i) (basis j) (basis j) (basis i)
    rw [g.symm]
    exact (DifferentialGeometry.eq_inner_riem (I := I) g x (basis i) (basis j)
      (basis j) (basis i)).symm
  have hSdiag : metricScalarAt (I := I) (M := M) g x =
      ∑ j : Fin 2, metricRicciAt (I := I) (M := M) g x
        (vec2 (I := I) (ob j) (ob j)) := by
    have hinv : MetricInverseInBasis (I := I) g x basis
        (identityInvMetric (Idx := Fin 2)) :=
      metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
    rw [metricScalarAt_def, metricTracePair0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Fin 2)) hinv]
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro j _
    rw [hobi j]
  have hS : metricScalarAt (I := I) (M := M) g x =
      ∑ i : Fin 2, ∑ j : Fin 2, R (ob i) (ob j) (ob j) (ob i) := by
    rw [hSdiag]
    simp_rw [htrace]
    rw [Finset.sum_comm]
  have hmain := eq_scalar_div_two_formula_of_finrank_eq_two (V := TangentSpace I x)
    hdimT R hR (metricScalarAt (I := I) (M := M) g x) ob hS
  simpa [R, hinner] using hmain v w z u

theorem riemannOp_eq_scalar_div_two_of_finrank_eq_two
    (g : SmoothRiemannianMetric I M) (hn : Module.finrank Real E = 2)
    (x : M) (v w z : TangentSpace I x) :
    riemannOp (leviCivitaConnection g) x v w z =
      (metricScalarAt g x / 2) • (g.inner x w z • v - g.inner x v z • w) := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro u
  have hinner := DifferentialGeometry.eq_inner_riem g x v w z u
  simp only [LeviCivita_eq_leviCivitaConnection] at hinner
  rw [g.symm x (riemannOp (leviCivitaConnection g) x v w z) u,
    ← hinner,
    metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two g hn]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  ring

end DifferentialGeometry.Geometry.Curvature

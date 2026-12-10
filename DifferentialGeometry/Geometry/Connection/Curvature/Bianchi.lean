module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Scalar

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle Manifold Set FiberBundle NormedSpace
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_tangentConstAt_self_minTwo
    (x₀ : M) (v : TangentSpace I x₀) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : ℕ∞)
      (T% (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v) :
        (p : M) -> TangentSpace I p)) x₀ := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hx : x₀ ∈ e.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have : IsManifold I ((minSmoothness Real 2) + 1) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    norm_num
    exact (inferInstance : IsManifold I 3 M)
  have : IsManifold I (((2 : ℕ∞) : WithTop ℕ∞) + 1) M := by
    change IsManifold I (3 : WithTop ℕ∞) M
    exact (inferInstance : IsManifold I 3 M)
  have h_on :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (2 : ℕ∞)
        (T% (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v) :
          (p : M) -> TangentSpace I p)) e.baseSet := by
    simpa [e] using
      (TensorNabla.tangentConstInChart_contMDiffOn_baseSet
        (𝕜 := Real) (I := I) (M := M)
        (n := (2 : ℕ∞)) x₀
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v))
  exact (h_on x₀ hx).contMDiffAt (e.open_baseSet.mem_nhds hx)

theorem contMDiffAt_tangentConstAt_mlieBracket_self_one
    (x₀ : M) (v w : TangentSpace I x₀) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : ℕ∞)
      (T% (VectorField.mlieBracket I
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ w)))) x₀ := by
  have hv : ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : ℕ∞)
      (T% (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v) :
        (p : M) -> TangentSpace I p)) x₀ :=
    contMDiffAt_tangentConstAt_self_minTwo (I := I) x₀ v
  have hw : ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : ℕ∞)
      (T% (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ w) :
        (p : M) -> TangentSpace I p)) x₀ :=
    contMDiffAt_tangentConstAt_self_minTwo (I := I) x₀ w
  have : IsManifold I (minSmoothness Real 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : IsManifold I 2 M)
  have : IsManifold I (((2 : ℕ∞) : WithTop ℕ∞) + 1) M := by
    change IsManifold I (3 : WithTop ℕ∞) M
    exact (inferInstance : IsManifold I 3 M)
  exact
    ContMDiffAt.mlieBracket_vectorField (I := I) (m := (1 : ℕ∞))
      (n := (2 : ℕ∞)) hv hw (by
        rw [minSmoothness_of_isRCLikeNormedField]
        norm_num)

theorem mdifferentiableAt_tangentConstAt_mlieBracket_self
    (x₀ : M) (v w : TangentSpace I x₀) :
    MDiffAt (T% (VectorField.mlieBracket I
      (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ v))
      (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x₀ ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real x₀ w)))) x₀ :=
  (contMDiffAt_tangentConstAt_mlieBracket_self_one (I := I) x₀ v w).mdifferentiableAt
    (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)

theorem tangentConst_secondCovariantDerivative_eq_add_cov_mlieBracket_of_torsionFree
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (htf : DifferentialGeometry.Geometry.Connection.IsTorsionFree (I := I) cov)
    (x : M) (A B C : TangentSpace I x) :
    (cov (fun p : M =>
        (cov (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B)) p)
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A) p)) x)
      (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C) x) =
      (cov (fun p : M =>
          (cov (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A)) p)
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B) p)) x)
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C) x) +
        (cov (VectorField.mlieBracket I
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A))
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B))) x)
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C) x) := by
  let Ac : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A)
  let Bc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B)
  let Cc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C)
  let ABc : (p : M) -> TangentSpace I p := fun p => (cov Bc p) (Ac p)
  let BAc : (p : M) -> TangentSpace I p := fun p => (cov Ac p) (Bc p)
  let BrAB : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Ac Bc
  have hAB : MDiffAt (T% ABc) x := by
    have h := CovariantDerivative.tangentConst_cov_mdiffAt
      (𝕜 := Real) (I := I) cov hcov (x := x) (v := A) (w := B)
    change MDiffAt (T% ABc) x at h
    exact h
  have hBA : MDiffAt (T% BAc) x := by
    have h := CovariantDerivative.tangentConst_cov_mdiffAt
      (𝕜 := Real) (I := I) cov hcov (x := x) (v := B) (w := A)
    change MDiffAt (T% BAc) x at h
    exact h
  have hBr : MDiffAt (T% BrAB) x := by
    simpa [BrAB, Ac, Bc] using
      mdifferentiableAt_tangentConstAt_mlieBracket_self (I := I) x A B
  have hsum : MDiffAt (T% (BAc + BrAB)) x :=
    mdifferentiableAt_add_section hBA hBr
  have heq : ABc =ᶠ[𝓝 x] BAc + BrAB := by
    let e := trivializationAt E (TangentSpace I) x
    filter_upwards [e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x)] with p hp
    have hAp : MDiffAt (T% Ac) p := by
      simpa [Ac] using TensorNabla.mdifferentiableAt_tangentConstInChart_of_mem
        (𝕜 := Real) (I := I) (x₀ := x) (p := p)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A)
        (by simpa [e] using hp)
    have hBp : MDiffAt (T% Bc) p := by
      simpa [Bc] using TensorNabla.mdifferentiableAt_tangentConstInChart_of_mem
        (𝕜 := Real) (I := I) (x₀ := x) (p := p)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B)
        (by simpa [e] using hp)
    have hzero :=
      congrArg
        (fun T : TangentSpace I p →L[Real] TangentSpace I p →L[Real] TangentSpace I p =>
          T (Ac p) (Bc p))
        (htf p)
    change cov.torsion p (Ac p) (Bc p) = 0 at hzero
    rw [cov.torsion_apply hAp hBp] at hzero
    have ht :
        (cov Bc p) (Ac p) - (cov Ac p) (Bc p) =
          VectorField.mlieBracket I Ac Bc p := by
      exact sub_eq_zero.mp hzero
    dsimp [ABc, BAc, BrAB] at ht ⊢
    rw [← ht]
    abel
  have hcongr : cov ABc x = cov (BAc + BrAB) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hAB hsum (by simp) heq
  have happly :=
    congrArg (fun L : TangentSpace I x →L[Real] TangentSpace I x => L (Cc x)) hcongr
  rw [cov.isCovariantDerivativeOnUniv.add hBA hBr] at happly
  simpa [Ac, Bc, Cc, ABc, BAc, BrAB, Pi.add_apply] using happly

theorem tangentConst_torsion_bracket_eq_add
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (htf : DifferentialGeometry.Geometry.Connection.IsTorsionFree (I := I) cov)
    (x : M) (A B C : TangentSpace I x) :
    (cov (VectorField.mlieBracket I
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B))) x)
      (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C) x) =
      (cov (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C)) x)
        ((VectorField.mlieBracket I
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B))) x) +
        VectorField.mlieBracket I
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C))
          (VectorField.mlieBracket I
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A))
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B))) x := by
  let Ac : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x A)
  let Bc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x B)
  let Cc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C)
  let BrAB : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Ac Bc
  have hC : MDiffAt (T% Cc) x := by
    simpa [Cc] using TensorNabla.mdifferentiableAt_tangentConstInChart_of_mem
      (𝕜 := Real) (I := I) (x₀ := x) (p := x)
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x C)
      (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hBr : MDiffAt (T% BrAB) x := by
    simpa [BrAB, Ac, Bc] using
      mdifferentiableAt_tangentConstAt_mlieBracket_self (I := I) x A B
  have hzero :=
    congrArg
      (fun T : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x =>
        T (Cc x) (BrAB x))
      (htf x)
  change cov.torsion x (Cc x) (BrAB x) = 0 at hzero
  rw [cov.torsion_apply hC hBr] at hzero
  have ht :
      (cov BrAB x) (Cc x) - (cov Cc x) (BrAB x) =
        VectorField.mlieBracket I Cc BrAB x := by
    exact sub_eq_zero.mp hzero
  rw [← ht]
  abel

theorem tangentConst_mlieBracket_jacobi_cyclic
    (x : M) (X Y Z : TangentSpace I x) :
    let Xc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)
    let Yc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)
    let Zc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)
    let BrYZ : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Yc Zc
    let BrZX : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Zc Xc
    let BrXY : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Xc Yc
    VectorField.mlieBracket I Xc BrYZ x +
      VectorField.mlieBracket I Yc BrZX x +
        VectorField.mlieBracket I Zc BrXY x = 0 := by
  let Xc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)
  let Yc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)
  let Zc : (p : M) -> TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)
  let BrYZ : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Yc Zc
  let BrZX : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Zc Xc
  let BrXY : (p : M) -> TangentSpace I p := VectorField.mlieBracket I Xc Yc
  have : IsManifold I (minSmoothness Real 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : IsManifold I 3 M)
  have h0 :
      VectorField.mlieBracket I Xc BrYZ x =
        VectorField.mlieBracket I BrXY Zc x +
          VectorField.mlieBracket I Yc (VectorField.mlieBracket I Xc Zc) x := by
    simpa [Xc, Yc, Zc, BrYZ, BrXY] using
      (VectorField.leibniz_identity_mlieBracket_apply (I := I)
        (U := Xc) (V := Yc) (W := Zc) (x := x)
        (by
          simpa [Xc, minSmoothness_of_isRCLikeNormedField] using
            contMDiffAt_tangentConstAt_self_minTwo (I := I) x X)
        (by
          simpa [Yc, minSmoothness_of_isRCLikeNormedField] using
            contMDiffAt_tangentConstAt_self_minTwo (I := I) x Y)
        (by
          simpa [Zc, minSmoothness_of_isRCLikeNormedField] using
            contMDiffAt_tangentConstAt_self_minTwo (I := I) x Z))
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := BrXY) (W := Zc) (x := x)] at h0
  have hZX_mdiff : MDiffAt (T% BrZX) x := by
    simpa [BrZX, Zc, Xc] using
      mdifferentiableAt_tangentConstAt_mlieBracket_self (I := I) x Z X
  have hXZ : VectorField.mlieBracket I Xc Zc = (-1 : Real) • BrZX := by
    funext p
    simp [BrZX, VectorField.mlieBracket_swap_apply (I := I) (V := Xc) (W := Zc) (x := p)]
  rw [hXZ] at h0
  rw [VectorField.mlieBracket_const_smul_right (I := I) (c := (-1 : Real))
    (V := Yc) (W := BrZX) hZX_mdiff] at h0
  simp only [neg_smul, one_smul] at h0
  change
    VectorField.mlieBracket I Xc BrYZ x +
      VectorField.mlieBracket I Yc BrZX x +
        VectorField.mlieBracket I Zc BrXY x = 0
  rw [h0]
  abel

theorem first_bianchi_of_torsionFree
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (htf : DifferentialGeometry.Geometry.Connection.IsTorsionFree (I := I) cov)
    (x : M) (X Y Z : TangentSpace I x) :
    DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField (I := I) cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x +
      DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField (I := I) cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) x +
      DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField (I := I) cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)) x = 0 := by
  unfold DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField
  rw [tangentConst_secondCovariantDerivative_eq_add_cov_mlieBracket_of_torsionFree (I := I) cov hcov htf x Y Z X]
  rw [tangentConst_secondCovariantDerivative_eq_add_cov_mlieBracket_of_torsionFree (I := I) cov hcov htf x Z X Y]
  rw [tangentConst_secondCovariantDerivative_eq_add_cov_mlieBracket_of_torsionFree (I := I) cov hcov htf x X Y Z]
  rw [tangentConst_torsion_bracket_eq_add (I := I) cov htf x Y Z X]
  rw [tangentConst_torsion_bracket_eq_add (I := I) cov htf x Z X Y]
  rw [tangentConst_torsion_bracket_eq_add (I := I) cov htf x X Y Z]
  have hJacobian := tangentConst_mlieBracket_jacobi_cyclic (I := I) x X Y Z
  dsimp only at hJacobian
  abel_nf
  simpa [add_assoc] using hJacobian

end DifferentialGeometry.Geometry.Connection

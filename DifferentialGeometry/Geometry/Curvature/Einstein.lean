module

public import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated DifferentialGeometry.Geometry.Connection
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [CompleteSpace E] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem nablaRic_eq_smul_of_einstein
    (g : SmoothRiemannianMetric I M)
    (hEin : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRicciAt (I := I) (M := M) g x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g x / (Module.finrank ℝ E : ℝ)) * g.inner x v w)
    (x : M) :
    let cov := metricCov (I := I) (M := M) g
    let Ric := metricRicci (I := I) (M := M) g
    let scalar := fun y : M => metricScalarAt (I := I) (M := M) g y
    let nablaRic := totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Ric x
    let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
    ∀ A B C : TangentSpace I x,
      nablaRic (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) =
        (1 / (Module.finrank ℝ E : ℝ) : Real) * dScalar (fun _ : Fin 1 => A) * g.inner x B C := by
  classical
  dsimp
  intro A B C
  let cov := metricCov (I := I) (M := M) g
  let Ric := metricRicci (I := I) (M := M) g
  let scalar := fun y : M => metricScalarAt (I := I) (M := M) g y
  let f3 : M -> Real := fun y : M => (1 / (Module.finrank ℝ E : ℝ) : Real) * scalar y
  let hscalar : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) scalar :=
    metricScalar_smooth (I := I) (M := M) g
  have hf3 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f3 := by
    exact contMDiff_const.mul hscalar
  let := TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 1)
  let dScalarSec : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 1 :=
    DifferentialGeometry.Geometry.Operator.duSec (I := I) scalar hscalar
  let df3 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 1 :=
    TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 1)
      (fun _ : M => (1 / (Module.finrank ℝ E : ℝ) : Real)) contMDiff_const dScalarSec
  let metricSec : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    MetricCompatibility.Tensor.metricTensorField (I := I) g
  let smulSec : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
      f3 hf3 metricSec
  have hdf3 : ∀ y : M, ∀ v : TangentSpace I y,
      df3 y (fun _ : Fin 1 => v) = mvfderiv (I := I) f3 y v := by
    intro y v
    have hf_y : MDifferentiableAt I 𝓘(Real, Real) scalar y :=
      hscalar.contMDiffAt.mdifferentiableAt (by simp)
    have hconst := DifferentialGeometry.mvfderiv_const_mul
      (I := I) (c := (1 / (Module.finrank ℝ E : ℝ) : Real)) (f := scalar) (x := y) hf_y
    have hv := DFunLike.congr_fun hconst v
    calc
      df3 y (fun _ : Fin 1 => v)
          = (1 / (Module.finrank ℝ E : ℝ) : Real) *
              DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar y
                (fun _ : Fin 1 => v) := by
            simp [df3, dScalarSec]
      _ = (1 / (Module.finrank ℝ E : ℝ) : Real) * mvfderiv (I := I) scalar y v := by
            rw [DifferentialGeometry.Geometry.Operator.differential1FormFun_apply_eq_mvfderiv]
       _ = mvfderiv (I := I) f3 y v := by
             simpa [f3, Pi.smul_apply, smul_eq_mul] using hv.symm
  have hRicEq : Ric = smulSec := by
    apply DFunLike.ext
    intro y
    apply ContinuousMultilinearMap.ext
    intro slots
    have hslots : slots = DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (slots 0)
      (slots 1) := by
      funext i
      fin_cases i <;> rfl
    have hEin_y := hEin y (slots 0) (slots 1)
    rw [hslots]
    change metricRicciAt (I := I) (M := M) g y
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (slots 0) (slots 1)) =
      f3 y * metricSec y
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (slots 0) (slots 1))
    simpa [Ric, smulSec, metricSec, f3, scalar, metricRicci_apply,
      smul_eq_mul, MetricCompatibility.Tensor.metricTensorField_apply, DifferentialGeometry.Geometry.Curvature.vec2,
        div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using hEin_y
  let := TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 2)
  let := TensorField.tensor0SBundleFiber (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 2)
  let := TensorField.tensor0SBundle_vector (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 2)
  let := TensorField.tensor0SBundle_smooth (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose
  have hX : X x = A :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose_spec
  let slots : Fin 2 -> TangentSpace I x := DifferentialGeometry.Geometry.Curvature.vec2 (I := I) B
    C
  have hreal :=
    MetricCompatibility.Tensor.nabla_smul_metric (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      f3 hf3 df3 hdf3
  have happly :=
    TotalNabla0SRealizes.apply (I := I) hreal X x slots
  have hsection :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X smulSec x slots
  have htot :
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots) =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 cov smulSec x (Fin.cons (X x) slots) := by
    calc
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots)
          =
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 cov X smulSec x slots := by
          exact happly
      _ =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 cov smulSec x (Fin.cons (X x) slots) := by
          exact hsection.symm
  have hslots3 : Fin.cons A slots = DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B
    C := by
    funext i
    fin_cases i <;> rfl
  have hslots3X : Fin.cons (X x) slots = DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B
    C := by
    rw [hX, hslots3]
  have hprodEval :
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots) =
        (1 / (Module.finrank ℝ E : ℝ) : Real) *
          DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
            (fun _ : Fin 1 => A) * g.inner x B C := by
    change (Bundle.continuousMultilinearMap.productFun
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x (df3 x))
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x (metricSec x)))
        (Fin.cons (X x) slots) =
      (1 / (Module.finrank ℝ E : ℝ) : Real) *
        DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
          (fun _ : Fin 1 => A) * g.inner x B C
    rw [Bundle.continuousMultilinearMap.product_fun_apply]
    have hleft :
        Fin.cons (X x) slots ∘ Fin.castAdd 2 =
          fun _ : Fin 1 => A := by
      funext i
      fin_cases i
      exact hX
    have hright :
        Fin.cons (X x) slots ∘ Fin.natAdd 1 = slots := by
      funext i
      fin_cases i <;> rfl
    rw [hleft, hright]
    simp only [df3, TensorField.Coordinates.tensor0SField_smulByFun_apply]
    change ((1 / (Module.finrank ℝ E : ℝ) : Real) * dScalarSec x (fun _ : Fin 1 => A)) * metricSec x slots = _
    simp [dScalarSec, metricSec, slots, DifferentialGeometry.Geometry.Curvature.vec2, mul_assoc]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 cov Ric x (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C)
        =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 cov smulSec x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) := by
          rw [hRicEq]
    _ =
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots) := by
          rw [← hslots3X, ← htot]
    _ =
      (1 / (Module.finrank ℝ E : ℝ) : Real) *
        DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
          (fun _ : Fin 1 => A) * g.inner x B C := hprodEval


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [T2Space M] [IsManifold I 1 M] in
theorem dR_zero_nablaEin_of_card_ne_two
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (nablaRic :
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (dScalar :
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (hBianchi : ContractedBianchiAt (I := I) basis gInv nablaRic dScalar)
    (hEinNabla : ∀ A B C : TangentSpace I x,
      nablaRic (vec3 (I := I) A B C) =
        (1 / (Fintype.card Idx : Real) : Real) * dScalar (fun _ : Fin 1 => A) * g.inner x B C)
    (hcard : Fintype.card Idx ≠ 2) :
    ∀ X : TangentSpace I x, dScalar (fun _ : Fin 1 => X) = 0 := by
  classical
  intro X
  let α := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) dScalar
  have hcoord :
      dScalar (fun _ : Fin 1 => X) =
        ∑ i : Idx, basis.repr X i *
          dScalar (fun _ : Fin 1 => basis i) := by
    calc
      dScalar (fun _ : Fin 1 => X) = α X := by
        simp [α, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
      _ = α (∑ i : Idx, basis.repr X i • basis i) := by
        rw [basis.sum_repr]
      _ = ∑ i : Idx, basis.repr X i *
          dScalar (fun _ : Fin 1 => basis i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        simp [α, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply, smul_eq_mul]
  have htrace :
      (∑ i : Idx, ∑ j : Idx,
        gInv i j * nablaRic (vec3 (I := I) (basis i) (basis j) X)) =
          (1 / (Fintype.card Idx : Real) : Real) * dScalar (fun _ : Fin 1 => X) := by
    calc
      (∑ i : Idx, ∑ j : Idx,
        gInv i j * nablaRic (vec3 (I := I) (basis i) (basis j) X))
          = ∑ i : Idx, ∑ j : Idx,
              gInv i j *
                ((1 / (Fintype.card Idx : Real) : Real) * dScalar (fun _ : Fin 1 => basis i) *
                  g.inner x (basis j) X) := by
            apply Finset.sum_congr rfl
            intro i _hi
            apply Finset.sum_congr rfl
            intro j _hj
            rw [hEinNabla]
      _ = (1 / (Fintype.card Idx : Real) : Real) *
            (∑ i : Idx, ∑ j : Idx,
              gInv i j * g.inner x X (basis j) *
                dScalar (fun _ : Fin 1 => basis i)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _hj
            rw [g.symm x (basis j) X]
            ring
      _ = (1 / (Fintype.card Idx : Real) : Real) * dScalar (fun _ : Fin 1 => X) := by
            rw [hcoord]
            congr 1
            apply Finset.sum_congr rfl
            intro i _hi
            rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.basis_repr_eq_sum_inv_inner (I := I) g x basis gInv hinv X i]
            rw [Finset.sum_mul]
  have hhalf :
      (1 / 2 : Real) * dScalar (fun _ : Fin 1 => X) =
        (1 / (Fintype.card Idx : Real) : Real) * dScalar (fun _ : Fin 1 => X) := by
    rw [← hBianchi X, htrace]
  by_cases h0 : Fintype.card Idx = 0
  · have hhalf0 : (1 / 2 : Real) * dScalar (fun _ : Fin 1 => X) = 0 := by
      simpa [h0] using hhalf
    linarith
  · have hn0 : (Fintype.card Idx : Real) ≠ 0 := by exact_mod_cast h0
    have hn2 : (Fintype.card Idx : Real) ≠ 2 := by exact_mod_cast hcard
    have hfac : ((1 / 2 : Real) - 1 / (Fintype.card Idx : Real)) *
        dScalar (fun _ : Fin 1 => X) = 0 := by
      linarith
    have hfacne : ((1 / 2 : Real) - 1 / (Fintype.card Idx : Real)) ≠ 0 := by
      intro hfac0
      field_simp [hn0] at hfac0
      apply hn2
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hfacne

omit [NeZero (Module.finrank ℝ E)] in
theorem dScalar_zero_of_einstein
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis (Fin (Module.finrank ℝ E)) Real (TangentSpace I x))
    (gInv : Fin (Module.finrank ℝ E) -> Fin (Module.finrank ℝ E) -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (hEin : ∀ y : M, ∀ v w : TangentSpace I y,
      metricRicciAt (I := I) (M := M) g y
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g y / (Module.finrank ℝ E : ℝ)) * g.inner y v w)
    (hcard : Module.finrank ℝ E ≠ 2) :
    let scalar := fun y : M => metricScalarAt (I := I) (M := M) g y
    let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
    ∀ X : TangentSpace I x, dScalar (fun _ : Fin 1 => X) = 0 := by
  classical
  dsimp
  intro X
  let cov := metricCov (I := I) (M := M) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Ric : DifferentialGeometry.Geometry.Curvature.Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g (Ric y)
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
  obtain ⟨nablaRm04, hsecond, hRmSymm, hRicTrace, hScalar⟩ :=
    DifferentialGeometry.Geometry.Curvature.Metric.exists_levi_civita_bianchi_trace_identities (I := I) (M := M) g basis gInv hinv
  have hInv : ∀ i j : Fin (Module.finrank ℝ E), gInv i j = gInv j i :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.symmetric (I := I) (M := M) g x basis gInv hinv
  have hEinNabla : ∀ A B C : TangentSpace I x,
      nablaRic (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) =
        (1 / (Module.finrank ℝ E : ℝ) : Real) * dScalar (fun _ : Fin 1 => A) * g.inner x B C := by
    change ∀ A B C : TangentSpace I x,
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 (metricCov (I := I) (M := M) g) (metricRicci (I := I) (M := M) g) x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) =
        (1 / (Module.finrank ℝ E : ℝ) : Real) *
          DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
            (fun y : M => metricScalarAt (I := I) (M := M) g y) x
            (fun _ : Fin 1 => A) * g.inner x B C
    exact nablaRic_eq_smul_of_einstein g hEin x
  have hNablaSymm : DifferentialGeometry.Geometry.Curvature.NablaRicSymmAt (I := I) nablaRic := by
    intro A B C
    rw [hEinNabla A B C, hEinNabla A C B]
    rw [g.symm x C B]
  have hcontract :
      DifferentialGeometry.Geometry.Curvature.ContractedBianchiOfSecondAt (I := I) basis gInv
        nablaRm04
        nablaRic dScalar :=
    DifferentialGeometry.Geometry.Curvature.contractOfSecond (I := I) basis gInv nablaRm04
      nablaRic dScalar hRmSymm hRicTrace hScalar hInv
  have hBianchi : DifferentialGeometry.Geometry.Curvature.ContractedBianchiAt (I := I) basis gInv
    nablaRic
      dScalar :=
    DifferentialGeometry.Geometry.Curvature.contracted_bianchi_of_second (I := I) basis gInv
      nablaRm04
      nablaRic dScalar hcontract hsecond
  exact dR_zero_nablaEin_of_card_ne_two (I := I) (M := M) g basis gInv
    hinv nablaRic dScalar hBianchi
      (by simpa only [Fintype.card_fin] using hEinNabla)
      (by simpa only [Fintype.card_fin] using hcard) X



omit [NeZero (Module.finrank ℝ E)] in
theorem metricScalar_eq_const_of_einstein
    [I.Boundaryless] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hn : Module.finrank ℝ E ≠ 2)
    (hEin : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRicciAt (I := I) (M := M) g x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g x / (Module.finrank ℝ E : ℝ)) *
          g.inner x v w) :
    ∃ R₀ : ℝ, ∀ x : M, metricScalarAt (I := I) (M := M) g x = R₀ := by
  classical
  by_cases h0 : Module.finrank ℝ E = 0
  · have hle : Module.finrank ℝ E ≤ 1 := by omega
    refine ⟨0, fun x => ?_⟩
    rw [metricScalarAt_eq_zero_of_finrank_le_one (I := I) (M := M) g hle x]
  · have hzero : ∀ x : M, ∀ X : TangentSpace I x,
        DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
          (fun y : M => metricScalarAt (I := I) (M := M) g y) x
            (fun _ : Fin 1 => X) = 0 := by
      intro x X
      obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
      have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
      have hcard : Module.finrank ℝ E ≠ 2 := hn
      have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
      exact dScalar_zero_of_einstein (I := I) (M := M) g basis
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric hinv hEin hcard X
    exact metricScalar_const_of_dScalar_zero (I := I) (M := M) g hzero

end Curvature
end Geometry
end DifferentialGeometry

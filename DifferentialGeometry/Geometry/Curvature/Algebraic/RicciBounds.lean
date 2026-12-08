module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators InnerProductSpace

def RicciBounds.vec4 {V : Type*} (a b c d : V) : Fin 4 → V := ![a, b, c, d]

@[simp] private theorem vec4_zero {V : Type*} {a b c d : V} : RicciBounds.vec4 a b c d 0 = a := rfl
@[simp] private theorem vec4_one {V : Type*} {a b c d : V} : RicciBounds.vec4 a b c d 1 = b := rfl
@[simp] private theorem vec4_two {V : Type*} {a b c d : V} : RicciBounds.vec4 a b c d 2 = c := rfl
@[simp] private theorem vec4_three {V : Type*} {a b c d : V} : RicciBounds.vec4 a b c d 3 = d := rfl

private theorem vec4_update_zero {V : Type*} (a b c d a' : V) :
    Function.update (RicciBounds.vec4 a b c d) 0 a' = RicciBounds.vec4 a' b c d := by
  funext i; fin_cases i <;> simp

private theorem vec4_update_one {V : Type*} (a b c d b' : V) :
    Function.update (RicciBounds.vec4 a b c d) 1 b' = RicciBounds.vec4 a b' c d := by
  funext i; fin_cases i <;> simp

private theorem vec4_update_two {V : Type*} (a b c d c' : V) :
    Function.update (RicciBounds.vec4 a b c d) 2 c' = RicciBounds.vec4 a b c' d := by
  funext i; fin_cases i <;> simp

private theorem vec4_update_three {V : Type*} (a b c d d' : V) :
    Function.update (RicciBounds.vec4 a b c d) 3 d' = RicciBounds.vec4 a b c d' := by
  funext i; fin_cases i <;> simp

private theorem vec4_eq_vecFin {V : Type*} (a b c d : V) :
    RicciBounds.vec4 a b c d = ![a, b, c, d] := by
  funext i; fin_cases i <;> rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

noncomputable def ricciCovector
    (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) (v w : V) :
    V →ₗ[ℝ] Module.Dual ℝ V where
  toFun x :=
    { toFun := fun y => R (RicciBounds.vec4 x v w y)
      map_add' := by
        intro y z
        have h := R.map_update_add (RicciBounds.vec4 x v w y) 3 y z
        simpa [vec4_update_three] using h
      map_smul' := by
        intro c y
        have h := R.map_update_smul (RicciBounds.vec4 x v w y) 3 c y
        simpa [vec4_update_three, smul_eq_mul] using h }
  map_add' x x' := by
    ext y
    change R (RicciBounds.vec4 (x + x') v w y) = R (RicciBounds.vec4 x v w y) + R (RicciBounds.vec4 x' v w y)
    have h := R.map_update_add (RicciBounds.vec4 x v w y) 0 x x'
    simpa [vec4_update_zero] using h
  map_smul' c x := by
    ext y
    change R (RicciBounds.vec4 (c • x) v w y) = c * R (RicciBounds.vec4 x v w y)
    have h := R.map_update_smul (RicciBounds.vec4 x v w y) 0 c x
    simpa [vec4_update_zero, smul_eq_mul] using h

omit [FiniteDimensional ℝ V] in
private theorem ricciCovector_add_input
    (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) (v w x x' : V) :
    ricciCovector R v w (x + x') =
      ricciCovector R v w x + ricciCovector R v w x' := by
  ext y
  change R (RicciBounds.vec4 (x + x') v w y) = R (RicciBounds.vec4 x v w y) + R (RicciBounds.vec4 x' v w y)
  have h := R.map_update_add (RicciBounds.vec4 x v w y) 0 x x'
  simpa [vec4_update_zero] using h

omit [FiniteDimensional ℝ V] in
private theorem ricciCovector_smul_input
    (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) (c : ℝ) (v w x : V) :
    ricciCovector R v w (c • x) = c • ricciCovector R v w x := by
  ext y
  change R (RicciBounds.vec4 (c • x) v w y) = c * R (RicciBounds.vec4 x v w y)
  have h := R.map_update_smul (RicciBounds.vec4 x v w y) 0 c x
  simpa [vec4_update_zero, smul_eq_mul] using h

omit [FiniteDimensional ℝ V] in
private theorem ricciCovector_add_second
    (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) (v v' w x : V) :
    ricciCovector R (v + v') w x =
      ricciCovector R v w x + ricciCovector R v' w x := by
  ext y
  change R (RicciBounds.vec4 x (v + v') w y) = R (RicciBounds.vec4 x v w y) + R (RicciBounds.vec4 x v' w y)
  have h := R.map_update_add (RicciBounds.vec4 x v w y) 1 v v'
  simpa [vec4_update_one] using h

omit [FiniteDimensional ℝ V] in
private theorem ricciCovector_smul_second
    (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) (c : ℝ) (v w x : V) :
    ricciCovector R (c • v) w x = c • ricciCovector R v w x := by
  ext y
  change R (RicciBounds.vec4 x (c • v) w y) = c * R (RicciBounds.vec4 x v w y)
  have h := R.map_update_smul (RicciBounds.vec4 x v w y) 1 c v
  simpa [vec4_update_one, smul_eq_mul] using h

omit [FiniteDimensional ℝ V] in
private theorem ricciCovector_add_third
    (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) (v w w' x : V) :
    ricciCovector R v (w + w') x =
      ricciCovector R v w x + ricciCovector R v w' x := by
  ext y
  change R (RicciBounds.vec4 x v (w + w') y) = R (RicciBounds.vec4 x v w y) + R (RicciBounds.vec4 x v w' y)
  have h := R.map_update_add (RicciBounds.vec4 x v w y) 2 w w'
  simpa [vec4_update_two] using h

omit [FiniteDimensional ℝ V] in
private theorem ricciCovector_smul_third
    (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) (c : ℝ) (v w x : V) :
    ricciCovector R v (c • w) x = c • ricciCovector R v w x := by
  ext y
  change R (RicciBounds.vec4 x v (c • w) y) = c * R (RicciBounds.vec4 x v w y)
  have h := R.map_update_smul (RicciBounds.vec4 x v w y) 2 c w
  simpa [vec4_update_two, smul_eq_mul] using h

noncomputable def RicciBounds.ricciEndAt
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (v w : V) : V →ₗ[ℝ] V :=
  D.sharp.toLinearMap.comp (ricciCovector R v w)

noncomputable def algebraicRicciForm
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (v w : V) : ℝ :=
  LinearMap.trace ℝ V (RicciBounds.ricciEndAt D R v w)

omit [FiniteDimensional ℝ V] in
private theorem ricciEndAt_add_second
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (v v' w : V) :
    RicciBounds.ricciEndAt D R (v + v') w = RicciBounds.ricciEndAt D R v w + RicciBounds.ricciEndAt D R v' w := by
  ext x
  change (D.sharp) (ricciCovector R (v + v') w x) =
    (D.sharp) (ricciCovector R v w x) +
      (D.sharp) (ricciCovector R v' w x)
  rw [ricciCovector_add_second]
  exact map_add _ _ _

omit [FiniteDimensional ℝ V] in
private theorem ricciEndAt_smul_second
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (c : ℝ) (v w : V) :
    RicciBounds.ricciEndAt D R (c • v) w = c • RicciBounds.ricciEndAt D R v w := by
  ext x
  change (D.sharp) (ricciCovector R (c • v) w x) =
    c • (D.sharp) (ricciCovector R v w x)
  rw [ricciCovector_smul_second]
  exact map_smul _ _ _

omit [FiniteDimensional ℝ V] in
private theorem algebraicRicciForm_add_second
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (v v' w : V) :
    algebraicRicciForm D R (v + v') w =
      algebraicRicciForm D R v w + algebraicRicciForm D R v' w := by
  unfold algebraicRicciForm
  rw [ricciEndAt_add_second, map_add]

omit [FiniteDimensional ℝ V] in
private theorem algebraicRicciForm_smul_second
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (c : ℝ) (v w : V) :
    algebraicRicciForm D R (c • v) w = c * algebraicRicciForm D R v w := by
  unfold algebraicRicciForm
  rw [ricciEndAt_smul_second, map_smul]
  rfl

omit [FiniteDimensional ℝ V] in
private theorem algebraicRicciForm_add_third
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (v w w' : V) :
    algebraicRicciForm D R v (w + w') =
      algebraicRicciForm D R v w + algebraicRicciForm D R v w' := by
  unfold algebraicRicciForm
  have h : RicciBounds.ricciEndAt D R v (w + w') = RicciBounds.ricciEndAt D R v w + RicciBounds.ricciEndAt D R v w' := by
    ext x
    change (D.sharp) (ricciCovector R v (w + w') x) =
      (D.sharp) (ricciCovector R v w x) +
        (D.sharp) (ricciCovector R v w' x)
    rw [ricciCovector_add_third]
    exact map_add _ _ _
  rw [h, map_add]

omit [FiniteDimensional ℝ V] in
private theorem algebraicRicciForm_smul_third
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (c : ℝ) (v w : V) :
    algebraicRicciForm D R v (c • w) = c * algebraicRicciForm D R v w := by
  unfold algebraicRicciForm
  have h : RicciBounds.ricciEndAt D R v (c • w) = c • RicciBounds.ricciEndAt D R v w := by
    ext x
    change (D.sharp) (ricciCovector R v (c • w) x) =
      c • (D.sharp) (ricciCovector R v w x)
    rw [ricciCovector_smul_third]
    exact map_smul _ _ _
  rw [h, map_smul]
  rfl

private noncomputable def ricciScalarCovector
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) :
    V →ₗ[ℝ] Module.Dual ℝ V where
  toFun x :=
    { toFun := fun y => algebraicRicciForm D R x y
      map_add' y z := algebraicRicciForm_add_third D R x y z
      map_smul' c y := algebraicRicciForm_smul_third D R c x y }
  map_add' x x' := by
    ext y
    exact algebraicRicciForm_add_second D R x x' y
  map_smul' c x := by
    ext y
    exact algebraicRicciForm_smul_second D R c x y

private noncomputable def ricciScalarEnd
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ) :
    V →ₗ[ℝ] V :=
  D.sharp.toLinearMap.comp (ricciScalarCovector D R)

omit [FiniteDimensional ℝ V] in
theorem algebraicRicciForm_eq_sum
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (hON : ∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0)
    (v w : V) :
    algebraicRicciForm D R v w = ∑ i, R ![b i, v, w, b i] := by
  classical
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V :=
    @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have hON' : Orthonormal ℝ (b : ι → V) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [D.toCore_inner]
    exact hON i j
  let bON : OrthonormalBasis ι ℝ V := b.toOrthonormalBasis hON'
  unfold algebraicRicciForm
  rw [LinearMap.trace_eq_sum_inner (RicciBounds.ricciEndAt D R v w) bON]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  rw [show bON i = b i from by
    rw [Module.Basis.coe_toOrthonormalBasis]]
  rw [D.toCore_inner]
  change D.inner ((D.sharp) (ricciCovector R v w (b i))) (b i) = R ![b i, v, w, b i]
  rw [MetricFiberData.inner]
  change (D.flat (D.sharp (ricciCovector R v w (b i)))) (b i) = _
  rw [MetricFiberData.sharp, LinearEquiv.apply_symm_apply]
  change R (RicciBounds.vec4 (b i) v w (b i)) = R ![b i, v, w, b i]
  rw [vec4_eq_vecFin]

omit [FiniteDimensional ℝ V] in
private theorem algebraicScalar_eq_sum
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (hON : ∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0) :
    LinearMap.trace ℝ V (ricciScalarEnd D R) =
      ∑ i, algebraicRicciForm D R (b i) (b i) := by
  classical
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V :=
    @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have hON' : Orthonormal ℝ (b : ι → V) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [D.toCore_inner]
    exact hON i j
  let bON : OrthonormalBasis ι ℝ V := b.toOrthonormalBasis hON'
  rw [LinearMap.trace_eq_sum_inner (ricciScalarEnd D R) bON]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  rw [show bON i = b i from by
    rw [Module.Basis.coe_toOrthonormalBasis]]
  rw [D.toCore_inner]
  change D.inner ((D.sharp) (ricciScalarCovector D R (b i))) (b i) =
    algebraicRicciForm D R (b i) (b i)
  rw [MetricFiberData.inner]
  change (D.flat (D.sharp (ricciScalarCovector D R (b i)))) (b i) = _
  rw [MetricFiberData.sharp, LinearEquiv.apply_symm_apply]
  rfl

private theorem unit_bounds
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (hR : IsAlgCurvForm (fun a b c d => R ![a, b, c, d]))
    (hnonneg : ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → V),
      0 ≤ ∑ i, ∑ j, c i * c j * R ![v i, w i, w j, v j])
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (hONb : ∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0)
    (u : V) (hu : D.inner u u = 1) :
    0 ≤ algebraicRicciForm D R u u ∧
      algebraicRicciForm D R u u ≤
        (∑ i, algebraicRicciForm D R (b i) (b i)) / 2 := by
  classical
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V :=
    @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have huInner : ⟪u, u⟫_ℝ = 1 := by
    rw [D.toCore_inner]
    exact hu
  have huON : Orthonormal ℝ ((↑) : ({u} : Set V) → V) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : V) = u := i.2
    have hj : (j : V) = u := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    rw [hi, hj, huInner, ite_eq_left hij]
  obtain ⟨s, orthBasis, hus, horthBasis⟩ := huON.exists_orthonormalBasis_extension
  let basis := orthBasis.toBasis
  let iu : s := ⟨u, hus (Set.mem_singleton u)⟩
  have hbasis (i : s) : basis i = (i : V) := by
    exact congrFun horthBasis i
  have hbu : basis iu = u := by rw [hbasis]
  have hON : ∀ i j, D.inner (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← D.toCore_inner]
    exact orthonormal_iff_ite.mp orthBasis.orthonormal i j
  have hRicTrace : ∀ i j,
      algebraicRicciForm D R (basis i) (basis j) =
        ∑ a, R ![basis a, basis i, basis j, basis a] := by
    intro i j
    exact algebraicRicciForm_eq_sum D R basis hON (basis i) (basis j)
  have hsec : ∀ i j : s, 0 ≤ R ![basis j, basis i, basis i, basis j] := by
    intro i j
    have h := hnonneg 1 (fun _ => 1) (fun _ => basis j) (fun _ => basis i)
    simpa [Fin.sum_univ_one] using h
  have hpair : ∀ i : s,
      R ![basis iu, basis i, basis i, basis iu] =
        R ![basis i, basis iu, basis iu, basis i] := by
    intro i
    exact hR.pair_swap _ _ _ _
  have hdiag : R ![basis iu, basis iu, basis iu, basis iu] = 0 := by
    have h := hR.anti_first (basis iu) (basis iu) (basis iu) (basis iu)
    have h' : R ![basis iu, basis iu, basis iu, basis iu] =
        -R ![basis iu, basis iu, basis iu, basis iu] := by
      simpa using h
    linarith
  have hrowLower : ∀ i : s,
      R ![basis iu, basis i, basis i, basis iu] ≤
        algebraicRicciForm D R (basis i) (basis i) := by
    intro i
    rw [hRicTrace i i]
    exact Finset.single_le_sum (fun j _ => hsec i j) (Finset.mem_univ iu)
  have hcomplement : algebraicRicciForm D R u u ≤
      ∑ i ∈ (Finset.univ.erase iu),
        algebraicRicciForm D R (basis i) (basis i) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase iu)
      (fun i _ => hrowLower i)
    have hricu : algebraicRicciForm D R u u =
        ∑ i ∈ (Finset.univ.erase iu),
          R ![basis iu, basis i, basis i, basis iu] := by
      rw [← hbu, hRicTrace iu iu]
      have hsplit := Finset.sum_erase_add (Finset.univ : Finset s)
        (fun i => R ![basis i, basis iu, basis iu, basis i])
        (Finset.mem_univ iu)
      rw [hdiag, add_zero] at hsplit
      rw [← hsplit]
      apply Finset.sum_congr rfl
      intro i _
      exact (hpair i).symm
    rw [← hricu] at hsum
    exact hsum
  have hscalarB : (∑ i, algebraicRicciForm D R (b i) (b i)) =
      LinearMap.trace ℝ V (ricciScalarEnd D R) := by
    rw [algebraicScalar_eq_sum D R b hONb]
  have hscalarBasis : (∑ i, algebraicRicciForm D R (basis i) (basis i)) =
      LinearMap.trace ℝ V (ricciScalarEnd D R) := by
    rw [show (basis : s → V) = (orthBasis : s → V) from
      OrthonormalBasis.coe_toBasis orthBasis]
    exact (algebraicScalar_eq_sum D R basis hON).symm
  have hscalarEq : (∑ i, algebraicRicciForm D R (b i) (b i)) =
      ∑ i, algebraicRicciForm D R (basis i) (basis i) := by
    rw [hscalarB, hscalarBasis]
  constructor
  · rw [← hbu, hRicTrace iu iu]
    exact Finset.sum_nonneg fun i _ => hsec iu i
  · rw [hscalarEq]
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset s)
      (fun i => algebraicRicciForm D R (basis i) (basis i))
      (Finset.mem_univ iu)
    rw [hbu] at hsplit
    rw [← hsplit]
    linarith

theorem algebraic_curvature_operator_ricci_bounds
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (hR : IsAlgCurvForm (fun a b c d => R ![a, b, c, d]))
    (hnonneg : ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → V),
      0 ≤ ∑ i, ∑ j, c i * c j * R ![v i, w i, w j, v j])
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (hON : ∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0)
    (v : V) :
    0 ≤ algebraicRicciForm D R v v ∧
      algebraicRicciForm D R v v ≤
        (∑ i, algebraicRicciForm D R (b i) (b i)) / 2 * D.inner v v := by
  by_cases hv : v = 0
  · subst v
    have hzero : algebraicRicciForm D R (0 : V) (0 : V) = 0 := by
      have h := algebraicRicciForm_smul_second D R 0 (0 : V) 0
      simpa using h
    rw [hzero, MetricFiberData.inner, map_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hpos : 0 < D.inner v v := D.inner_pos_of_ne_zero hv
    let r := Real.sqrt (D.inner v v)
    let u := r⁻¹ • v
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hu : D.inner u u = 1 := by
      dsimp [u]
      rw [MetricFiberData.inner]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      change r⁻¹ * (r⁻¹ * D.inner v v) = 1
      have hrSq : r ^ 2 = D.inner v v := by
        dsimp [r]
        exact Real.sq_sqrt hpos.le
      rw [← hrSq]
      field_simp [hr.ne']
    have hvEq : v = r • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hunit := unit_bounds D R hR hnonneg b hON u hu
    have hricScale : algebraicRicciForm D R (r • u) (r • u) =
        r * r * algebraicRicciForm D R u u := by
      rw [algebraicRicciForm_smul_second, algebraicRicciForm_smul_third]
      ring
    have hinnerScale : D.inner (r • u) (r • u) = r ^ 2 := by
      rw [MetricFiberData.inner]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      change r * (r * D.inner u u) = r ^ 2
      rw [hu]
      ring
    rw [hvEq, hricScale, hinnerScale]
    constructor
    · exact mul_nonneg (mul_nonneg hr.le hr.le) hunit.1
    · have h := mul_le_mul_of_nonneg_left hunit.2 (sq_nonneg r)
      rw [show r * r * algebraicRicciForm D R u u =
          r ^ 2 * algebraicRicciForm D R u u by ring]
      calc
        r ^ 2 * algebraicRicciForm D R u u ≤
            r ^ 2 * ((∑ i, algebraicRicciForm D R (b i) (b i)) / 2) := h
        _ = (∑ i, algebraicRicciForm D R (b i) (b i)) / 2 * r ^ 2 := by ring

theorem algebraic_curvature_operator_scalar_nonnegative
    (D : MetricFiberData V) (R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ)
    (hR : IsAlgCurvForm (fun a b c d => R ![a, b, c, d]))
    (hnonneg : ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → V),
      0 ≤ ∑ i, ∑ j, c i * c j * R ![v i, w i, w j, v j])
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (hON : ∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0) :
    0 ≤ ∑ i, algebraicRicciForm D R (b i) (b i) :=
  Finset.sum_nonneg fun i _ =>
    (algebraic_curvature_operator_ricci_bounds D R hR hnonneg b hON (b i)).1

end DifferentialGeometry.Geometry.Curvature

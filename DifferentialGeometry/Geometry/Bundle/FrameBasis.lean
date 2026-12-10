module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Bundle.VectorBundle

theorem exists_basis_family_eventually_eq_of_frame_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (n : ℕ) (x : M) (v : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (V : Fin n → (y : M) → TangentSpace I y)
    (hVx : ∀ a, V a x = v a)
    (hVs : ∀ a, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x) :
    ∃ basisOf : (p : M) → Module.Basis (Fin n) ℝ (TangentSpace I p),
      ∀ᶠ p in 𝓝 x, ∀ a, basisOf p a = V a p := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hex : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hcoorde (a : Fin n) : ContMDiffAt I 𝓘(ℝ, E) 1
      (fun y => (e ⟨y, V a y⟩).2) x :=
    (e.contMDiffAt_section_iff (𝕜 := ℝ) (F := E) (E := TangentSpace I)
      (s := fun y => V a y) hex).mp (hVs a)
  let cle : E ≃L[ℝ] TangentSpace I x := e.continuousLinearEquivAt ℝ x hex
  let b : Module.Basis (Fin n) ℝ E := v.map cle.toLinearEquiv
  have hcard : n = Module.finrank ℝ E := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let C : M → Matrix (Fin n) (Fin n) ℝ :=
    fun p => Matrix.of (fun a j => b.coord j ((e ⟨p, V a p⟩).2))
  have hCx : C x = 1 := by
    funext a j
    simp only [C, Matrix.of_apply, Matrix.one_apply]
    rw [hVx a]
    have hb : (e ⟨x, v a⟩).2 = b a := by
      rw [Trivialization.apply_eq_prod_continuousLinearEquivAt ℝ e x hex (v a)]
      rfl
    rw [hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hCcont : ContinuousAt C x := by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro j
    have h1 : ContinuousAt (fun y => (e ⟨y, V a y⟩).2) x := (hcoorde a).continuousAt
    have h2 : Continuous (fun z : E => b.coord j z) := (b.coord j).continuous_of_finiteDimensional
    exact h2.continuousAt.comp h1
  have hdetx : (C x).det ≠ 0 := by
    rw [hCx, Matrix.det_one]
    exact one_ne_zero
  have hdetcont : ContinuousAt (fun p => (C p).det) x :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hCcont
  have hev : ∀ᶠ p in 𝓝 x, (C p).det ≠ 0 := hdetcont.eventually_ne hdetx
  have hgood : ∀ᶠ p in 𝓝 x, (C p).det ≠ 0 ∧ p ∈ e.baseSet :=
    hev.and (e.open_baseSet.mem_nhds hex)
  have hindep : ∀ p, (C p).det ≠ 0 → p ∈ e.baseSet → LinearIndependent ℝ (fun a => V a p) := by
    intro p hdet hpb
    let w : Fin n → E := fun a => (e ⟨p, V a p⟩).2
    have hrow : LinearIndependent ℝ (C p).row :=
      Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hdet)
    have hrowE : LinearIndependent ℝ (fun a => b.equivFun (w a)) := by
      have heq : (fun a => b.equivFun (w a)) = (C p).row := by
        funext a j
        simp only [Matrix.row, C, Matrix.of_apply, Module.Basis.equivFun_apply,
          Module.Basis.coord_apply, w]
      rw [heq]
      exact hrow
    have hlinw : LinearIndependent ℝ w := by
      refine (Fintype.linearIndependent_iffₛ).mpr fun f g hfg i => ?_
      refine (Fintype.linearIndependent_iffₛ.mp hrowE) f g ?_ i
      funext j
      have h := congrArg (fun z : E => b.coord j z) hfg
      simpa only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.equivFun_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul] using h
    have hVw : ∀ a : Fin n, (e.continuousLinearEquivAt ℝ p hpb).symm (w a) = V a p := by
      intro a
      have hw : w a = e.continuousLinearEquivAt ℝ p hpb (V a p) := by
        simp only [w]
        rw [Trivialization.apply_eq_prod_continuousLinearEquivAt ℝ e p hpb (V a p)]
      rw [hw]
      exact (e.continuousLinearEquivAt ℝ p hpb).symm_apply_apply (V a p)
    have hlinV : LinearIndependent ℝ
        (fun a => (e.continuousLinearEquivAt ℝ p hpb).symm (w a)) :=
      hlinw.map' ((e.continuousLinearEquivAt ℝ p hpb).symm.toLinearMap)
        (LinearMap.ker_eq_bot.mpr (e.continuousLinearEquivAt ℝ p hpb).symm.injective)
    have hfin : (fun a => (e.continuousLinearEquivAt ℝ p hpb).symm (w a)) = fun a => V a p :=
      funext hVw
    rwa [hfin] at hlinV
  have hdef : ∀ p : M, Module.Basis (Fin n) ℝ (TangentSpace I p) := by
    intro p
    have hfd : FiniteDimensional ℝ (TangentSpace I p) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    exact (Module.finBasis ℝ (TangentSpace I p)).reindex (finCongr hcard.symm)
  let hbasis : ∀ (p : M), (C p).det ≠ 0 → p ∈ e.baseSet →
      Module.Basis (Fin n) ℝ (TangentSpace I p) := fun p hdet hpb => by
    have hfd : FiniteDimensional ℝ (TangentSpace I p) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    exact basisOfLinearIndependentOfCardEqFinrank' (fun a => V a p) (hindep p hdet hpb)
      (by rw [Fintype.card_fin]; exact hcard)
  refine ⟨fun p => if hp : (C p).det ≠ 0 ∧ p ∈ e.baseSet then hbasis p hp.1 hp.2
    else hdef p, ?_⟩
  filter_upwards [hgood] with p hp
  have hfd : FiniteDimensional ℝ (TangentSpace I p) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  rw [dite_eq_left hp]
  intro a
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (fun a => V a p)
    (hindep p hp.1 hp.2) (by rw [Fintype.card_fin]; exact hcard)) a

end DifferentialGeometry.Geometry.Bundle.VectorBundle

end

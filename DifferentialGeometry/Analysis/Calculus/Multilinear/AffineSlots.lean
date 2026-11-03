module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

abbrev affinePair {E : Type*} (A B : E) : Fin 2 -> E :=
  fun i => if i = 0 then A else B

abbrev affineQuad {E : Type*} (A B C D : E) : Fin 4 -> E :=
  fun i => if i = 0 then A else if i = 1 then B else if i = 2 then C else D

theorem hasDerivWithinAt_multilinear_affine_slots
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {T : Real -> ContinuousMultilinearMap Real (fun _ : Fin 2 => E) F}
    {T' : ContinuousMultilinearMap Real (fun _ : Fin 2 => E) F}
    {D : Set Real} {t : Real} (A B RA RB : E)
    (hT : forall X Y, HasDerivWithinAt
      (fun s => T s (affinePair X Y))
      (T' (affinePair X Y)) D t) :
    HasDerivWithinAt
      (fun s => T s
        (affinePair (A + (s - t) • RA) (B + (s - t) • RB)))
      (T' (affinePair A B) +
        T t (affinePair RA B) + T t (affinePair A RB)) D t := by
  have hfirst (X Y Z : E) (τ c : Real) :
      T τ (affinePair (X + c • Y) Z) =
        T τ (affinePair X Z) + c • T τ (affinePair Y Z) := by
    have hupd : affinePair (X + c • Y) Z =
        Function.update (affinePair X Z) (0 : Fin 2) (X + c • Y) := by
      funext i
      fin_cases i <;> rfl
    rw [hupd, ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul]
    congr 2
    · congr 1
      funext i
      fin_cases i <;> simp [affinePair, Function.update]
    · congr 1
      funext i
      fin_cases i <;> simp [affinePair, Function.update]
  have hsecond (X Y Z : E) (τ c : Real) :
      T τ (affinePair X (Y + c • Z)) =
        T τ (affinePair X Y) + c • T τ (affinePair X Z) := by
    have hupd : affinePair X (Y + c • Z) =
        Function.update (affinePair X Y) (1 : Fin 2) (Y + c • Z) := by
      funext i
      fin_cases i <;> rfl
    rw [hupd, ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul]
    congr 2
    · congr 1
      funext i
      fin_cases i <;> simp [affinePair, Function.update]
    · congr 1
      funext i
      fin_cases i <;> simp [affinePair, Function.update]
  have hpoint (τ c : Real) :
      T τ (affinePair (A + c • RA) (B + c • RB)) =
        T τ (affinePair A B) + c • T τ (affinePair RA B) +
          c • T τ (affinePair A RB) + (c * c) • T τ (affinePair RA RB) := by
    rw [hsecond (A + c • RA) B RB τ c, hfirst A RA B τ c,
      hfirst A RA RB τ c]
    module
  have hexp : (fun s : Real => T s
      (affinePair (A + (s - t) • RA) (B + (s - t) • RB))) =
      fun s : Real => T s (affinePair A B) +
        (s - t) • T s (affinePair RA B) +
        (s - t) • T s (affinePair A RB) +
        ((s - t) * (s - t)) • T s (affinePair RA RB) := by
    funext s
    exact hpoint s (s - t)
  rw [hexp]
  have hshift : HasDerivWithinAt (fun s : Real => s - t) 1 D t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hlin (X Y : E) : HasDerivWithinAt
      (fun s : Real => (s - t) • T s (affinePair X Y))
      (T t (affinePair X Y)) D t := by
    have h := hshift.smul (hT X Y)
    refine (h.congr_deriv ?_).congr ?_ ?_
    · simp
    · intro s hs
      rfl
    · rfl
  have hquad (X Y : E) : HasDerivWithinAt
      (fun s : Real => ((s - t) * (s - t)) • T s (affinePair X Y))
      0 D t := by
    have hprod : HasDerivWithinAt
        (fun s : Real => (s - t) * (s - t)) 0 D t := by
      have h := hshift.mul hshift
      refine (h.congr_deriv ?_).congr ?_ ?_
      · ring
      · intro s hs
        rfl
      · rfl
    have h := hprod.smul (hT X Y)
    refine (h.congr_deriv ?_).congr ?_ ?_
    · simp
    · intro s hs
      rfl
    · rfl
  have hRA := hlin RA B
  have hRB := hlin A RB
  have hquadRB := hquad RA RB
  have hsum := (((hT A B).add hRA).add hRB).add hquadRB
  refine (hsum.congr_deriv ?_).congr ?_ ?_
  · simp
  · intro s _
    rfl
  · rfl

theorem hasDerivWithinAt_multilinear_affine_slots_four
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {T : Real -> ContinuousMultilinearMap Real (fun _ : Fin 4 => E) F}
    {Dset : Set Real} {t : Real} (A B C E4 RA RB RC RD : E) (T' : F)
    (hbase : HasDerivWithinAt
      (fun s => T s (affineQuad A B C E4)) T' Dset t)
    (hDiff : forall X Y Z W, DifferentiableWithinAt Real
      (fun s => T s (affineQuad X Y Z W)) Dset t) :
    HasDerivWithinAt
      (fun s => T s
        (affineQuad (A + (s - t) • RA) (B + (s - t) • RB)
          (C + (s - t) • RC) (E4 + (s - t) • RD)))
      (T' + T t (affineQuad RA B C E4) + T t (affineQuad A RB C E4) +
        T t (affineQuad A B RC E4) + T t (affineQuad A B C RD)) Dset t := by
  have hfirst (X Y Z W V : E) (τ c : Real) :
      T τ (affineQuad (X + c • Y) Z W V) =
        T τ (affineQuad X Z W V) + c • T τ (affineQuad Y Z W V) := by
    have hupd : affineQuad (X + c • Y) Z W V =
        Function.update (affineQuad X Z W V) (0 : Fin 4) (X + c • Y) := by
      funext i
      fin_cases i <;> rfl
    rw [hupd, ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul]
    congr 2
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
  have hsecond (X Y Z W V : E) (τ c : Real) :
      T τ (affineQuad X (Y + c • Z) W V) =
        T τ (affineQuad X Y W V) + c • T τ (affineQuad X Z W V) := by
    have hupd : affineQuad X (Y + c • Z) W V =
        Function.update (affineQuad X Y W V) (1 : Fin 4) (Y + c • Z) := by
      funext i
      fin_cases i <;> rfl
    rw [hupd, ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul]
    congr 2
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
  have hthird (X Y Z W V : E) (τ c : Real) :
      T τ (affineQuad X Y (Z + c • W) V) =
        T τ (affineQuad X Y Z V) + c • T τ (affineQuad X Y W V) := by
    have hupd : affineQuad X Y (Z + c • W) V =
        Function.update (affineQuad X Y Z V) (2 : Fin 4) (Z + c • W) := by
      funext i
      fin_cases i <;> rfl
    rw [hupd, ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul]
    congr 2
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
  have hfourth (X Y Z W V : E) (τ c : Real) :
      T τ (affineQuad X Y Z (W + c • V)) =
        T τ (affineQuad X Y Z W) + c • T τ (affineQuad X Y Z V) := by
    have hupd : affineQuad X Y Z (W + c • V) =
        Function.update (affineQuad X Y Z W) (3 : Fin 4) (W + c • V) := by
      funext i
      fin_cases i <;> rfl
    rw [hupd, ContinuousMultilinearMap.map_update_add,
      ContinuousMultilinearMap.map_update_smul]
    congr 2
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
    · congr 1
      funext i
      fin_cases i <;> simp [affineQuad, Function.update]
  have hfirstTwo (X Y Z W V U : E) (τ c : Real) :
      T τ (affineQuad (X + c • Y) (Z + c • W) V U) =
        T τ (affineQuad X Z V U) +
          c • T τ (affineQuad Y Z V U) +
          c • T τ (affineQuad X W V U) +
          (c * c) • T τ (affineQuad Y W V U) := by
    rw [hsecond (X + c • Y) Z W V U τ c, hfirst X Y Z V U τ c,
      hfirst X Y W V U τ c]
    module
  have hpoint (τ c : Real) :
      T τ (affineQuad (A + c • RA) (B + c • RB) (C + c • RC) (E4 + c • RD)) =
        T τ (affineQuad A B C E4) +
          c • T τ (affineQuad RA B C E4) +
          c • T τ (affineQuad A RB C E4) +
          (c * c) • T τ (affineQuad RA RB C E4) +
          c • T τ (affineQuad A B RC E4) +
          (c * c) • T τ (affineQuad RA B RC E4) +
          (c * c) • T τ (affineQuad A RB RC E4) +
          (c * c * c) • T τ (affineQuad RA RB RC E4) +
          c • T τ (affineQuad A B C RD) +
          (c * c) • T τ (affineQuad RA B C RD) +
          (c * c) • T τ (affineQuad A RB C RD) +
          (c * c * c) • T τ (affineQuad RA RB C RD) +
          (c * c) • T τ (affineQuad A B RC RD) +
          (c * c * c) • T τ (affineQuad RA B RC RD) +
          (c * c * c) • T τ (affineQuad A RB RC RD) +
          (c * c * c * c) • T τ (affineQuad RA RB RC RD) := by
    rw [hfourth (A + c • RA) (B + c • RB) (C + c • RC) E4 RD τ c,
      hthird (A + c • RA) (B + c • RB) C RC E4 τ c,
      hthird (A + c • RA) (B + c • RB) C RC RD τ c,
      hfirstTwo A RA B RB C E4 τ c, hfirstTwo A RA B RB RC E4 τ c,
      hfirstTwo A RA B RB C RD τ c, hfirstTwo A RA B RB RC RD τ c]
    module
  have hexp : (fun s : Real => T s
      (affineQuad (A + (s - t) • RA) (B + (s - t) • RB)
        (C + (s - t) • RC) (E4 + (s - t) • RD))) =
      fun s : Real =>
        T s (affineQuad A B C E4) +
          (s - t) • T s (affineQuad RA B C E4) +
          (s - t) • T s (affineQuad A RB C E4) +
          ((s - t) * (s - t)) • T s (affineQuad RA RB C E4) +
          (s - t) • T s (affineQuad A B RC E4) +
          ((s - t) * (s - t)) • T s (affineQuad RA B RC E4) +
          ((s - t) * (s - t)) • T s (affineQuad A RB RC E4) +
          ((s - t) * (s - t) * (s - t)) • T s (affineQuad RA RB RC E4) +
          (s - t) • T s (affineQuad A B C RD) +
          ((s - t) * (s - t)) • T s (affineQuad RA B C RD) +
          ((s - t) * (s - t)) • T s (affineQuad A RB C RD) +
          ((s - t) * (s - t) * (s - t)) • T s (affineQuad RA RB C RD) +
          ((s - t) * (s - t)) • T s (affineQuad A B RC RD) +
          ((s - t) * (s - t) * (s - t)) • T s (affineQuad RA B RC RD) +
          ((s - t) * (s - t) * (s - t)) • T s (affineQuad A RB RC RD) +
          ((s - t) * (s - t) * (s - t) * (s - t)) •
            T s (affineQuad RA RB RC RD) := by
    funext s
    exact hpoint s (s - t)
  rw [hexp]
  have hshift : HasDerivWithinAt (fun s : Real => s - t) 1 Dset t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hlin (X Y Z W : E) : HasDerivWithinAt
      (fun s : Real => (s - t) • T s (affineQuad X Y Z W))
      (T t (affineQuad X Y Z W)) Dset t := by
    have h := hshift.smul ((hDiff X Y Z W).hasDerivWithinAt)
    refine (h.congr_deriv ?_).congr ?_ ?_
    · simp
    · intro s hs
      rfl
    · rfl
  have hsq (X Y Z W : E) : HasDerivWithinAt
      (fun s : Real => ((s - t) * (s - t)) • T s (affineQuad X Y Z W))
      0 Dset t := by
    have hprod : HasDerivWithinAt
        (fun s : Real => (s - t) * (s - t)) 0 Dset t := by
      have h := hshift.mul hshift
      refine (h.congr_deriv ?_).congr ?_ ?_
      · ring
      · intro s hs
        rfl
      · rfl
    have h := hprod.smul ((hDiff X Y Z W).hasDerivWithinAt)
    refine (h.congr_deriv ?_).congr ?_ ?_
    · simp
    · intro s hs
      rfl
    · rfl
  have hcub (X Y Z W : E) : HasDerivWithinAt
      (fun s : Real => ((s - t) * (s - t) * (s - t)) •
        T s (affineQuad X Y Z W)) 0 Dset t := by
    have hprod : HasDerivWithinAt
        (fun s : Real => (s - t) * (s - t) * (s - t)) 0 Dset t := by
      have h2 : HasDerivWithinAt
          (fun s : Real => (s - t) * (s - t)) 0 Dset t := by
        have h := hshift.mul hshift
        refine (h.congr_deriv ?_).congr ?_ ?_
        · ring
        · intro s hs
          rfl
        · rfl
      have h := h2.mul hshift
      refine (h.congr_deriv ?_).congr ?_ ?_
      · ring
      · intro s hs
        rfl
      · rfl
    have h := hprod.smul ((hDiff X Y Z W).hasDerivWithinAt)
    refine (h.congr_deriv ?_).congr ?_ ?_
    · simp
    · intro s hs
      rfl
    · rfl
  have hquart (X Y Z W : E) : HasDerivWithinAt
      (fun s : Real =>
        ((s - t) * (s - t) * (s - t) * (s - t)) •
          T s (affineQuad X Y Z W)) 0 Dset t := by
    have hprod : HasDerivWithinAt
        (fun s : Real => (s - t) * (s - t) * (s - t) * (s - t)) 0 Dset t := by
      have h3 : HasDerivWithinAt
          (fun s : Real => (s - t) * (s - t) * (s - t)) 0 Dset t := by
        have h2 : HasDerivWithinAt
            (fun s : Real => (s - t) * (s - t)) 0 Dset t := by
          have h := hshift.mul hshift
          refine (h.congr_deriv ?_).congr ?_ ?_
          · ring
          · intro s hs
            rfl
          · rfl
        have h := h2.mul hshift
        refine (h.congr_deriv ?_).congr ?_ ?_
        · ring
        · intro s hs
          rfl
        · rfl
      have h := h3.mul hshift
      refine (h.congr_deriv ?_).congr ?_ ?_
      · ring
      · intro s hs
        rfl
      · rfl
    have h := hprod.smul ((hDiff X Y Z W).hasDerivWithinAt)
    refine (h.congr_deriv ?_).congr ?_ ?_
    · simp
    · intro s hs
      rfl
    · rfl
  have h1 := hlin RA B C E4
  have h2 := hlin A RB C E4
  have h3 := hsq RA RB C E4
  have h4 := hlin A B RC E4
  have h5 := hsq RA B RC E4
  have h6 := hsq A RB RC E4
  have h7 := hcub RA RB RC E4
  have h8 := hlin A B C RD
  have h9 := hsq RA B C RD
  have h10 := hsq A RB C RD
  have h11 := hcub RA RB C RD
  have h12 := hsq A B RC RD
  have h13 := hcub RA B RC RD
  have h14 := hcub A RB RC RD
  have h15 := hquart RA RB RC RD
  have hsum1 := hbase.add h1
  have hsum2 := hsum1.add h2
  have hsum3 := hsum2.add h3
  have hsum4 := hsum3.add h4
  have hsum5 := hsum4.add h5
  have hsum6 := hsum5.add h6
  have hsum7 := hsum6.add h7
  have hsum8 := hsum7.add h8
  have hsum9 := hsum8.add h9
  have hsum10 := hsum9.add h10
  have hsum11 := hsum10.add h11
  have hsum12 := hsum11.add h12
  have hsum13 := hsum12.add h13
  have hsum14 := hsum13.add h14
  have hsum := hsum14.add h15
  refine (hsum.congr_deriv ?_).congr ?_ ?_
  · simp
  · intro s _
    rfl
  · rfl

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

open Filter

private theorem sub_mul_hasDerivWithinAt_of_continuousWithinAt
    {s : Set Real} {t : Real} {f : Real -> Real}
    (hf : ContinuousWithinAt f s t) :
    HasDerivWithinAt (fun r : Real => (r - t) * f r) (f t) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht : Tendsto f (nhdsWithin t (s \ {t})) (nhds (f t)) :=
    hf.mono_left (nhdsWithin_mono t Set.sdiff_subset)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrt : r ≠ t := hr.2
  have hsub : r - t ≠ 0 := sub_ne_zero.mpr hrt
  simp only [slope, sub_self, zero_mul, vsub_eq_sub, sub_zero, smul_eq_mul]
  field_simp [hsub]

private theorem sub_sq_mul_hasDerivWithinAt_zero_of_continuousWithinAt
    {s : Set Real} {t : Real} {f : Real -> Real}
    (hf : ContinuousWithinAt f s t) :
    HasDerivWithinAt (fun r : Real => ((r - t) * (r - t)) * f r) 0 s t := by
  have hlinear := sub_mul_hasDerivWithinAt_of_continuousWithinAt
    (s := s) (t := t) hf
  simpa only [sub_self, zero_mul, mul_assoc] using
    sub_mul_hasDerivWithinAt_of_continuousWithinAt hlinear.continuousWithinAt

theorem hasDerivWithinAt_of_affine_slots
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    (T : Real -> ContinuousMultilinearMap Real (fun _ : Fin 2 => V) Real)
    (A B RA RB : V) (d : Real) (s : Set Real) (t : Real)
    (hT : forall X Y, ContinuousWithinAt
      (fun r => T r (affinePair X Y)) s t)
    (hmove : HasDerivWithinAt
      (fun r => T r (affinePair (A + (r - t) • RA) (B + (r - t) • RB)))
      d s t) :
    HasDerivWithinAt (fun r => T r (affinePair A B))
      (d - T t (affinePair RA B) - T t (affinePair A RB)) s t := by
  have hexp : (fun r : Real =>
      T r (affinePair (A + (r - t) • RA) (B + (r - t) • RB))) =
      fun r : Real =>
        T r (affinePair A B) +
          (r - t) * T r (affinePair RA B) +
          (r - t) * T r (affinePair A RB) +
          ((r - t) * (r - t)) * T r (affinePair RA RB) := by
    funext r
    have hfirst (X Y Z : V) :
        T r (affinePair (X + (r - t) • Y) Z) =
          T r (affinePair X Z) +
            (r - t) * T r (affinePair Y Z) := by
      have hslot : affinePair (X + (r - t) • Y) Z =
          Function.update (affinePair X Z) (0 : Fin 2)
            (X + (r - t) • Y) := by
        funext q
        fin_cases q <;> rfl
      rw [hslot, ContinuousMultilinearMap.map_update_add,
        ContinuousMultilinearMap.map_update_smul]
      congr 2
      · congr 1
        funext q
        fin_cases q <;> simp [affinePair, Function.update]
      · congr 1
        funext q
        fin_cases q <;> simp [affinePair, Function.update]
    have hsecond (X Y Z : V) :
        T r (affinePair X (Y + (r - t) • Z)) =
          T r (affinePair X Y) +
            (r - t) * T r (affinePair X Z) := by
      have hslot : affinePair X (Y + (r - t) • Z) =
          Function.update (affinePair X Y) (1 : Fin 2)
            (Y + (r - t) • Z) := by
        funext q
        fin_cases q <;> rfl
      rw [hslot, ContinuousMultilinearMap.map_update_add,
        ContinuousMultilinearMap.map_update_smul]
      congr 2
      · congr 1
        funext q
        fin_cases q <;> simp [affinePair, Function.update]
      · congr 1
        funext q
        fin_cases q <;> simp [affinePair, Function.update]
    calc
      T r (affinePair (A + (r - t) • RA) (B + (r - t) • RB)) =
          T r (affinePair A (B + (r - t) • RB)) +
            (r - t) * T r (affinePair RA (B + (r - t) • RB)) :=
        hfirst A RA (B + (r - t) • RB)
      _ = _ := by rw [hsecond A B RB, hsecond RA B RB]; ring
  have hRA := sub_mul_hasDerivWithinAt_of_continuousWithinAt (hT RA B)
  have hRB := sub_mul_hasDerivWithinAt_of_continuousWithinAt (hT A RB)
  have hquad := sub_sq_mul_hasDerivWithinAt_zero_of_continuousWithinAt (hT RA RB)
  rw [hexp] at hmove
  have hfixed : HasDerivWithinAt
      (fun r : Real => T r (affinePair A B))
      (d - T t (affinePair RA B) - T t (affinePair A RB) - 0) s t := by
    apply (((hmove.sub hRA).sub hRB).sub hquad).congr
    · intro r _
      simp only [Pi.sub_apply]
      ring
    · simp only [Pi.sub_apply]
      ring
  exact hfixed.congr_deriv (by ring)

end DifferentialGeometry.Analysis

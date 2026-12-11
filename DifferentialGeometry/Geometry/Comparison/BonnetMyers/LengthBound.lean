module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.Minimizer
public import DifferentialGeometry.Analysis.Integration.Interval.SineWeight
public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

public section

section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set intervalIntegral
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.BonnetMyers




open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem sum_sectional_curvature_eq_ricciTensor
    (g : SmoothRiemannianMetric I M) (x : M) (X : TangentSpace I x)
    (hUnit : g.inner x X X = 1)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hPerp : ∀ i, g.inner x (e i) X = 0) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i))
      = ricciTensor (I := I) g x X X := by
  classical
  have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn_eq : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E :=
    Nat.succ_pred_eq_of_pos hn_pos
  let B' : Fin (Module.finrank ℝ E - 1 + 1) → TangentSpace I x := Fin.cases X e
  let B : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => B' (Fin.cast hn_eq.symm i)
  have hB_zero : B (⟨0, hn_pos⟩ : Fin (Module.finrank ℝ E)) = X := by
    change B' (Fin.cast hn_eq.symm ⟨0, hn_pos⟩) = X
    have hcast_eq : Fin.cast hn_eq.symm (⟨0, hn_pos⟩ : Fin (Module.finrank ℝ E)) =
        (0 : Fin (Module.finrank ℝ E - 1 + 1)) := by
      apply Fin.ext
      rfl
    rw [hcast_eq]
    rfl
  have hσ_lt : ∀ i : Fin (Module.finrank ℝ E - 1), i.val + 1 < Module.finrank ℝ E := by
    intro i
    have hi : i.val < Module.finrank ℝ E - 1 := i.isLt
    omega
  let σ : Fin (Module.finrank ℝ E - 1) → Fin (Module.finrank ℝ E) :=
    fun i => ⟨i.val + 1, hσ_lt i⟩
  have hB_succ : ∀ i : Fin (Module.finrank ℝ E - 1), B (σ i) = e i := by
    intro i
    change B' (Fin.cast hn_eq.symm (σ i)) = e i
    have hsucc_eq : Fin.cast hn_eq.symm (σ i) = Fin.succ i := by
      apply Fin.ext
      rfl
    rw [hsucc_eq]
    rfl
  have hB_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    by_cases hi : i.val = 0
    · have hi_eq : i = ⟨0, hn_pos⟩ := Fin.ext hi
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_zero, hUnit]
        rw [ite_eq_left rfl]
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let k : Fin (Module.finrank ℝ E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = σ k := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_zero, hB_succ]
        have h_inner : g.inner x X (e k) = 0 := by
          rw [g.symm x X (e k)]
          exact hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change 0 = k.val + 1 at hval
        omega
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
      let k : Fin (Module.finrank ℝ E - 1) :=
        ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi_eq : i = σ k := by
        apply Fin.ext
        change i.val = (i.val - 1) + 1
        omega
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_succ, hB_zero]
        have h_inner : g.inner x (e k) X = 0 := hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change k.val + 1 = 0 at hval
        omega
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let l : Fin (Module.finrank ℝ E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = σ l := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_succ, hB_succ]
        have h_inner : g.inner x (e k) (e l) = if k = l then (1 : ℝ) else 0 := hON k l
        rw [h_inner]
        by_cases hkl : k = l
        · rw [hkl]
          simp
        · rw [ite_eq_right hkl, ite_eq_right]
          intro hσ_eq
          apply hkl
          apply Fin.ext
          have hval := congrArg Fin.val hσ_eq
          change k.val + 1 = l.val + 1 at hval
          omega
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x X X B hB_orth]
  have hsum_split :
      ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i) =
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x X X X) X +
          ∑ i : Fin (Module.finrank ℝ E - 1),
            g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i) := by
    have heq_sum :
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i) =
        ∑ j : Fin (Module.finrank ℝ E - 1 + 1),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B (finCongr hn_eq j)) X X)
            (B (finCongr hn_eq j)) :=
      (Equiv.sum_comp (finCongr hn_eq)
        (fun i => g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i))).symm
    rw [heq_sum]
    rw [Fin.sum_univ_succ]
    have h0 : (finCongr hn_eq (0 : Fin (Module.finrank ℝ E - 1 + 1)) :
              Fin (Module.finrank ℝ E)) = ⟨0, hn_pos⟩ := by
      apply Fin.ext
      rfl
    rw [h0, hB_zero]
    refine congrArg (fun s : ℝ =>
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x X X X) X + s)
      (Finset.sum_congr rfl ?_)
    intro i _
    have heq : finCongr hn_eq i.succ = σ i := by
      apply Fin.ext
      rfl
    rw [heq, hB_succ]
  rw [hsum_split]
  have hR_self : riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
    have h := riemannOp_swap (leviCivitaConnection (I := I) g) x X X X
    have hsum : riemannOp (leviCivitaConnection (I := I) g) x X X X +
        riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
      rw [eq_neg_iff_add_eq_zero] at h
      exact h
    have h_two : (2 : ℝ) • riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
      rw [two_smul]
      exact hsum
    rcases smul_eq_zero.mp h_two with h2_zero | hv_zero
    · exact absurd h2_zero (by norm_num)
    · exact hv_zero
  rw [hR_self]
  rw [map_zero]
  change _ = 0 + _
  rw [zero_add]

omit [SigmaCompactSpace M] in
private theorem sum_index_form_integrand_weighted
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L : ℝ}
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) L)
    (hw : DifferentiableAt ℝ w t) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        Variation.SecondVariation.indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) t)
      = (Module.finrank ℝ E - 1 : ℝ) * (deriv w t) ^ 2
          - w t ^ 2 * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t) := by
  classical
  have h_nabla_V : ∀ i : Fin (Module.finrank ℝ E - 1),
      covDerivAlong (I := I) g γ
          ((SectionAlongCurve.smulFun w (e i)).toFun) t
        = deriv w t • (e i).toFun t := by
    intro i
    have hkey := ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ w (e i).toFun t
      hw (heDiff i t ht)
    rwa [hParallel i t ht, smul_zero, add_zero] at hkey
  have h_integrand_i : ∀ i : Fin (Module.finrank ℝ E - 1),
      Variation.SecondVariation.indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) t
        = (deriv w t) ^ 2
          - w t ^ 2 *
              g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t) (uPrime t) (uPrime t))
                ((e i).toFun t) := by
    intro i
    have h_ndV := h_nabla_V i
    have h_V_val :
        (SectionAlongCurve.smulFun w (e i)).toFun t = w t • (e i).toFun t := rfl
    have h_inner_ND :
        g.inner (γ t)
            (deriv w t • (e i).toFun t)
            (deriv w t • (e i).toFun t)
          = (deriv w t) ^ 2 := by
      have hpull1 : g.inner (γ t) (deriv w t • (e i).toFun t)
            = (deriv w t) • g.inner (γ t) ((e i).toFun t) :=
        (g.inner (γ t)).map_smul (deriv w t) ((e i).toFun t)
      rw [hpull1]
      have hfirst : ((deriv w t) • g.inner (γ t) ((e i).toFun t))
              (deriv w t • (e i).toFun t)
            = deriv w t *
              (g.inner (γ t) ((e i).toFun t))
                (deriv w t • (e i).toFun t) := by
        with_unfolding_all rfl
      rw [hfirst]
      have hpull2 :
          (g.inner (γ t) ((e i).toFun t)) (deriv w t • (e i).toFun t)
            = deriv w t *
              (g.inner (γ t) ((e i).toFun t)) ((e i).toFun t) := by
        have hms : (g.inner (γ t) ((e i).toFun t))
              (deriv w t • (e i).toFun t)
            = (deriv w t) •
              (g.inner (γ t) ((e i).toFun t)) ((e i).toFun t) :=
          (g.inner (γ t) ((e i).toFun t)).map_smul (deriv w t) ((e i).toFun t)
        rw [hms, smul_eq_mul]
      rw [hpull2]
      have hON_ii : g.inner (γ t) ((e i).toFun t) ((e i).toFun t) = 1 := by
        have := hON t ht i i
        simpa using this
      rw [hON_ii]
      ring
    have h_riem_pullout :
        riemannOp (leviCivitaConnection (I := I) g) (γ t)
            (w t • (e i).toFun t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          = w t •
            riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) := by
      have hsmul :
          riemannOp (leviCivitaConnection (I := I) g) (γ t)
              (w t • (e i).toFun t)
            = w t •
              riemannOp (leviCivitaConnection (I := I) g) (γ t) ((e i).toFun t) := by
        exact (riemannOp (leviCivitaConnection (I := I) g) (γ t)).map_smul (w t)
          ((e i).toFun t)
      rw [hsmul]
      simp [smul_apply]
    have h_gp : mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) = uPrime t := huPrimeEq t ht
    have h_inner_R :
        g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              (w t • (e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
            (w t • (e i).toFun t)
          = w t ^ 2 *
              g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t) (uPrime t) (uPrime t))
                ((e i).toFun t) := by
      rw [h_riem_pullout]
      have hL1 :
          g.inner (γ t)
              (w t • riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
            = w t • g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))) :=
        (g.inner (γ t)).map_smul (w t) _
      rw [hL1]
      have hR1 :
          (w t • g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
            (w t • (e i).toFun t)
            = w t *
              (g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t)
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              (w t • (e i).toFun t) := by
        with_unfolding_all rfl
      rw [hR1]
      have hR2 :
          (g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
            (w t • (e i).toFun t)
            = w t *
              (g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t)
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              ((e i).toFun t) := by
        have hms : (g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              (w t • (e i).toFun t)
            = w t • (g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              ((e i).toFun t) :=
          (g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))).map_smul (w t)
              ((e i).toFun t)
        rw [hms, smul_eq_mul]
      rw [hR2, h_gp]
      ring
    delta Variation.SecondVariation.indexFormIntegrand
    dsimp only
    rw [h_ndV, h_V_val, h_inner_ND, h_inner_R]
  have h_sum_split :
      ∑ i : Fin (Module.finrank ℝ E - 1),
        Variation.SecondVariation.indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun w (e i)).toFun)
            ((SectionAlongCurve.smulFun w (e i)).toFun) t
        = (∑ _i : Fin (Module.finrank ℝ E - 1), (deriv w t) ^ 2)
          - w t ^ 2 * ∑ i : Fin (Module.finrank ℝ E - 1),
            g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t) (uPrime t) (uPrime t))
              ((e i).toFun t) := by
    rw [show (∑ i : Fin (Module.finrank ℝ E - 1),
            Variation.SecondVariation.indexFormIntegrand (I := I) g γ
              ((SectionAlongCurve.smulFun w (e i)).toFun)
              ((SectionAlongCurve.smulFun w (e i)).toFun) t)
          = ∑ i : Fin (Module.finrank ℝ E - 1),
              ((deriv w t) ^ 2
                - w t ^ 2 *
                  g.inner (γ t)
                    (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                      ((e i).toFun t) (uPrime t) (uPrime t))
                    ((e i).toFun t))
        from Finset.sum_congr rfl (fun i _ => h_integrand_i i)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h_unit : g.inner (γ t) (uPrime t) (uPrime t) = 1 := hUnit t ht
  have h_ON_e : ∀ i j, g.inner (γ t) ((e i).toFun t) ((e j).toFun t)
      = if i = j then 1 else 0 := hON t ht
  have h_perp_e : ∀ i, g.inner (γ t) ((e i).toFun t) (uPrime t) = 0 :=
    hPerp t ht
  have h_trace :
      (∑ i : Fin (Module.finrank ℝ E - 1),
          g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t) (uPrime t) (uPrime t))
            ((e i).toFun t))
        = ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t) :=
    sum_sectional_curvature_eq_ricciTensor (I := I) g (γ t) (uPrime t)
      h_unit (fun i => (e i).toFun t) h_ON_e h_perp_e
  have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_n_ge_one : 1 ≤ Module.finrank ℝ E := hn_pos
  have h_const_sum :
      (∑ _i : Fin (Module.finrank ℝ E - 1), (deriv w t) ^ 2)
        = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (deriv w t) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_sum_split, h_const_sum, h_trace]
  have h_cast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
      = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub h_n_ge_one, Nat.cast_one]
  rw [h_cast]

omit [SigmaCompactSpace M] in
theorem sum_index_form_weighted_frame_eq_integral
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 L))
    (hIntegrandSum : ∀ i : Fin (Module.finrank ℝ E - 1),
      IntervalIntegrable
        (fun t : ℝ => Variation.SecondVariation.indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) t)
        MeasureTheory.volume 0 L) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        Variation.SecondVariation.indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun))
      = ∫ t in (0 : ℝ)..L,
          ((Module.finrank ℝ E - 1 : ℝ) * (deriv w t) ^ 2
            - w t ^ 2 * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t)) := by
  classical
  have hIF : ∀ i : Fin (Module.finrank ℝ E - 1),
      Variation.SecondVariation.indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) =
        ∫ t in (0 : ℝ)..L,
          Variation.SecondVariation.indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun w (e i)).toFun)
            ((SectionAlongCurve.smulFun w (e i)).toFun) t := by
    intro i
    exact Variation.SecondVariation.indexForm_eq_intervalIntegral (I := I) g γ 0 L _ _
  have hSumEq :
      (∑ i : Fin (Module.finrank ℝ E - 1),
        Variation.SecondVariation.indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun)) =
      ∫ t in (0 : ℝ)..L,
        ∑ i : Fin (Module.finrank ℝ E - 1),
          Variation.SecondVariation.indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun w (e i)).toFun)
            ((SectionAlongCurve.smulFun w (e i)).toFun) t := by
    rw [show (∑ i : Fin (Module.finrank ℝ E - 1),
              Variation.SecondVariation.indexForm (I := I) g γ 0 L
                ((SectionAlongCurve.smulFun w (e i)).toFun)
                ((SectionAlongCurve.smulFun w (e i)).toFun))
            = ∑ i : Fin (Module.finrank ℝ E - 1),
              ∫ t in (0 : ℝ)..L,
                Variation.SecondVariation.indexFormIntegrand (I := I) g γ
                  ((SectionAlongCurve.smulFun w (e i)).toFun)
                  ((SectionAlongCurve.smulFun w (e i)).toFun) t
        from Finset.sum_congr rfl (fun i _ => hIF i)]
    exact (intervalIntegral.integral_finsetSum
      (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E - 1))))
      (f := fun i t =>
        Variation.SecondVariation.indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) t)
      (fun i _ => hIntegrandSum i)).symm
  rw [hSumEq]
  refine intervalIntegral.integral_congr_Ioo_of_le hL.le ?_
  intro t ht
  exact sum_index_form_integrand_weighted (I := I) g γ uPrime huPrimeEq
    hUnit e heDiff hParallel hON hPerp (show t ∈ Set.Icc 0 L from ⟨ht.1.le, ht.2.le⟩)
    (hw.differentiableOn_one.differentiableAt (Icc_mem_nhds ht.1 ht.2))




end DifferentialGeometry.Geometry.Comparison.BonnetMyers

end

end

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.BonnetMyers




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Interval

open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation

omit [SigmaCompactSpace M] in
theorem ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
    (g : SmoothRiemannianMetric I M) (x : M) (X : TangentSpace I x)
    (hUnit : g.inner x X X = 1)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hPerp : ∀ i, g.inner x (e i) X = 0) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i))
      = ricciTensor (I := I) g x X X := by
  classical
  have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn_eq : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E :=
    Nat.succ_pred_eq_of_pos hn_pos
  let B' : Fin (Module.finrank ℝ E - 1 + 1) → TangentSpace I x := Fin.cases X e
  let B : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => B' (Fin.cast hn_eq.symm i)
  have hB_zero : B (⟨0, hn_pos⟩ : Fin (Module.finrank ℝ E)) = X := by
    change B' (Fin.cast hn_eq.symm ⟨0, hn_pos⟩) = X
    have hcast_eq : Fin.cast hn_eq.symm (⟨0, hn_pos⟩ : Fin (Module.finrank ℝ E)) =
        (0 : Fin (Module.finrank ℝ E - 1 + 1)) := by
      apply Fin.ext
      rfl
    rw [hcast_eq]
    rfl
  have hσ_lt : ∀ i : Fin (Module.finrank ℝ E - 1), i.val + 1 < Module.finrank ℝ E := by
    intro i
    have hi : i.val < Module.finrank ℝ E - 1 := i.isLt
    omega
  let σ : Fin (Module.finrank ℝ E - 1) → Fin (Module.finrank ℝ E) :=
    fun i => ⟨i.val + 1, hσ_lt i⟩
  have hB_succ : ∀ i : Fin (Module.finrank ℝ E - 1), B (σ i) = e i := by
    intro i
    change B' (Fin.cast hn_eq.symm (σ i)) = e i
    have hsucc_eq : Fin.cast hn_eq.symm (σ i) = Fin.succ i := by
      apply Fin.ext
      rfl
    rw [hsucc_eq]
    rfl
  have hB_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    by_cases hi : i.val = 0
    · have hi_eq : i = ⟨0, hn_pos⟩ := Fin.ext hi
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_zero, hUnit]
        rw [ite_eq_left rfl]
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let k : Fin (Module.finrank ℝ E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = σ k := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_zero, hB_succ]
        have h_inner : g.inner x X (e k) = 0 := by
          rw [g.symm x X (e k)]
          exact hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change 0 = k.val + 1 at hval
        omega
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
      let k : Fin (Module.finrank ℝ E - 1) :=
        ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi_eq : i = σ k := by
        apply Fin.ext
        change i.val = (i.val - 1) + 1
        omega
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_succ, hB_zero]
        have h_inner : g.inner x (e k) X = 0 := hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change k.val + 1 = 0 at hval
        omega
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let l : Fin (Module.finrank ℝ E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = σ l := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_succ, hB_succ]
        have h_inner : g.inner x (e k) (e l) = if k = l then (1 : ℝ) else 0 := hON k l
        rw [h_inner]
        by_cases hkl : k = l
        · rw [hkl]
          simp
        · rw [ite_eq_right hkl, ite_eq_right]
          intro hσ_eq
          apply hkl
          apply Fin.ext
          have hval := congrArg Fin.val hσ_eq
          change k.val + 1 = l.val + 1 at hval
          omega
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x X X B hB_orth]
  have hsum_split :
      ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i) =
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x X X X) X +
          ∑ i : Fin (Module.finrank ℝ E - 1),
            g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i) := by
    have heq_sum :
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i) =
        ∑ j : Fin (Module.finrank ℝ E - 1 + 1),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B (finCongr hn_eq j)) X X)
            (B (finCongr hn_eq j)) :=
      (Equiv.sum_comp (finCongr hn_eq)
        (fun i => g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (B i) X X) (B i))).symm
    rw [heq_sum]
    rw [Fin.sum_univ_succ]
    have h0 : (finCongr hn_eq (0 : Fin (Module.finrank ℝ E - 1 + 1)) :
              Fin (Module.finrank ℝ E)) = ⟨0, hn_pos⟩ := by
      apply Fin.ext
      rfl
    rw [h0, hB_zero]
    refine congrArg (fun s : ℝ =>
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x X X X) X + s)
      (Finset.sum_congr rfl ?_)
    intro i _
    have heq : finCongr hn_eq i.succ = σ i := by
      apply Fin.ext
      rfl
    rw [heq, hB_succ]
  rw [hsum_split]
  have hR_self : riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
    have h := riemannOp_swap (leviCivitaConnection (I := I) g) x X X X
    have hsum : riemannOp (leviCivitaConnection (I := I) g) x X X X +
        riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
      rw [eq_neg_iff_add_eq_zero] at h
      exact h
    have h_two : (2 : ℝ) • riemannOp (leviCivitaConnection (I := I) g) x X X X = 0 := by
      rw [two_smul]; exact hsum
    rcases smul_eq_zero.mp h_two with h2_zero | hv_zero
    · exact absurd h2_zero (by norm_num)
    · exact hv_zero
  rw [hR_self]
  rw [map_zero]
  change _ = 0 + _
  rw [zero_add]

omit [SigmaCompactSpace M] in
theorem ricci_eq_sum_perp
    (g : SmoothRiemannianMetric I M) (x : M) (X : TangentSpace I x)
    (hPos : 0 < g.inner x X X)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hPerp : ∀ i, g.inner x (e i) X = 0) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i))
      = ricciTensor (I := I) g x X X := by
  classical
  let a : ℝ := Real.sqrt (g.inner x X X)
  let X₀ : TangentSpace I x := a⁻¹ • X
  have ha : 0 < a := Real.sqrt_pos.2 hPos
  have ha_ne : a ≠ 0 := ha.ne'
  have ha_sq : a ^ 2 = g.inner x X X := by
    simpa only [a] using Real.sq_sqrt hPos.le
  have hX : a • X₀ = X := by
    dsimp only [X₀]
    rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul]
  have bilinear_smul
      (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (c : ℝ) (v w : TangentSpace I x) :
      B (c • v) (c • w) = c ^ 2 * B v w := by
    calc
      B (c • v) (c • w) = (c • B v) (c • w) := by
        rw [B.map_smul]
      _ = c * B v (c • w) := by
        rw [smul_apply, smul_eq_mul]
      _ = c * (c * B v w) := by
        rw [(B v).map_smul, smul_eq_mul]
      _ = c ^ 2 * B v w := by ring
  have vector_bilinear_smul
      (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      (c : ℝ) (v w : TangentSpace I x) :
      T (c • v) (c • w) = c ^ 2 • T v w := by
    calc
      T (c • v) (c • w) = (c • T v) (c • w) := by
        rw [T.map_smul]
      _ = c • T v (c • w) := by
        rw [smul_apply]
      _ = c • (c • T v w) := by rw [(T v).map_smul]
      _ = c ^ 2 • T v w := by
        rw [smul_smul]
        congr 1
        ring
  have hUnit : g.inner x X₀ X₀ = 1 := by
    dsimp only [X₀]
    calc
      g.inner x (a⁻¹ • X) (a⁻¹ • X) =
          a⁻¹ ^ 2 * g.inner x X X :=
        bilinear_smul (g.inner x) a⁻¹ X X
      _ = 1 := by
        rw [← ha_sq]
        field_simp [ha_ne]
  have hPerp₀ : ∀ i, g.inner x (e i) X₀ = 0 := by
    intro i
    dsimp only [X₀]
    have h := (g.inner x (e i)).map_smul a⁻¹ X
    simpa only [smul_eq_mul, hPerp i, mul_zero] using h
  have htrace :=
    ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
      (I := I) g x X₀ hUnit e hON hPerp₀
  have hcurv (i : Fin (Module.finrank ℝ E - 1)) :
      g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i) =
        a ^ 2 *
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X₀ X₀) (e i) := by
    calc
      g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i) =
          g.inner x
            (riemannOp (leviCivitaConnection (I := I) g) x (e i) (a • X₀) (a • X₀))
              (e i) := by rw [hX]
      _ = g.inner x
          (a ^ 2 • riemannOp (leviCivitaConnection (I := I) g) x (e i) X₀ X₀) (e i) := by
        exact congrArg (fun z : TangentSpace I x => g.inner x z (e i))
          (vector_bilinear_smul
            (riemannOp (leviCivitaConnection (I := I) g) x (e i)) a X₀ X₀)
      _ = a ^ 2 *
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X₀ X₀) (e i) := by
        rw [(g.inner x).map_smul, smul_apply, smul_eq_mul]
  have hric :
      ricciTensor (I := I) g x X X =
        a ^ 2 * ricciTensor (I := I) g x X₀ X₀ := by
    calc
      ricciTensor (I := I) g x X X =
          ricciTensor (I := I) g x (a • X₀) (a • X₀) := by rw [hX]
      _ = a ^ 2 * ricciTensor (I := I) g x X₀ X₀ :=
        bilinear_smul (ricciTensor (I := I) g x) a X₀ X₀
  calc
    (∑ i : Fin (Module.finrank ℝ E - 1),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X) (e i)) =
        ∑ i : Fin (Module.finrank ℝ E - 1), a ^ 2 *
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X₀ X₀) (e i) :=
      Finset.sum_congr rfl fun i _ => hcurv i
    _ = a ^ 2 *
        ∑ i : Fin (Module.finrank ℝ E - 1),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) X₀ X₀) (e i) := by
      rw [Finset.mul_sum]
    _ = a ^ 2 * ricciTensor (I := I) g x X₀ X₀ := by rw [htrace]
    _ = ricciTensor (I := I) g x X X := hric.symm

omit [SigmaCompactSpace M] in
theorem ricciLower_dim1
    (g : SmoothRiemannianMetric I M)
    (h1 : Module.finrank ℝ E = 1) :
    RicciBoundedBelow (I := I) g 0 := by
  classical
  intro x X
  simp only [zero_mul]
  by_cases hX : X = 0
  · subst X
    simp
  · have hPos : 0 < g.inner x X X := g.pos x X hX
    have hd0 : Module.finrank ℝ E - 1 = 0 := by omega
    let e : Fin (Module.finrank ℝ E - 1) → E :=
      fun i => Fin.elim0 (hd0 ▸ i)
    have hON :
        ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 := by
      intro i
      exact Fin.elim0 (hd0 ▸ i)
    have hPerp : ∀ i, g.inner x (e i) X = 0 := by
      intro i
      exact Fin.elim0 (hd0 ▸ i)
    have hsum :=
      ricci_eq_sum_perp (I := I) g x X hPos e hON hPerp
    have hempty :
        (∑ i : Fin (Module.finrank ℝ E - 1),
          g.inner x
            (riemannOp (leviCivitaConnection (I := I) g) x (e i) X X)
            (e i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Fin.elim0 (hd0 ▸ i)
    rw [hempty] at hsum
    exact hsum.le

omit [SigmaCompactSpace M] in
theorem sum_index_form_integrand_eval
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {L : ℝ} (uPrime : ℝ → E)
    (_huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (_hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L, g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve E)
    (_heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (_hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (_hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (_hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) L,
      (∑ i : Fin (Module.finrank ℝ E - 1),
          indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
        = (Module.finrank ℝ E - 1 : ℝ) * (Real.pi / L) ^ 2
              * Real.cos (Real.pi * t / L) ^ 2
            - Real.sin (Real.pi * t / L) ^ 2
                * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t) := by
  classical
  intro t ht
  set sinπL : ℝ := Real.sin (Real.pi * t / L) with hsinπL
  set cosπL : ℝ := Real.cos (Real.pi * t / L) with hcosπL
  set piOverL : ℝ := Real.pi / L with hpiOverL
  have h_weight_hasDeriv :
      HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / L))
        (piOverL * cosπL) t := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h_lin : HasDerivAt (fun s : ℝ => Real.pi * s) (Real.pi * 1) t :=
      hid.const_mul Real.pi
    have h_lin' : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using h_lin
    have hinner : HasDerivAt (fun s : ℝ => Real.pi * s / L) (Real.pi / L) t := by
      simpa [mul_div_assoc] using h_lin'.div_const L
    have hsin : HasDerivAt
        ((fun u => Real.sin u) ∘ (fun s : ℝ => Real.pi * s / L))
        (Real.cos (Real.pi * t / L) * (Real.pi / L)) t :=
      (Real.hasDerivAt_sin (Real.pi * t / L)).comp t hinner
    have hsin' : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / L))
        (Real.cos (Real.pi * t / L) * (Real.pi / L)) t := hsin
    have : Real.cos (Real.pi * t / L) * (Real.pi / L) = piOverL * cosπL := by
      simp [piOverL, cosπL, mul_comm]
    rw [this] at hsin'
    exact hsin'
  have h_gammaPrime : (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t :=
    _huPrimeEq t ht
  have h_nabla_V :
      ∀ i : Fin (Module.finrank ℝ E - 1),
        covDerivAlong (I := I) g γ
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t
          = (piOverL * cosπL) • (e i).toFun t := by
    intro i
    have h_weight_diff : DifferentiableAt ℝ (fun s : ℝ => Real.sin (Real.pi * s / L)) t :=
      h_weight_hasDeriv.differentiableAt
    have h_chartrep_diff :
        DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t :=
      _heDiff i t ht
    have h_leibniz :=
      ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ
        (fun s => Real.sin (Real.pi * s / L)) (e i).toFun t h_weight_diff h_chartrep_diff
    rw [_hParallel i t ht, smul_zero, add_zero, h_weight_hasDeriv.deriv] at h_leibniz
    exact h_leibniz
  have h_integrand_i :
      ∀ i : Fin (Module.finrank ℝ E - 1),
        indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t
        = (piOverL * cosπL) ^ 2
          - sinπL ^ 2 *
              g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t) (uPrime t) (uPrime t))
                ((e i).toFun t) := by
    intro i
    have h_ndV := h_nabla_V i
    have h_V_val :
        (SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t
          = sinπL • (e i).toFun t := by simp [sinπL]
    have h_inner_ND :
        g.inner (γ t)
            ((piOverL * cosπL) • (e i).toFun t)
            ((piOverL * cosπL) • (e i).toFun t)
          = (piOverL * cosπL) ^ 2 := by
      have hpull1 : g.inner (γ t) ((piOverL * cosπL) • (e i).toFun t)
            = (piOverL * cosπL) • g.inner (γ t) ((e i).toFun t) :=
        (g.inner (γ t)).map_smul (piOverL * cosπL) ((e i).toFun t)
      rw [hpull1]
      have : ((piOverL * cosπL) • g.inner (γ t) ((e i).toFun t))
              ((piOverL * cosπL) • (e i).toFun t)
            = (piOverL * cosπL) *
              (g.inner (γ t) ((e i).toFun t))
                ((piOverL * cosπL) • (e i).toFun t) := by
        with_unfolding_all rfl
      rw [this]
      have hpull2 :
          (g.inner (γ t) ((e i).toFun t)) ((piOverL * cosπL) • (e i).toFun t)
            = (piOverL * cosπL) *
              (g.inner (γ t) ((e i).toFun t)) ((e i).toFun t) := by
        have hms : (g.inner (γ t) ((e i).toFun t)) ((piOverL * cosπL) • (e i).toFun t)
            = (piOverL * cosπL) • (g.inner (γ t) ((e i).toFun t)) ((e i).toFun t) :=
          (g.inner (γ t) ((e i).toFun t)).map_smul (piOverL * cosπL) ((e i).toFun t)
        rw [hms]
        rw [smul_eq_mul]
      rw [hpull2]
      have hON_ii : g.inner (γ t) ((e i).toFun t) ((e i).toFun t) = 1 := by
        have := _hON t ht i i
        simpa using this
      rw [hON_ii]; ring
    have h_riem_pullout :
        riemannOp (leviCivitaConnection (I := I) g) (γ t)
            (sinπL • (e i).toFun t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          = sinπL •
            riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) := by
      have hsmul :
          riemannOp (leviCivitaConnection (I := I) g) (γ t)
              (sinπL • (e i).toFun t)
            = sinπL •
              riemannOp (leviCivitaConnection (I := I) g) (γ t) ((e i).toFun t) := by
        exact (riemannOp (leviCivitaConnection (I := I) g) (γ t)).map_smul sinπL
          ((e i).toFun t)
      rw [hsmul]
      simp [smul_apply]
    have h_gp : mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) = uPrime t := h_gammaPrime
    have h_inner_R :
        g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              (sinπL • (e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
            (sinπL • (e i).toFun t)
          = sinπL ^ 2 *
              g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t) (uPrime t) (uPrime t))
                ((e i).toFun t) := by
      rw [h_riem_pullout]
      have hL1 :
          g.inner (γ t)
              (sinπL • riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
            = sinπL • g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))) :=
        (g.inner (γ t)).map_smul sinπL _
      rw [hL1]
      have hR1 :
          (sinπL • g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
            (sinπL • (e i).toFun t)
            = sinπL *
              (g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t)
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              (sinπL • (e i).toFun t) := by
        with_unfolding_all rfl
      rw [hR1]
      have hR2 :
          (g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
            (sinπL • (e i).toFun t)
            = sinπL *
              (g.inner (γ t)
                (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                  ((e i).toFun t)
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                  (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              ((e i).toFun t) := by
        have hms : (g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              (sinπL • (e i).toFun t)
            = sinπL • (g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t)
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
                (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))))
              ((e i).toFun t) :=
          (g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t)
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))).map_smul sinπL ((e i).toFun t)
        rw [hms]
        rw [smul_eq_mul]
      rw [hR2, h_gp]
      ring
    simp only [indexFormIntegrand]
    rw [h_ndV, h_V_val, h_inner_ND, h_inner_R]
  have h_sum_split :
      ∑ i : Fin (Module.finrank ℝ E - 1),
        indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t
        = (∑ _i : Fin (Module.finrank ℝ E - 1), (piOverL * cosπL) ^ 2)
          - sinπL ^ 2 * ∑ i : Fin (Module.finrank ℝ E - 1),
            g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t) (uPrime t) (uPrime t))
              ((e i).toFun t) := by
    rw [show (∑ i : Fin (Module.finrank ℝ E - 1),
            indexFormIntegrand (I := I) g γ
              ((SectionAlongCurve.smulFun
                (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
              ((SectionAlongCurve.smulFun
                (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
          = ∑ i : Fin (Module.finrank ℝ E - 1),
              ((piOverL * cosπL) ^ 2
                - sinπL ^ 2 *
                  g.inner (γ t)
                    (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                      ((e i).toFun t) (uPrime t) (uPrime t))
                    ((e i).toFun t))
        from Finset.sum_congr rfl (fun i _ => h_integrand_i i)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h_unit : g.inner (γ t) (uPrime t) (uPrime t) = 1 := _hUnit t ht
  have h_ON_e : ∀ i j, g.inner (γ t) ((e i).toFun t) ((e j).toFun t)
      = if i = j then 1 else 0 := _hON t ht
  have h_perp_e : ∀ i, g.inner (γ t) ((e i).toFun t) (uPrime t) = 0 :=
    _hPerp t ht
  have h_trace :
      (∑ i : Fin (Module.finrank ℝ E - 1),
          g.inner (γ t)
            (riemannOp (leviCivitaConnection (I := I) g) (γ t)
              ((e i).toFun t) (uPrime t) (uPrime t))
            ((e i).toFun t))
        = ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t) :=
    ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame (I := I) g (γ t) (uPrime t)
      h_unit (fun i => (e i).toFun t) h_ON_e h_perp_e
  have hn_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_n_ge_one : 1 ≤ Module.finrank ℝ E := hn_pos
  have h_const_sum :
      (∑ _i : Fin (Module.finrank ℝ E - 1), (piOverL * cosπL) ^ 2)
        = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (piOverL * cosπL) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [h_sum_split, h_const_sum, h_trace]
  have h_cast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
      = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub h_n_ge_one, Nat.cast_one]
  rw [h_cast]
  ring

omit [SigmaCompactSpace M] in
theorem sum_index_form_frame_evaluation
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L : ℝ} (hL : 0 < L)
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L, g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    (hIntegrandSum : ∀ i : Fin (Module.finrank ℝ E - 1),
      IntervalIntegrable
        (fun t : ℝ => indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
        MeasureTheory.volume 0 L) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun))
      = ∫ t in (0 : ℝ)..L,
          ((Module.finrank ℝ E - 1 : ℝ) * (Real.pi / L) ^ 2
              * Real.cos (Real.pi * t / L) ^ 2
            - Real.sin (Real.pi * t / L) ^ 2
                * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t)) := by
  classical
  have hcont : ContDiffOn ℝ 1 (fun t : ℝ => Real.sin (Real.pi * t / L))
      (Set.Icc 0 L) := by
    apply ContDiff.contDiffOn
    fun_prop
  have hmain := sum_index_form_weighted_frame_eq_integral (I := I) g (γ := γ) hL
    uPrime huPrimeEq hUnit e heDiff hParallel hON hPerp
    (w := fun t : ℝ => Real.sin (Real.pi * t / L)) hcont hIntegrandSum
  rw [hmain]
  apply intervalIntegral.integral_congr
  intro t ht
  change (Module.finrank ℝ E - 1 : ℝ) *
        deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t ^ 2
      - Real.sin (Real.pi * t / L) ^ 2
          * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t) =
    (Module.finrank ℝ E - 1 : ℝ) * (Real.pi / L) ^ 2
        * Real.cos (Real.pi * t / L) ^ 2
      - Real.sin (Real.pi * t / L) ^ 2
          * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t)
  have hd : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / L))
      (Real.cos (Real.pi * t / L) * (Real.pi / L)) t := by
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * s / L) (Real.pi / L) t := by
      have h := (hasDerivAt_id t).const_mul Real.pi
      simpa [div_eq_mul_inv] using h.div_const L
    convert (Real.hasDerivAt_sin (Real.pi * t / L)).comp t hlin using 1
    ext s
    rfl
  have hderiv : deriv (fun s : ℝ => Real.sin (Real.pi * s / L)) t =
      (Real.pi / L) * Real.cos (Real.pi * t / L) := by
    rw [hd.deriv]
    ring
  rw [hderiv]
  ring

omit [SigmaCompactSpace M] in
theorem sum_index_form_bound_by_curvature_hypothesis
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L : ℝ} (hL : 0 < L)
    {K : ℝ}
    (hRic : RicciBoundedBelow (I := I) g ((Module.finrank ℝ E - 1 : ℝ) * K))
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L, g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    (hIntegrandSum : ∀ i : Fin (Module.finrank ℝ E - 1),
      IntervalIntegrable
        (fun t : ℝ => indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
        MeasureTheory.volume 0 L)
    (hRicIntegrable : IntervalIntegrable
      (fun t : ℝ => ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
      MeasureTheory.volume 0 L) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun))
      ≤ (Module.finrank ℝ E - 1 : ℝ) * (L / 2) * ((Real.pi / L) ^ 2 - K) := by
  classical
  have hEval := sum_index_form_frame_evaluation (I := I) g γ hL uPrime huPrimeEq
    hUnit e heDiff hParallel hON hPerp hIntegrandSum
  rw [hEval]
  let a : ℝ := Real.pi / L
  have hsin_cont : Continuous (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2) := by
    fun_prop
  have hq_int : IntervalIntegrable
      (fun t : ℝ => (Module.finrank ℝ E - 1 : ℝ) * a ^ 2
        + ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
      MeasureTheory.volume 0 L := by
    exact (continuous_const.intervalIntegrable 0 L).add hRicIntegrable
  have hq_lower : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (Module.finrank ℝ E - 1 : ℝ) * (a ^ 2 + K) ≤
        (Module.finrank ℝ E - 1 : ℝ) * a ^ 2
          + ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t) := by
    intro t ht
    have hRicAt := hRic (γ t) (uPrime t)
    have hUnit_t : g.inner (γ t) (uPrime t) (uPrime t) = 1 := hUnit t ht
    rw [hUnit_t, mul_one] at hRicAt
    nlinarith
  have hsinBound := interval_integral_sin_sq_mul_ge (L := L)
    (K := (Module.finrank ℝ E - 1 : ℝ) * (a ^ 2 + K)) hL hq_int hq_lower
  have hIntEq :
      (∫ t in (0 : ℝ)..L,
        ((Module.finrank ℝ E - 1 : ℝ) * a ^ 2
              * Real.cos (Real.pi * t / L) ^ 2
            - Real.sin (Real.pi * t / L) ^ 2
                * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))) =
      ∫ t in (0 : ℝ)..L,
        ((Module.finrank ℝ E - 1 : ℝ) * a ^ 2
          - Real.sin (Real.pi * t / L) ^ 2 *
              ((Module.finrank ℝ E - 1 : ℝ) * a ^ 2
                + ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change (Module.finrank ℝ E - 1 : ℝ) * a ^ 2
          * Real.cos (Real.pi * t / L) ^ 2
        - Real.sin (Real.pi * t / L) ^ 2
            * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t) =
      (Module.finrank ℝ E - 1 : ℝ) * a ^ 2
        - Real.sin (Real.pi * t / L) ^ 2 *
            ((Module.finrank ℝ E - 1 : ℝ) * a ^ 2
              + ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
    have htrig := Real.sin_sq_add_cos_sq (Real.pi * t / L)
    have hcos : Real.cos (Real.pi * t / L) ^ 2 =
        1 - Real.sin (Real.pi * t / L) ^ 2 := by linarith
    rw [hcos]
    ring
  rw [hIntEq]
  have hconst_int : IntervalIntegrable
      (fun _t : ℝ => (Module.finrank ℝ E - 1 : ℝ) * a ^ 2)
      MeasureTheory.volume 0 L :=
    continuous_const.intervalIntegrable 0 L
  have hsinq_int : IntervalIntegrable
      (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2 *
        ((Module.finrank ℝ E - 1 : ℝ) * a ^ 2
          + ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t)))
      MeasureTheory.volume 0 L :=
    hq_int.continuousOn_mul hsin_cont.continuousOn
  rw [intervalIntegral.integral_sub hconst_int hsinq_int,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem bonnet_myers_length_le_of_ricci_bound
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L : ℝ} (hL : 0 < L)
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) {K : ℝ}
    (hK : 0 < K)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g ((Module.finrank ℝ E - 1 : ℝ) * K))
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L, g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve E)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    (hIntegrandSum : ∀ i : Fin (Module.finrank ℝ E - 1),
      IntervalIntegrable
        (fun t : ℝ => indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
        MeasureTheory.volume 0 L)
    (hRicIntegrable : IntervalIntegrable
      (fun t : ℝ => ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
      MeasureTheory.volume 0 L)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Set.Icc 0 L) →
      η 0 = γ 0 → η L = γ L →
      Variation.Curve.arcLength (I := I) g γ 0 L ≤ Variation.Curve.arcLength (I := I) g η 0 L)
    (hVbundle : ∀ i : Fin (Module.finrank ℝ E - 1),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
        (fun t : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)))) :
    L ≤ Real.pi / Real.sqrt K := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  by_contra hcontra
  rw [not_le] at hcontra
  have h_pi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h_sqrtK_pos : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr hK
  have h_piOverL_pos : (0 : ℝ) < Real.pi / L := div_pos h_pi_pos hL
  have h_nm1_ge_one : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have h_nm1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by linarith
  have h_piOverL_lt_sqrtK : Real.pi / L < Real.sqrt K := by
    rw [div_lt_iff₀ h_sqrtK_pos] at hcontra
    rw [div_lt_iff₀ hL]
    linarith
  have h_sq_lt_K : (Real.pi / L) ^ 2 < K := by
    have h_nonneg : (0 : ℝ) ≤ Real.pi / L := le_of_lt h_piOverL_pos
    have h_sqrtK_nonneg : (0 : ℝ) ≤ Real.sqrt K := le_of_lt h_sqrtK_pos
    have h_sq : (Real.pi / L) ^ 2 < (Real.sqrt K) ^ 2 := by
      have := mul_self_lt_mul_self h_nonneg h_piOverL_lt_sqrtK
      simpa [sq] using this
    rw [Real.sq_sqrt (le_of_lt hK)] at h_sq
    exact h_sq
  have h_upper :
      (∑ i : Fin (Module.finrank ℝ E - 1),
          indexForm (I := I) g γ 0 L
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun))
        ≤ (Module.finrank ℝ E - 1 : ℝ) * (L / 2)
            * ((Real.pi / L) ^ 2 - K) :=
    sum_index_form_bound_by_curvature_hypothesis (I := I) g γ hL
      hRic uPrime huPrimeEq hUnit e heDiff hParallel hON hPerp
      hIntegrandSum hRicIntegrable
  have h_each_nonneg : ∀ i : Fin (Module.finrank ℝ E - 1),
      0 ≤ indexForm (I := I) g γ 0 L
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) := by
    intro i
    have hUnit_mfd : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1 := by
      intro t ht
      rw [huPrimeEq t ht]
      exact hUnit t ht
    have hVperp : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 0 := by
      intro t ht
      rw [huPrimeEq t ht, SectionAlongCurve.smulFun_toFun]
      rw [show (g.inner (γ t)) (Real.sin (Real.pi * t / L) • (e i).toFun t)
            = Real.sin (Real.pi * t / L) • (g.inner (γ t)) ((e i).toFun t) from
          map_smul (g.inner (γ t)) _ _]
      with_unfolding_all
        change Real.sin (Real.pi * t / L) *
          g.inner (γ t) ((e i).toFun t) (uPrime t) = 0
        rw [hPerp t ht i, mul_zero]
    refine indexForm_nonneg_of_minimising_geodesic
      (I := I) g γ L
      (fun t => (SectionAlongCurve.smulFun
        (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun t)
      hL.le (hVbundle i) hgeo hmin hUnit_mfd hVperp ?_ ?_
    · simp [SectionAlongCurve.smulFun_toFun, Real.sin_zero]
    · have hL_ne : L ≠ 0 := ne_of_gt hL
      have h_arg : Real.pi * L / L = Real.pi := by field_simp
      simp [SectionAlongCurve.smulFun_toFun, h_arg, Real.sin_pi]
  have h_sum_nonneg :
      (0 : ℝ) ≤ ∑ i : Fin (Module.finrank ℝ E - 1),
          indexForm (I := I) g γ 0 L
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) :=
    Finset.sum_nonneg (fun i _ => h_each_nonneg i)
  have h_L_half_pos : (0 : ℝ) < L / 2 := by linarith
  have h_diff_neg : (Real.pi / L) ^ 2 - K < 0 := by linarith
  have h_upper_strict_neg :
      (Module.finrank ℝ E - 1 : ℝ) * (L / 2) * ((Real.pi / L) ^ 2 - K) < 0 := by
    have h_prod1_pos : (0 : ℝ) < (Module.finrank ℝ E - 1 : ℝ) * (L / 2) :=
      mul_pos h_nm1_pos h_L_half_pos
    exact mul_neg_of_pos_of_neg h_prod1_pos h_diff_neg
  linarith [h_sum_nonneg, h_upper, h_upper_strict_neg]




end DifferentialGeometry.Geometry.Comparison.BonnetMyers

end

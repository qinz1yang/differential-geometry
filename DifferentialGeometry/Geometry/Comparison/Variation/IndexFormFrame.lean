module

public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

@[expose] public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set intervalIntegral
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

attribute [local instance] DifferentialGeometry.Geometry.Riemannian.Variation.leviCivitaConnection_isContMDiff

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
  simp only [DifferentialGeometry.Geometry.Connection.LeviCivita_eq_leviCivitaConnection]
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
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ)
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
        indexFormIntegrand (I := I) g γ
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
    have hkey := covDerivAlong_smulFun (I := I) g γ w (e i).toFun t
      hw (heDiff i t ht)
    rwa [hParallel i t ht, smul_zero, add_zero] at hkey
  have h_integrand_i : ∀ i : Fin (Module.finrank ℝ E - 1),
      indexFormIntegrand (I := I) g γ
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
    delta indexFormIntegrand
    dsimp only
    rw [h_ndV, h_V_val, h_inner_ND, h_inner_R]
  have h_sum_split :
      ∑ i : Fin (Module.finrank ℝ E - 1),
        indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun w (e i)).toFun)
            ((SectionAlongCurve.smulFun w (e i)).toFun) t
        = (∑ _i : Fin (Module.finrank ℝ E - 1), (deriv w t) ^ 2)
          - w t ^ 2 * ∑ i : Fin (Module.finrank ℝ E - 1),
            g.inner (γ t)
              (riemannOp (leviCivitaConnection (I := I) g) (γ t)
                ((e i).toFun t) (uPrime t) (uPrime t))
              ((e i).toFun t) := by
    rw [show (∑ i : Fin (Module.finrank ℝ E - 1),
            indexFormIntegrand (I := I) g γ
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
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ)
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
        (fun t : ℝ => indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) t)
        MeasureTheory.volume 0 L) :
    (∑ i : Fin (Module.finrank ℝ E - 1),
        indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun))
      = ∫ t in (0 : ℝ)..L,
          ((Module.finrank ℝ E - 1 : ℝ) * (deriv w t) ^ 2
            - w t ^ 2 * ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t)) := by
  classical
  have hIF : ∀ i : Fin (Module.finrank ℝ E - 1),
      indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) =
        ∫ t in (0 : ℝ)..L,
          indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun w (e i)).toFun)
            ((SectionAlongCurve.smulFun w (e i)).toFun) t := by
    intro i
    exact indexForm_eq_intervalIntegral (I := I) g γ 0 L _ _
  have hSumEq :
      (∑ i : Fin (Module.finrank ℝ E - 1),
        indexForm (I := I) g γ 0 L
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun)) =
      ∫ t in (0 : ℝ)..L,
        ∑ i : Fin (Module.finrank ℝ E - 1),
          indexFormIntegrand (I := I) g γ
            ((SectionAlongCurve.smulFun w (e i)).toFun)
            ((SectionAlongCurve.smulFun w (e i)).toFun) t := by
    rw [show (∑ i : Fin (Module.finrank ℝ E - 1),
              indexForm (I := I) g γ 0 L
                ((SectionAlongCurve.smulFun w (e i)).toFun)
                ((SectionAlongCurve.smulFun w (e i)).toFun))
            = ∑ i : Fin (Module.finrank ℝ E - 1),
              ∫ t in (0 : ℝ)..L,
                indexFormIntegrand (I := I) g γ
                  ((SectionAlongCurve.smulFun w (e i)).toFun)
                  ((SectionAlongCurve.smulFun w (e i)).toFun) t
        from Finset.sum_congr rfl (fun i _ => hIF i)]
    exact (intervalIntegral.integral_finsetSum
      (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E - 1))))
      (f := fun i t =>
        indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun w (e i)).toFun)
          ((SectionAlongCurve.smulFun w (e i)).toFun) t)
      (fun i _ => hIntegrandSum i)).symm
  rw [hSumEq]
  refine intervalIntegral.integral_congr_Ioo_of_le hL.le ?_
  intro t ht
  exact sum_index_form_integrand_weighted (I := I) g γ uPrime huPrimeEq
    hUnit e heDiff hParallel hON hPerp (show t ∈ Set.Icc 0 L from ⟨ht.1.le, ht.2.le⟩)
    (hw.differentiableOn_one.differentiableAt (Icc_mem_nhds ht.1 ht.2))

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end

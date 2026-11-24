module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.ProductCollapse

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace AddCircle

private theorem dist_coe_coe_eq_abs_sub_round {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    dist (a : AddCircle l) (b : AddCircle l) =
      |a - b - round ((a - b) / l) * l| := by
  rw [dist_eq_norm, ← coe_sub]
  set k : ℤ := round ((a - b) / l) with hk
  have h1 : |(a - b) - k * l| ≤ l / 2 := by
    have hr := abs_sub_round ((a - b) / l)
    have e : (a - b) - k * l = ((a - b) / l - k) * l := by
      rw [hk]
      field_simp
    rw [e, abs_mul, abs_of_pos hl]
    nlinarith
  have hkl : ((k * l : ℝ) : AddCircle l) = 0 := by
    rw [show k * l = k • l by rw [zsmul_eq_mul]]
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have h2 : ((a - b : ℝ) : AddCircle l) = (((a - b) - k * l : ℝ) : AddCircle l) := by
    have h3 : ((a - b : ℝ) : AddCircle l) =
        ((((a - b) - k * l) + k * l : ℝ) : AddCircle l) := by
      congr 1
      ring
    rw [h3, AddCircle.coe_add, hkl, add_zero]
  rw [h2]
  exact (AddCircle.norm_coe_eq_abs_iff l hl.ne').mpr (by rwa [abs_of_pos hl])

private theorem abs_sub_round_le_abs_sub_int (u : ℝ) (n : ℤ) :
    |u - round u| ≤ |u - n| := by
  set k : ℤ := round u with hk
  have hd : |u - k| ≤ 1 / 2 := by
    simpa [hk] using abs_sub_round u
  by_cases hn : n = k
  · subst hn
    simp
  · have hm : (1 : ℝ) ≤ |((k - n : ℤ) : ℝ)| := by
      have hz : (1 : ℤ) ≤ |k - n| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hn))
      exact_mod_cast hz
    have h' := abs_sub_abs_le_abs_sub (((k - n : ℤ) : ℝ)) (-(u - k))
    have h1 : |((k - n : ℤ) : ℝ)| - |u - k| ≤ |u - n| := by
      have e : |((k - n : ℤ) : ℝ) - (-(u - k))| = |u - n| := by
        congr 1
        push_cast
        ring
      rw [e] at h'
      simpa only [abs_neg] using h'
    nlinarith

theorem sq_sub_round_le {l : ℝ} (hl : 0 < l) (a b : ℝ) (n : ℤ) :
    (a - b - round ((a - b) / l) * l) ^ 2 ≤ (a - b - n * l) ^ 2 := by
  have h := abs_sub_round_le_abs_sub_int ((a - b) / l) n
  have e1 : a - b - round ((a - b) / l) * l =
      ((a - b) / l - round ((a - b) / l)) * l := by
    field_simp
  have e2 : a - b - n * l = ((a - b) / l - n) * l := by
    field_simp
  have hmul : |a - b - round ((a - b) / l) * l| ≤ |a - b - n * l| := by
    rw [e1, e2, abs_mul, abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_right h hl.le
  exact (sq_le_sq).mpr hmul

end AddCircle

namespace WithLp

end WithLp

namespace DifferentialGeometry.Geometry.Metric

theorem dist_prod_circle_eq_iInf {Z : Type*} [MetricSpace Z] {l : ℝ} (hl : 0 < l)
    (z z' : Z) (t s : ℝ) :
    dist (WithLp.toLp 2 (z, (t : AddCircle l)))
      (WithLp.toLp 2 (z', (s : AddCircle l))) =
      ⨅ n : ℤ, Real.sqrt (dist z z' ^ 2 + (t - s - n * l) ^ 2) := by
  have hdist : dist (WithLp.toLp 2 (z, (t : AddCircle l)))
      (WithLp.toLp 2 (z', (s : AddCircle l))) =
      Real.sqrt (dist z z' ^ 2 +
        dist (t : AddCircle l) (s : AddCircle l) ^ 2) := by
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, WithLp.toLp_fst, WithLp.toLp_snd] using
      (WithLp.prod_dist_eq_add (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal)
        (WithLp.toLp 2 (z, (t : AddCircle l))) (WithLp.toLp 2 (z', (s : AddCircle l))))
  rw [hdist]
  rw [AddCircle.dist_coe_coe_eq_abs_sub_round hl, sq_abs]
  have hbdd : BddBelow (Set.range fun n : ℤ =>
      Real.sqrt (dist z z' ^ 2 + (t - s - n * l) ^ 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine le_antisymm ?_ (ciInf_le hbdd (round ((t - s) / l)))
  · refine le_ciInf fun n => ?_
    refine Real.sqrt_le_sqrt ?_
    exact add_le_add (le_refl (dist z z' ^ 2)) (AddCircle.sq_sub_round_le hl t s n)

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric

theorem dist_eq_iInf_of_covering_cylinder {X Z Y : Type*} [MetricSpace X]
    {l : ℝ} (dZ : Z → Z → ℝ) (dY : Y → Y → ℝ)
    (fst : X → Z) (snd : X → ℝ) (mk : Z → ℝ → X) (cover : X → Y)
    (hmk_fst : ∀ z t, fst (mk z t) = z)
    (hmk_snd : ∀ z t, snd (mk z t) = t)
    (hmk : ∀ x, mk (fst x) (snd x) = x)
    (hdistX : ∀ x y, dist x y =
      Real.sqrt (dZ (fst x) (fst y) ^ 2 + (snd x - snd y) ^ 2))
    (hcover : ∀ x y, cover x = cover y ↔
      fst x = fst y ∧ ∃ n : ℤ, snd y = snd x + n * l)
    (hdist : ∀ x y, dY (cover x) (cover y) =
      ⨅ y' : {y' : X // cover y' = cover y}, dist x y'.val)
    (x x' : X) :
    dY (cover x) (cover x') =
      ⨅ n : ℤ, Real.sqrt (dZ (fst x) (fst x') ^ 2 +
        (snd x - snd x' - n * l) ^ 2) := by
  rw [hdist]
  let point := x'
  let f : ℤ → X := fun n => mk (fst point) (snd point + n * l)
  have hf_fst : ∀ n : ℤ, fst (f n) = fst point := fun n => hmk_fst _ _
  have hf_snd : ∀ n : ℤ, snd (f n) = snd point + n * l := fun n => hmk_snd _ _
  have hf_mem : ∀ n : ℤ, cover point = cover (f n) := by
    intro n
    rw [hcover]
    exact ⟨(hf_fst n).symm, ⟨n, hf_snd n⟩⟩
  let g : ℤ → {y' : X // cover y' = cover point} :=
    fun n => ⟨f n, (hf_mem n).symm⟩
  have hg_surj : ∀ y : {y' : X // cover y' = cover point}, ∃ n : ℤ, g n = y := by
    intro y
    obtain ⟨h1, n, hn⟩ := (hcover y.val point).mp y.property
    have hy : y.val = f (-n) := by
      calc
        y.val = mk (fst y.val) (snd y.val) := (hmk y.val).symm
        _ = mk (fst point) (snd point + ((-n : ℤ) : ℝ) * l) := by
          rw [h1]
          congr 1
          push_cast
          linarith
    refine ⟨-n, Subtype.ext ?_⟩
    exact hy.symm
  have hbdd_sub : BddBelow (Set.range fun y :
      {y' : X // cover y' = cover point} => dist x y.val) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩
  have hbdd_int : BddBelow (Set.range fun n : ℤ => dist x (f n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have hne : Nonempty {y' : X // cover y' = cover point} := ⟨g 0⟩
  have hsub : (⨅ y : {y' : X // cover y' = cover point}, dist x y.val) =
      ⨅ n : ℤ, dist x (f n) := by
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun n => ?_
      exact ciInf_le hbdd_sub (g n)
    · refine @le_ciInf ℝ {y' : X // cover y' = cover point} _ hne _ _ ?_
      intro y
      obtain ⟨n, rfl⟩ := hg_surj y
      exact ciInf_le hbdd_int n
  rw [hsub]
  have hdist_n : ∀ n : ℤ, dist x (f n) =
      Real.sqrt (dZ (fst x) (fst x') ^ 2 + (snd x - snd x' - n * l) ^ 2) := by
    intro n
    rw [hdistX x (f n), hf_fst, hf_snd]
    have harg : dZ (fst x) (fst point) ^ 2 +
        (snd x - (snd point + n * l)) ^ 2 =
        dZ (fst x) (fst x') ^ 2 + (snd x - snd x' - n * l) ^ 2 := by
      simp only [point]
      ring
    rw [harg]
  simp_rw [hdist_n]

end DifferentialGeometry.Geometry.Metric

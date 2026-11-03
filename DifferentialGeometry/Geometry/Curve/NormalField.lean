module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Int.Units
public import DifferentialGeometry.Geometry.Metric.TangentScaling

@[expose] public section

noncomputable section

open Bundle Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private theorem continuousOn_scaleSection {s : Set ℝ} {b : ℝ → M} {ξ : ℝ → E}
    (hξ : ContinuousOn (fun t => (⟨b t, ξ t⟩ : TangentBundle I M)) s) (c : ℝ) :
    ContinuousOn (fun t => (⟨b t, c • ξ t⟩ : TangentBundle I M)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hξ ⊢
  have h := continuous_tangent_smul (I := I) (M := M) (a := fun _ : s => c) continuous_const hξ
  change Continuous (fun x : s => (⟨b x, c • ξ x⟩ : TangentBundle I M))
  exact h

private def holonomyCoeff (σ : ℤˣ) (k : ℤ) : ℝ :=
  (((σ ^ k : ℤˣ) : ℤ) : ℝ)

private theorem holonomyCoeff_zero (σ : ℤˣ) : holonomyCoeff σ 0 = 1 := by
  simp only [holonomyCoeff, zpow_zero, Units.val_one, Int.cast_one]

private theorem holonomyCoeff_succ (σ : ℤˣ) (k : ℤ) :
    holonomyCoeff σ (k + 1) = holonomyCoeff σ k * ((σ : ℤ) : ℝ) := by
  simp only [holonomyCoeff, zpow_add_one, Units.val_mul, Int.cast_mul]

private theorem holonomyCoeff_mul_self (σ : ℤˣ) (k : ℤ) :
    holonomyCoeff σ k * holonomyCoeff σ k = 1 := by
  rcases Int.units_eq_one_or (σ ^ k) with h | h
  · simp only [holonomyCoeff, h, Units.val_one, Int.cast_one, mul_one]
  · simp only [holonomyCoeff, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    norm_num

private theorem holonomyCoeff_eq_one_or_neg_one (σ : ℤˣ) (k : ℤ) :
    holonomyCoeff σ k = 1 ∨ holonomyCoeff σ k = -1 := by
  rcases Int.units_eq_one_or (σ ^ k) with h | h
  · left; simp only [holonomyCoeff, h, Units.val_one, Int.cast_one]
  · right; simp only [holonomyCoeff, h, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]

omit [TopologicalSpace M] in
private theorem periodic_add_int_mul {b : ℝ → M} {ℓ : ℝ}
    (hb : ∀ t, b (t + ℓ) = b t) (t : ℝ) (n : ℤ) :
    b (t + n * ℓ) = b t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have e : t + (((k : ℤ) + 1 : ℤ) : ℝ) * ℓ = (t + ((k : ℤ) : ℝ) * ℓ) + ℓ := by
      push_cast; ring
    rw [e, hb, ih]
  | pred k ih =>
    have e : t + ((-(k : ℤ) : ℤ) : ℝ) * ℓ = (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * ℓ) + ℓ := by
      push_cast; ring
    rw [← ih, e, hb]

omit [TopologicalSpace M] in
private theorem periodic_sub_int_mul {b : ℝ → M} {ℓ : ℝ}
    (hb : ∀ t, b (t + ℓ) = b t) (t : ℝ) (k : ℤ) :
    b (t - k * ℓ) = b t := by
  have h := periodic_add_int_mul hb (t - k * ℓ) k
  rw [sub_add_cancel] at h
  exact h.symm

private theorem periodic_sub_int_mul_fun {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {ℓ : ℝ}
    (hB : ∀ t, B (t + ℓ) = B t) (t : ℝ) (k : ℤ) :
    B (t - k * ℓ) = B t := by
  have h := periodic_add_int_mul hB (t - k * ℓ) k
  rw [sub_add_cancel] at h
  exact h.symm

omit [NormedAddCommGroup E] in
private theorem periodic_sub_int_mul_vec {T : ℝ → E} {ℓ : ℝ}
    (hT : ∀ t, T (t + ℓ) = T t) (t : ℝ) (k : ℤ) :
    T (t - k * ℓ) = T t := by
  have h := periodic_add_int_mul hT (t - k * ℓ) k
  rw [sub_add_cancel] at h
  exact h.symm

private theorem sub_floor_mul_mem_Icc {ℓ t : ℝ} (hℓ : 0 < ℓ) :
    t - (⌊t / ℓ⌋ : ℤ) * ℓ ∈ Icc 0 ℓ := by
  constructor
  · have h : ((⌊t / ℓ⌋ : ℤ) : ℝ) ≤ t / ℓ := Int.floor_le _
    have := (le_div_iff₀ hℓ).mp h
    linarith
  · have h : t / ℓ < ((⌊t / ℓ⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ hℓ).mp h
    linarith

theorem exists_unit_normal_of_closed_curve
    {b : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ) (hb : ∀ t, b (t + ℓ) = b t)
    {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ t, B (t + ℓ) = B t)
    {T : ℝ → E} (hT : ∀ t, T (t + ℓ) = T t)
    {ξ : ℝ → E}
    (hξc : ContinuousOn (fun t => (⟨b t, ξ t⟩ : TangentBundle I M)) (Icc 0 ℓ))
    (hξunit : ∀ t ∈ Icc 0 ℓ, B t (ξ t) (ξ t) = 1)
    (hξorth : ∀ t ∈ Icc 0 ℓ, B t (ξ t) (T t) = 0)
    {σ : ℤˣ} (hσ : ξ ℓ = (((σ : ℤ) : ℝ)) • ξ 0) :
    ∃ ν : ℝ → E,
      Continuous (fun t => (⟨b t, ν t⟩ : TangentBundle I M)) ∧
      (∀ t, B t (ν t) (ν t) = 1) ∧
      (∀ t, B t (ν t) (T t) = 0) ∧
      (∀ t, ν (t + ℓ) = (((σ : ℤ) : ℝ)) • ν t) := by
  let ν : ℝ → E := fun t => holonomyCoeff σ ⌊t / ℓ⌋ • ξ (t - ⌊t / ℓ⌋ * ℓ)
  have hpiece : ∀ (k : ℤ) (t : ℝ), t ∈ Icc ((k : ℝ) * ℓ) (k * ℓ + ℓ) →
      ν t = holonomyCoeff σ k • ξ (t - k * ℓ) := by
    intro k t ht
    rcases eq_or_lt_of_le ht.2 with htop | hlt
    · have hfl : ⌊t / ℓ⌋ = k + 1 := by
        rw [Int.floor_eq_iff, htop]
        constructor
        · rw [le_div_iff₀ hℓ]; push_cast; linarith
        · rw [div_lt_iff₀ hℓ]; push_cast; linarith
      have h1 : t - ((k + 1 : ℤ) : ℝ) * ℓ = 0 := by rw [htop]; push_cast; ring
      have h2 : t - (k : ℝ) * ℓ = ℓ := by rw [htop]; ring
      simp only [ν]
      rw [hfl, h1, h2, hσ, holonomyCoeff_succ, smul_smul]
    · have hfl : ⌊t / ℓ⌋ = k := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hℓ]; exact ht.1
        · rw [div_lt_iff₀ hℓ]; linarith
      simp only [ν]
      rw [hfl]
  have hpiece_cont : ∀ k : ℤ, ContinuousOn
      (fun t => (⟨b t, holonomyCoeff σ k • ξ (t - k * ℓ)⟩ : TangentBundle I M))
      (Icc ((k : ℝ) * ℓ) (k * ℓ + ℓ)) := by
    intro k
    have hmaps : MapsTo (fun t : ℝ => t - k * ℓ) (Icc ((k : ℝ) * ℓ) (k * ℓ + ℓ)) (Icc 0 ℓ) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsec : ContinuousOn (fun t => (⟨b t, ξ (t - k * ℓ)⟩ : TangentBundle I M))
        (Icc ((k : ℝ) * ℓ) (k * ℓ + ℓ)) := by
      refine (hξc.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr ?_
      intro t ht
      exact Eq.rec (motive := fun x _ =>
        (⟨b t, ξ (t - k * ℓ)⟩ : TangentBundle I M) =
          ⟨x, ξ (t - k * ℓ)⟩) rfl (periodic_sub_int_mul hb t k).symm
    exact continuousOn_scaleSection hsec (holonomyCoeff σ k)
  have hcont : Continuous (fun t => (⟨b t, ν t⟩ : TangentBundle I M)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    set k : ℤ := ⌊t / ℓ⌋ with hkdef
    have h1 : (k : ℝ) * ℓ ≤ t := by
      have hk : (k : ℝ) ≤ t / ℓ := by rw [hkdef]; exact Int.floor_le _
      exact (le_div_iff₀ hℓ).mp hk
    have h2 : t < (k : ℝ) * ℓ + ℓ := by
      have hk : t / ℓ < (k : ℝ) + 1 := by rw [hkdef]; exact Int.lt_floor_add_one _
      have := (div_lt_iff₀ hℓ).mp hk
      linarith
    have hk1 : ((k - 1 : ℤ) : ℝ) * ℓ + ℓ = (k : ℝ) * ℓ := by push_cast; ring
    have hcont_k : ContinuousOn (fun t => (⟨b t, ν t⟩ : TangentBundle I M))
        (Icc ((k : ℝ) * ℓ) (k * ℓ + ℓ)) :=
      (hpiece_cont k).congr fun u hu => by rw [hpiece k u hu]
    have hcont_prev : ContinuousOn (fun t => (⟨b t, ν t⟩ : TangentBundle I M))
        (Icc (((k - 1 : ℤ) : ℝ) * ℓ) (((k - 1 : ℤ) : ℝ) * ℓ + ℓ)) :=
      (hpiece_cont (k - 1)).congr fun u hu => by rw [hpiece (k - 1) u hu]
    have hunion : ContinuousOn (fun t => (⟨b t, ν t⟩ : TangentBundle I M))
        (Icc (((k - 1 : ℤ) : ℝ) * ℓ) (((k - 1 : ℤ) : ℝ) * ℓ + ℓ) ∪
          Icc ((k : ℝ) * ℓ) (k * ℓ + ℓ)) :=
      hcont_prev.union_of_isClosed hcont_k isClosed_Icc isClosed_Icc
    refine hunion.continuousAt (mem_of_superset (Icc_mem_nhds
      (a := ((k - 1 : ℤ) : ℝ) * ℓ) (b := (k : ℝ) * ℓ + ℓ) ?_ h2) ?_)
    · have : ((k - 1 : ℤ) : ℝ) * ℓ = (k : ℝ) * ℓ - ℓ := by push_cast; ring
      rw [this]; linarith
    · intro τ hτ
      rcases le_total τ ((k : ℝ) * ℓ) with h | h
      · exact Or.inl ⟨hτ.1, by rw [hk1]; exact h⟩
      · exact Or.inr ⟨h, hτ.2⟩
  have hperiod : ∀ t, ν (t + ℓ) = (((σ : ℤ) : ℝ)) • ν t := by
    intro t
    set k : ℤ := ⌊t / ℓ⌋ with hkdef
    have hfl : ⌊(t + ℓ) / ℓ⌋ = k + 1 := by
      rw [show (t + ℓ) / ℓ = t / ℓ + ((1 : ℤ) : ℝ) by
        rw [add_div, div_self hℓ.ne']; norm_num]
      rw [Int.floor_add_intCast, ← hkdef]
    have harg : t + ℓ - ((k + 1 : ℤ) : ℝ) * ℓ = t - (k : ℝ) * ℓ := by push_cast; ring
    have hνt : ν t = holonomyCoeff σ k • ξ (t - k * ℓ) := by
      simp only [ν]
      rw [← hkdef]
    have hνtp : ν (t + ℓ) = holonomyCoeff σ (k + 1) • ξ (t - k * ℓ) := by
      simp only [ν]
      rw [hfl, harg]
    rw [hνtp, hνt, holonomyCoeff_succ, smul_smul]
    congr 1
    ring
  have hunit : ∀ t, B t (ν t) (ν t) = 1 := by
    intro t
    set k : ℤ := ⌊t / ℓ⌋ with hkdef
    have harg : t - k * ℓ ∈ Icc 0 ℓ := by
      simpa only [hkdef] using sub_floor_mul_mem_Icc (ℓ := ℓ) (t := t) hℓ
    have hνt : ν t = holonomyCoeff σ k • ξ (t - k * ℓ) := by
      simp only [ν]
      rw [← hkdef]
    have hBt : B t = B (t - k * ℓ) := (periodic_sub_int_mul_fun hB t k).symm
    rw [hνt, hBt]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hξunit (t - k * ℓ) harg, mul_one]
    exact holonomyCoeff_mul_self σ k
  have horth : ∀ t, B t (ν t) (T t) = 0 := by
    intro t
    set k : ℤ := ⌊t / ℓ⌋ with hkdef
    have harg : t - k * ℓ ∈ Icc 0 ℓ := by
      simpa only [hkdef] using sub_floor_mul_mem_Icc (ℓ := ℓ) (t := t) hℓ
    have hνt : ν t = holonomyCoeff σ k • ξ (t - k * ℓ) := by
      simp only [ν]
      rw [← hkdef]
    have hBt : B t = B (t - k * ℓ) := (periodic_sub_int_mul_fun hB t k).symm
    have hTt : T t = T (t - k * ℓ) := (periodic_sub_int_mul_vec hT t k).symm
    rw [hνt, hBt, hTt]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hξorth (t - k * ℓ) harg, mul_zero]
  exact ⟨ν, hcont, hunit, horth, hperiod⟩

end DifferentialGeometry.Geometry

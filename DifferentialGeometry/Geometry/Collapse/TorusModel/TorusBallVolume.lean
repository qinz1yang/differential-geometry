module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Geometry.Collapse.TorusModel.LatticeTorusEll
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def torBox (x : E3) (s : Fin 3 → ℝ) : Set E3 :=
  {y : E3 | ∀ i, x i - s i / 2 ≤ y i ∧ y i ≤ x i + s i / 2}

theorem volume_box (x : E3) (s : Fin 3 → ℝ) :
    (volume : Measure E3) (torBox x s) =
      ENNReal.ofReal (s 0) * ENNReal.ofReal (s 1) * ENNReal.ofReal (s 2) := by
  have h : torBox x s = (WithLp.ofLp : E3 → (Fin 3 → ℝ)) ⁻¹'
      Set.Icc (fun i => x i - s i / 2) (fun i => x i + s i / 2) := by
    ext y
    simp [torBox, Pi.le_def, forall_and]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_three]
  have e : ∀ i, x i + s i / 2 - (x i - s i / 2) = s i := fun i => by ring
  simp only [e]

theorem isCompact_torBox (x : E3) (s : Fin 3 → ℝ) : IsCompact (torBox x s) := by
  have h : torBox x s = (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ''
      Set.Icc (fun i => x i - s i / 2) (fun i => x i + s i / 2) := by
    ext y
    constructor
    · intro hy
      exact ⟨WithLp.ofLp y, by simpa [torBox, Pi.le_def, forall_and] using hy, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      simpa [torBox, Pi.le_def, forall_and] using hz
  rw [h]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem volume_instance_irrel (m₁ m₂ : MeasurableSpace E3) (h₁ : @BorelSpace E3 _ m₁)
    (h₂ : @BorelSpace E3 _ m₂) (K : Set E3) :
    (@volume E3 (@measureSpaceOfInnerProductSpace E3 _ _ _ m₁ h₁)) K =
      (@volume E3 (@measureSpaceOfInnerProductSpace E3 _ _ _ m₂ h₂)) K := by
  have h : m₁ = m₂ := h₁.measurable_eq.trans h₂.measurable_eq.symm
  subst h
  rfl

section Borel

private local instance borelE3_RHB : MeasurableSpace E3 := borel E3
private local instance borelE3Borel_RHB : BorelSpace E3 := ⟨rfl⟩
private local instance borelTor_RHB (Λ : TorusPeriods) : MeasurableSpace (Tor Λ) :=
  borel _
private local instance borelTorBorel_RHB (Λ : TorusPeriods) : BorelSpace (Tor Λ) :=
  ⟨rfl⟩

private theorem paramDensity_torPi_RHB (Λ : TorusPeriods) (x : E3) :
    paramDensity (I := 𝓘(ℝ, E3)) (torMetric Λ) (torPi Λ) x =
      paramDensity (I := 𝓘(ℝ, E3)) (euclideanMetric (E := E3)) (id : E3 → E3) x := by
  unfold paramDensity
  congr 2
  ext i j
  rw [paramGramMatrix_apply, paramGramMatrix_apply]
  have h := localPullMetric_inner (I := 𝓘(ℝ, E3)) (J := 𝓘(ℝ, E3)) (torMetric Λ)
    (torPi Λ) (torPi_isLocalDiffeomorph Λ) x
    (Tensor.Coordinates.chartModelBasis E3 i) (Tensor.Coordinates.chartModelBasis E3 j)
  rw [torMetric_localPull] at h
  refine h.symm.trans ?_
  simp only [mfderiv_id, id_eq]
  exact euclideanMetric_inner _ _ _

private theorem lintegral_paramDensity_torPi_RHB (Λ : TorusPeriods) {K : Set E3}
    (hK : MeasurableSet K) :
    ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E3)) (torMetric Λ)
        (torPi Λ) x) ∂(modelHaar (E := E3)) = (volume : Measure E3) K := by
  calc ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E3)) (torMetric Λ)
        (torPi Λ) x) ∂(modelHaar (E := E3))
      = ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E3))
          (euclideanMetric (E := E3)) (id : E3 → E3) x) ∂(modelHaar (E := E3)) := by
        refine lintegral_congr fun x => ?_
        rw [paramDensity_torPi_RHB]
    _ = riemannianVolumeMeasure 𝓘(ℝ, E3) E3 (euclideanMetric (E := E3)) (id '' K) :=
        (riemannianVolumeMeasure_image_eq (I := 𝓘(ℝ, E3)) (M := E3)
          (euclideanMetric (E := E3)) (f := (id : E3 → E3)) (U := univ) (K := K) isOpen_univ
          hK (subset_univ _) contMDiffOn_id (injOn_id K)).symm
    _ = (volume : Measure E3) K := by
        rw [image_id, riemannianVolumeMeasure_euclideanMetric]

private theorem torVolume_le_aux_RHB (Λ : TorusPeriods) {K : Set E3} (hK : IsCompact K) :
    riemannianVolumeMeasure 𝓘(ℝ, E3) (Tor Λ) (torMetric Λ) (torPi Λ '' K) ≤
      (volume : Measure E3) K := by
  have h := riemannianVolumeMeasure_image_le_of_isCompact (I := 𝓘(ℝ, E3)) (torMetric Λ)
    (f := torPi Λ) (U := univ) isOpen_univ hK (subset_univ _)
    ((contMDiff_torPi Λ).contMDiffOn.of_le (by norm_num))
  exact h.trans (le_of_eq (lintegral_paramDensity_torPi_RHB Λ hK.isClosed.measurableSet))

private theorem torVolume_eq_aux_RHB (Λ : TorusPeriods) {K : Set E3} (hK : IsCompact K)
    (hinj : InjOn (torPi Λ) K) :
    riemannianVolumeMeasure 𝓘(ℝ, E3) (Tor Λ) (torMetric Λ) (torPi Λ '' K) =
      (volume : Measure E3) K := by
  rw [riemannianVolumeMeasure_image_eq (I := 𝓘(ℝ, E3)) (torMetric Λ)
    (f := torPi Λ) (U := univ) isOpen_univ hK.isClosed.measurableSet (subset_univ _)
    ((contMDiff_torPi Λ).contMDiffOn.of_le (by norm_num)) hinj]
  exact lintegral_paramDensity_torPi_RHB Λ hK.isClosed.measurableSet

end Borel

theorem torVolume_image_le (Λ : TorusPeriods) {K : Set E3} (hK : IsCompact K) :
    riemannianVolumeMeasure 𝓘(ℝ, E3) (Tor Λ) (torMetric Λ) (torPi Λ '' K) ≤
      (volume : Measure E3) K :=
  (torVolume_le_aux_RHB Λ hK).trans (le_of_eq
    (volume_instance_irrel borelE3_RHB _ borelE3Borel_RHB _ K))

theorem torVolume_image_eq (Λ : TorusPeriods) {K : Set E3} (hK : IsCompact K)
    (hinj : InjOn (torPi Λ) K) :
    riemannianVolumeMeasure 𝓘(ℝ, E3) (Tor Λ) (torMetric Λ) (torPi Λ '' K) =
      (volume : Measure E3) K :=
  (torVolume_eq_aux_RHB Λ hK hinj).trans
    (volume_instance_irrel borelE3_RHB _ borelE3Borel_RHB _ K)

theorem ballVolume_torMetric_ge_box (Λ : TorusPeriods) (x : E3) (s : Fin 3 → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hsL : ∀ i, s i < Λ.L i) {r : ℝ} (hr0 : 0 < r)
    (hr : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 < 4 * r ^ 2) :
    ENNReal.ofReal (s 0 * s 1 * s 2) ≤ ballVolume (torMetric Λ) (torPi Λ x) r := by
  have hinj : InjOn (torPi Λ) (torBox x s) := by
    intro y hy y' hy' hyy
    obtain ⟨n, hn⟩ := torPi_eq_iff.mp hyy
    have hcoord : ∀ i, ((n.toInts i : ℤ) : ℝ) * Λ.L i = y' i - y i := by
      intro i
      rw [hn]
      simp [latticeVec_apply]
    have hn0 : ∀ i, n.toInts i = 0 := by
      intro i
      have h1 := hy i
      have h2 := hy' i
      have hL := Λ.pos i
      have hsi := hsL i
      have habs : |((n.toInts i : ℤ) : ℝ) * Λ.L i| < Λ.L i := by
        rw [hcoord, abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      by_contra hne
      have h1le : (1 : ℝ) ≤ |((n.toInts i : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |n.toInts i| := Int.one_le_abs hne
        exact_mod_cast this
      rw [abs_mul, abs_of_pos hL] at habs
      nlinarith
    rw [hn]
    ext i
    simp [latticeVec_apply, hn0 i]
  have hsub : torPi Λ '' torBox x s ⊆
      riemannianBallOf (torMetric Λ) (torPi Λ x) r := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := edist_torPi_le Λ x y
    have hnorm : ‖x - y‖ < r := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr0, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      have a0 := sq_le_sq' (a := x 0 - y 0) (b := s 0 / 2) (by linarith [(hy 0).2])
        (by linarith [(hy 0).1])
      have a1 := sq_le_sq' (a := x 1 - y 1) (b := s 1 / 2) (by linarith [(hy 1).2])
        (by linarith [(hy 1).1])
      have a2 := sq_le_sq' (a := x 2 - y 2) (b := s 2 / 2) (by linarith [(hy 2).2])
        (by linarith [(hy 2).1])
      nlinarith
    exact lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff hr0).mpr hnorm)
  calc ENNReal.ofReal (s 0 * s 1 * s 2)
      = ENNReal.ofReal (s 0) * ENNReal.ofReal (s 1) * ENNReal.ofReal (s 2) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (hs 0) (hs 1)), ENNReal.ofReal_mul (hs 0)]
    _ = (volume : Measure E3) (torBox x s) := (volume_box x s).symm
    _ = riemannianVolumeMeasure 𝓘(ℝ, E3) (Tor Λ) (torMetric Λ)
          (torPi Λ '' torBox x s) :=
        (torVolume_image_eq Λ (isCompact_torBox x s) hinj).symm
    _ ≤ ballVolume (torMetric Λ) (torPi Λ x) r := measure_mono hsub

theorem ballVolume_torMetric_ge (Λ : TorusPeriods) (x : E3) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (htr : t ≤ r) (h0 : 9 / 10 * r < Λ.L 0) (h1 : 9 / 10 * r < Λ.L 1)
    (h2 : 9 / 10 * t < Λ.L 2) :
    729 / 1000 * t * r ^ 2 ≤
      (ballVolume (torMetric Λ) (torPi Λ x) r).toReal := by
  have hs0 : (0 : ℝ) ≤ 9 / 10 * r := by positivity
  have hs2 : (0 : ℝ) ≤ 9 / 10 * t := by positivity
  have hb := ballVolume_torMetric_ge_box Λ x ![9 / 10 * r, 9 / 10 * r, 9 / 10 * t]
    (fun i => by fin_cases i; exacts [hs0, hs0, hs2])
    (fun i => by fin_cases i; exacts [h0, h1, h2]) hr (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith)
  have hne := ballVolume_ne_top (torMetric Λ) (torPi Λ x) r
  have := ENNReal.toReal_mono hne hb
  rw [ENNReal.toReal_ofReal (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; positivity)] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at this
  nlinarith

theorem ballVolume_torMetric_toReal_le_total (Λ : TorusPeriods) (p : Tor Λ)
    (r : ℝ) :
    (ballVolume (torMetric Λ) p r).toReal ≤ Λ.L 0 * Λ.L 1 * Λ.L 2 := by
  let c : E3 := WithLp.toLp 2 fun i => Λ.L i / 2
  have hsurj : torPi Λ '' torBox c (fun i => Λ.L i) = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := torPi_surjective Λ q
    let m : Fin 3 → ℤ := fun i => -⌊x i / Λ.L i⌋
    let n : TorusGroup Λ := TorusGroup.ofInts Λ m
    refine ⟨x + latticeVec Λ n, ?_, (torPi_eq_iff.mpr ⟨n, rfl⟩).symm⟩
    intro i
    have hL := Λ.pos i
    have h1 := Int.floor_le (x i / Λ.L i)
    have h2 := Int.lt_floor_add_one (x i / Λ.L i)
    rw [le_div_iff₀ hL] at h1
    rw [div_lt_iff₀ hL] at h2
    have hv : (x + latticeVec Λ n) i = x i - (⌊x i / Λ.L i⌋ : ℤ) * Λ.L i := by
      simp [latticeVec_apply, n, m, toInts_ofInts]
      ring
    rw [hv]
    simp only [c]
    constructor <;> nlinarith
  have hle : riemannianVolumeMeasure 𝓘(ℝ, E3) (Tor Λ) (torMetric Λ) univ ≤
      ENNReal.ofReal (Λ.L 0 * Λ.L 1 * Λ.L 2) := by
    rw [← hsurj]
    refine (torVolume_image_le Λ (isCompact_torBox c _)).trans (le_of_eq ?_)
    rw [volume_box, ← ENNReal.ofReal_mul (Λ.pos 0).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Λ.pos 0).le (Λ.pos 1).le)]
  have h2 : ballVolume (torMetric Λ) p r ≤ ENNReal.ofReal (Λ.L 0 * Λ.L 1 * Λ.L 2) :=
    (measure_mono (subset_univ _)).trans hle
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal (by
    have := Λ.pos 0; have := Λ.pos 1; have := Λ.pos 2; positivity)] at h3

section Slab

attribute [local instance] torusMetricSpace

theorem ballVolume_torMetric_toReal_le_slab (Λ : TorusPeriods) (p : Tor Λ)
    {r : ℝ} (hr : 0 < r) :
    (ballVolume (torMetric Λ) p r).toReal ≤ 4 * r ^ 2 * Λ.L 2 := by
  obtain ⟨x, rfl⟩ := torPi_surjective Λ p
  have hf := Λ.pos 2
  let s : Fin 3 → ℝ := ![2 * r, 2 * r, Λ.L 2]
  have hsub : riemannianBallOf (torMetric Λ) (torPi Λ x) r ⊆
      torPi Λ '' torBox x s := by
    intro q hq
    have hq' : riemannianEDistOf (torMetric Λ) (torPi Λ x) q <
        ENNReal.ofReal r := hq
    rw [torusMetricSpace_riemannianEDist_eq_dist Λ] at hq'
    have hd : dist (torPi Λ x) q < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hq'
    obtain ⟨y, rfl, hy⟩ := exists_lift_of_dist_lt Λ x q hd
    let k : ℤ := ⌊(y 2 - x 2) / Λ.L 2 + 1 / 2⌋
    let n : TorusGroup Λ := TorusGroup.ofInts Λ ![0, 0, -k]
    refine ⟨y + latticeVec Λ n, ?_, (torPi_eq_iff.mpr ⟨n, rfl⟩).symm⟩
    have hcoord : ∀ i, |y i - x i| ≤ ‖x - y‖ := fun i => by
      have h := PiLp.norm_apply_le (x - y) i
      rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm] at h
      exact h
    have h1 := Int.floor_le ((y 2 - x 2) / Λ.L 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one ((y 2 - x 2) / Λ.L 2 + 1 / 2)
    have e2 : (y + latticeVec Λ n) 2 = y 2 - (k : ℝ) * Λ.L 2 := by
      simp [latticeVec_apply, n, toInts_ofInts]
      ring
    have e0 : (y + latticeVec Λ n) 0 = y 0 := by
      simp [latticeVec_apply, n, toInts_ofInts]
    have e1 : (y + latticeVec Λ n) 1 = y 1 := by
      simp [latticeVec_apply, n, toInts_ofInts]
    have hs0 : s 0 = 2 * r := rfl
    have hs1 : s 1 = 2 * r := rfl
    have hs2 : s 2 = Λ.L 2 := rfl
    have ha : (y 2 - x 2) / Λ.L 2 * Λ.L 2 = y 2 - x 2 := div_mul_cancel₀ _ hf.ne'
    have h1' := mul_le_mul_of_nonneg_right h1 hf.le
    have h2' := mul_lt_mul_of_pos_right h2 hf
    intro i
    fin_cases i
    · have := abs_le.mp ((hcoord 0).trans hy.le)
      change x 0 - s 0 / 2 ≤ (y + latticeVec Λ n) 0 ∧
        (y + latticeVec Λ n) 0 ≤ x 0 + s 0 / 2
      rw [e0, hs0]
      constructor <;> linarith only [this.1, this.2]
    · have := abs_le.mp ((hcoord 1).trans hy.le)
      change x 1 - s 1 / 2 ≤ (y + latticeVec Λ n) 1 ∧
        (y + latticeVec Λ n) 1 ≤ x 1 + s 1 / 2
      rw [e1, hs1]
      constructor <;> linarith only [this.1, this.2]
    · change x 2 - s 2 / 2 ≤ (y + latticeVec Λ n) 2 ∧
        (y + latticeVec Λ n) 2 ≤ x 2 + s 2 / 2
      rw [e2, hs2]
      constructor <;> nlinarith only [h1', h2', ha]
  have hle : ballVolume (torMetric Λ) (torPi Λ x) r ≤
      ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) * ENNReal.ofReal (Λ.L 2) :=
    (measure_mono hsub).trans ((torVolume_image_le Λ (isCompact_torBox x s)).trans
      (le_of_eq (volume_box x s)))
  have h3 := ENNReal.toReal_mono (by finiteness) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hf.le, show 2 * r * (2 * r) * Λ.L 2 = 4 * r ^ 2 * Λ.L 2 by ring]
    at h3

end Slab

end DifferentialGeometry.Geometry.Collapse

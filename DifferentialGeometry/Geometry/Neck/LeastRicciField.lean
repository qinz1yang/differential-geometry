module

public import DifferentialGeometry.Geometry.Operator.Gradient.SignedDifference
public import DifferentialGeometry.Geometry.Neck.Chart
public import DifferentialGeometry.Analysis.LinearAlgebra.SelfAdjointEigenvectorUniqueness

public section

noncomputable section
open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator.Gradient

namespace DifferentialGeometry.Geometry.Neck

theorem cylindricalChart.exists_sign_axial_gradient_bound
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [BoundarylessManifold J M]
    (C₀ C₁ : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U₀ : Set C₀.domain} {U₁ : Set C₁.domain} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (ε₀ ε₁ : ℝ) (hε₀ : ε₀ < 1 / 200000) (hε₁ : ε₁ < 1 / 200000)
    (hsmall₀ : C₀.metricCloseOn g ε₀ U₀) (hsmall₁ : C₁.metricCloseOn g ε₁ U₁)
    {x : M} (hx₀ : x ∈ C₀.region U₀) (hx₁ : x ∈ C₁.region U₁) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Real.sqrt (g.inner x (gradFun g C₀.axial x - σ • gradFun g C₁.axial x)
        (gradFun g C₀.axial x - σ • gradFun g C₁.axial x)) ≤ 184712 * (ε₀ + ε₁) := by
  obtain ⟨ν₀, Y₀, _, _, _, hp₀⟩ :=
    C₀.exists_least_ricci_field_close_to_gradient g hU₀ ε₀ hε₀ hsmall₀
  obtain ⟨ν₁, Y₁, _, _, _, hp₁⟩ :=
    C₁.exists_least_ricci_field_close_to_gradient g hU₁ ε₁ hε₁ hsmall₁
  obtain ⟨hn₀, he₀, hm₀, _, _, _, _, hg₀⟩ := hp₀ x hx₀
  obtain ⟨hn₁, he₁, hm₁, _, hs₁, _, _, hg₁⟩ := hp₁ x hx₁
  have hm₁' : ∀ z : TangentSpace J x,
      (g.inner x).toBilinForm z z = 1 →
        ν₁ x ≤ (g.inner x).toBilinForm ((ricciSharp g x).toLinearMap z) z := by
    intro z hz
    rw [ContinuousLinearMap.toBilinForm_apply] at hz
    change ν₁ x ≤ g.inner x (ricciSharp (I := J) g x z) z
    rw [inner_ricciSharp]
    exact hm₁ z hz
  have hm₀' : ∀ z : TangentSpace J x,
      (g.inner x).toBilinForm z z = 1 →
        ν₀ x ≤ (g.inner x).toBilinForm ((ricciSharp g x).toLinearMap z) z := by
    intro z hz
    rw [ContinuousLinearMap.toBilinForm_apply] at hz
    change ν₀ x ≤ g.inner x (ricciSharp (I := J) g x z) z
    rw [inner_ricciSharp]
    exact hm₀ z hz
  obtain ⟨_, hsign⟩ := LinearMap.eq_or_eq_neg_of_is_least_eigenpair
    (g.inner x).toBilinForm (ricciSharp g x).toLinearMap
    hn₁ hn₀ he₁ he₀ hm₁' hm₀' hs₁
  have hσ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Y₀ x = σ • Y₁ x := by
    rcases hsign with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_smul] using h⟩
  obtain ⟨σ, hσ, heq⟩ := hσ
  refine ⟨σ, hσ, ?_⟩
  let a := gradFun g C₀.axial x
  let b := gradFun g C₁.axial x
  have hdiff : a - σ • b = -(Y₀ x - a) + σ • (Y₁ x - b) := by
    rw [heq, smul_sub]
    abel
  have hneg : Real.sqrt (g.inner x (-(Y₀ x - a)) (-(Y₀ x - a))) =
      Real.sqrt (g.inner x (Y₀ x - a) (Y₀ x - a)) := by
    simp only [map_neg, neg_apply, neg_neg]
  have hnorm : Real.sqrt (g.inner x (σ • (Y₁ x - b)) (σ • (Y₁ x - b))) =
      Real.sqrt (g.inner x (Y₁ x - b) (Y₁ x - b)) := by
    rcases hσ with rfl | rfl
    · rw [one_smul]
    · simp only [neg_one_smul, map_neg, neg_apply, neg_neg]
  have ht := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le
    g x (-(Y₀ x - a)) (σ • (Y₁ x - b))
  rw [← hdiff, hneg, hnorm] at ht
  exact ht.trans ((add_le_add hg₀ hg₁).trans_eq (by ring))

theorem exists_compatible_least_ricci_fields
    {ι F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [BoundarylessManifold J M]
    (g : SmoothRiemannianMetric J M) (C : ι → cylindricalChart J (M := M))
    (U : ∀ i, Set (C i).domain) (hU : ∀ i, IsOpen (U i))
    (ε δ : ℝ) (hε : ε < 1 / 200000) (hδ : 92354 * ε + δ < 1)
    (hsmall : ∀ i, (C i).metricCloseOn g ε (U i))
    (σ : ι → ι → ℝ) (hσ : ∀ i j, σ i j = 1 ∨ σ i j = -1)
    (hoverlap : ∀ i j, ∀ x ∈ (C i).region (U i), x ∈ (C j).region (U j) →
      Real.sqrt (g.inner x (gradFun g (C i).axial x - σ i j • gradFun g (C j).axial x)
        (gradFun g (C i).axial x - σ i j • gradFun g (C j).axial x)) ≤ δ) :
    ∃ (ν : ι → M → ℝ) (Y : ι → ∀ x : M, TangentSpace J x),
      (∀ i, ContMDiffOn J 𝓘(ℝ) ∞ (C i).axial (C i).target ∧
        ContMDiffOn J 𝓘(ℝ) ∞ (ν i) ((C i).region (U i)) ∧
        ContMDiffOn J J.tangent ∞ (fun x ↦ (⟨x, Y i x⟩ : TangentBundle J M)) ((C i).region (U i)) ∧
        ∀ x ∈ (C i).region (U i), g.inner x (Y i x) (Y i x) = 1 ∧
          ricciSharp g x (Y i x) = ν i x • Y i x ∧
          (∀ z : TangentSpace J x, g.inner x z z = 1 → ν i x ≤ ricciTensor g x z z) ∧
          |ν i x| ≤ 5772 * (C i).scale * ε ∧
          Module.End.eigenspace (ricciSharp g x).toLinearMap (ν i x) = Submodule.span ℝ {Y i x} ∧
          0 < mvfderiv J (C i).axial x (Y i x) ∧
          |mvfderiv J (C i).axial x (Y i x) - 1| ≤ 92354 * ε) ∧
      ∀ i j, ∀ x ∈ (C i).region (U i), x ∈ (C j).region (U j) →
        ν i x = ν j x ∧ Y i x = σ i j • Y j x ∧
          |mvfderiv J (C i).axial x (σ i j • Y j x) - 1| ≤ 92354 * ε + δ := by
  classical
  choose ν Y hu hν hY hp using fun i ↦
    (C i).exists_least_ricci_field g (hU i) ε hε (hsmall i)
  refine ⟨ν, Y, fun i ↦ ⟨hu i, hν i, hY i, hp i⟩, ?_⟩
  intro i j x hxi hxj
  obtain ⟨hin, hie, him, _, _, _, hid⟩ := hp i x hxi
  obtain ⟨hjn, hje, hjm, _, hjs, _, hjd⟩ := hp j x hxj
  have hleast_i : ∀ z : TangentSpace J x,
      (g.inner x).toBilinForm z z = 1 →
        ν i x ≤ (g.inner x).toBilinForm ((ricciSharp g x).toLinearMap z) z := by
    intro z hz
    rw [ContinuousLinearMap.toBilinForm_apply] at hz
    change ν i x ≤ g.inner x (ricciSharp (I := J) g x z) z
    rw [inner_ricciSharp]
    exact him z hz
  have hleast_j : ∀ z : TangentSpace J x,
      (g.inner x).toBilinForm z z = 1 →
        ν j x ≤ (g.inner x).toBilinForm ((ricciSharp g x).toLinearMap z) z := by
    intro z hz
    rw [ContinuousLinearMap.toBilinForm_apply] at hz
    change ν j x ≤ g.inner x (ricciSharp (I := J) g x z) z
    rw [inner_ricciSharp]
    exact hjm z hz
  let ℓi : TangentSpace J x →ₗ[ℝ] ℝ := (mvfderiv J (C i).axial x).toLinearMap
  let ℓj : TangentSpace J x →ₗ[ℝ] ℝ := (mvfderiv J (C j).axial x).toLinearMap
  have hc (z : TangentSpace J x) :
      |ℓi z - σ i j * ℓj z| ≤ δ * Real.sqrt (g.inner x z z) :=
    (abs_mvfderiv_signed_difference_le_gradient_norm g (C i).axial (C j).axial (σ i j) x z).trans
      (mul_le_mul_of_nonneg_right (hoverlap i j x hxi hxj) (Real.sqrt_nonneg _))
  have hid' : |ℓi (Y i x) - 1| ≤ 92354 * ε := by
    change |mvfderiv J (C i).axial x (Y i x) - 1| ≤ 92354 * ε
    exact hid
  have hjd' : |ℓj (Y j x) - 1| ≤ 92354 * ε := by
    change |mvfderiv J (C j).axial x (Y j x) - 1| ≤ 92354 * ε
    exact hjd
  have hη : 92354 * ε < 1 := by linarith only [hε]
  have hσij := hσ i j
  have hσsq : σ i j * σ i j = 1 := by
    rcases hσij with h | h <;> rw [h] <;> norm_num
  have hσne : σ i j ≠ 0 := by
    intro h
    rw [h, zero_mul] at hσsq
    norm_num at hσsq
  have hun : (g.inner x).toBilinForm (σ i j • Y j x) (σ i j • Y j x) = 1 := by
    rw [ContinuousLinearMap.toBilinForm_apply]
    simp only [map_smul, smul_apply, smul_eq_mul, hjn, mul_one, hσsq]
  have he : (ricciSharp g x).toLinearMap (σ i j • Y j x) =
      ν j x • (σ i j • Y j x) := by
    change ricciSharp g x (σ i j • Y j x) = ν j x • (σ i j • Y j x)
    rw [map_smul, hje, smul_comm]
  have hs : Module.End.eigenspace (ricciSharp g x).toLinearMap (ν j x) =
      Submodule.span ℝ {σ i j • Y j x} := by
    rw [Submodule.span_singleton_smul_eq hσne.isUnit, hjs]
  have hcross : |ℓi (σ i j • Y j x) - ℓj (Y j x)| ≤ δ := by
    have h := hc (Y j x)
    rw [hjn, Real.sqrt_one, mul_one] at h
    rcases hσij with hσone | hσneg
    · rw [hσone] at h ⊢
      simpa only [one_smul, one_mul] using h
    · rw [hσneg] at h ⊢
      have heq : ℓi ((-1 : ℝ) • Y j x) - ℓj (Y j x) = -(ℓi (Y j x) + ℓj (Y j x)) := by
        rw [neg_one_smul, map_neg]
        ring
      rw [heq, abs_neg]
      simpa only [neg_one_mul, sub_neg_eq_add] using h
  have hb : |ℓi (σ i j • Y j x) - 1| ≤ 92354 * ε + δ := by
    have ht := abs_add_le (ℓi (σ i j • Y j x) - ℓj (Y j x)) (ℓj (Y j x) - 1)
    rw [sub_add_sub_cancel] at ht
    linarith only [ht, hcross, hjd']
  have hpv : 0 < ℓi (Y i x) := by
    have h := (abs_le.mp hid').1
    linarith only [h, hη]
  have hpw : 0 < ℓi (σ i j • Y j x) := by
    have h := (abs_le.mp hb).1
    linarith only [h, hδ]
  have hmain := LinearMap.eq_or_eq_neg_of_is_least_eigenpair
    (g.inner x).toBilinForm (ricciSharp g x).toLinearMap
    hun hin he hie hleast_j hleast_i hs
  obtain ⟨hνeq, hsign | hsign⟩ := hmain
  · exact ⟨hνeq, hsign, hb⟩
  · rw [hsign, map_neg] at hpv
    linarith only [hpv, hpw]

end DifferentialGeometry.Geometry.Neck

module

public import DifferentialGeometry.Analysis.Integration.Lp.Product
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivativeProduct
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_weak_gradient_equation_of_weighted_divergence
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {Ω : Set E} (hΩ : IsOpen Ω) {a b : ℝ}
    (A : Fin d → Fin d → ℝ × E → ℝ) (ρ : ℝ × E → ℝ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioo a b ×ˢ Ω))
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (Ioo a b ×ˢ Ω))
    (hDA : ∀ i j k, MemLp
      (fun q => fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1)) ∞
      (μ.prod (volume.restrict Ω)))
    (hDDA : ∀ i j k, MemLp
      (fun q => fderiv ℝ (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single k 1)) q
        (0, EuclideanSpace.single j 1)) ∞ (μ.prod (volume.restrict Ω)))
    (hDρ : ∀ k, MemLp
      (fun q => fderiv ℝ ρ q (0, EuclideanSpace.single k 1)) ∞
      (μ.prod (volume.restrict Ω)))
    (hTDρ : ∀ k, MemLp
      (fun q => fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) q (1, 0)) ∞
      (μ.prod (volume.restrict Ω)))
    (U S : ℝ × E → ℝ) (K DS : Fin d → ℝ × E → ℝ)
    (hU : MemLp U 2 (μ.prod (volume.restrict Ω)))
    (hS : MemLp S 2 (μ.prod (volume.restrict Ω)))
    (hKmem : ∀ i, MemLp (K i) 2 (μ.prod (volume.restrict Ω)))
    (hDSmem : ∀ i, MemLp (DS i) 2 (μ.prod (volume.restrict Ω)))
    (H : Fin d → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hH : ∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun z => (H i j : ℝ × E → ℝ) (t, z)) (fun z => K i (t, z)) Ω)
    (hRdata : ∃ R : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, U q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
          -∫ q, R q * φ q ∂μ.prod (volume.restrict Ω))
    (hK : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => K i (t, z)) (fun z => U (t, z)) Ω)
    (hDS : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => DS i (t, z)) (fun z => S (t, z)) Ω)
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, ρ q * U q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ i, ∑ j, ∫ q, A i j q * K i q * fderiv ℝ φ q (0, EuclideanSpace.single j 1)
          ∂μ.prod (volume.restrict Ω)) -
          ∫ q, S q * φ q ∂μ.prod (volume.restrict Ω)) :
    ∃ (R : Lp ℝ 2 (μ.prod (volume.restrict Ω))) (H : Fin d → Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
      (C : Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω))),
      (∀ i j, H i j = H j i) ∧
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun z => (H i j : ℝ × E → ℝ) (t, z)) (fun z => K i (t, z)) Ω) ∧
      (∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, U q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
          -∫ q, R q * φ q ∂μ.prod (volume.restrict Ω)) ∧
      (∀ k, C k =ᵐ[μ.prod (volume.restrict Ω)] fun q => DS k q +
        (∑ ij : Fin d × Fin d, (fderiv ℝ (A ij.1 ij.2) q (0, EuclideanSpace.single k 1) *
            H ij.1 ij.2 q + fderiv ℝ (fun y => fderiv ℝ (A ij.1 ij.2) y
              (0, EuclideanSpace.single k 1)) q (0, EuclideanSpace.single ij.2 1) * K ij.1 q)) -
        (fderiv ℝ ρ q (0, EuclideanSpace.single k 1) * R q +
          fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) q (1, 0) * U q)) ∧
      (∀ k, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, ρ q * K k q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
          (∑ ij : Fin d × Fin d, ∫ q, A ij.1 ij.2 q * H ij.1 k q *
            fderiv ℝ φ q (0, EuclideanSpace.single ij.2 1)
            ∂μ.prod (volume.restrict Ω)) -
            ∫ q, C k q * φ q ∂μ.prod (volume.restrict Ω)) := by
  classical
  have hHsym (i j) : H i j = H j i := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable (H i j)).measurable
        (Lp.stronglyMeasurable (H j i)).measurable)).mpr
    filter_upwards [hK i, hK j, hH i j, hH j i,
      (Lp.memLp (H i j)).prodMk_left (by norm_num),
      (Lp.memLp (H j i)).prodMk_left (by norm_num)] with t hi hj hij hji hmij hmji
    exact DifferentialGeometry.Analysis.Sobolev.ae_eq_of_weak_second_deriv_comm hΩ
      (ae_restrict_mem hΩ.measurableSet) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      hi hj hij hji (hmij.locallyIntegrable (by norm_num)) (hmji.locallyIntegrable (by norm_num))
  obtain ⟨R, hRweak⟩ := hRdata
  let ν := μ.prod (volume.restrict Ω)
  let ι := Fin d × Fin d
  let V : ι → ℝ × E → ℝ := fun ij q => K ij.1 q
  let Jf : ι → ℝ × E → ℝ := fun ij q => H ij.1 ij.2 q
  let Af : ι → ℝ × E → ℝ := fun ij => A ij.1 ij.2
  let e : ι → ℝ × E := fun ij => (0, EuclideanSpace.single ij.2 1)
  have hAc (ij : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (Af ij) (Ioo a b ×ˢ Ω) :=
    hA ij.1 ij.2
  have hbase : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω →
      (∫ x, ρ x * U x * fderiv ℝ ψ x (1, 0) ∂ν) =
        (∑ ij : ι, ∫ x, Af ij x * V ij x * fderiv ℝ ψ x (e ij) ∂ν) -
          ∫ x, S x * ψ x ∂ν := by
    intro ψ hψ hψc hψs
    have h := hweak ψ hψ hψc hψs
    simpa only [ν, ι, Af, V, e, Fintype.sum_prod_type] using h
  have hex (k : Fin d) : ∃ C : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (C =ᵐ[ν] fun q => DS k q +
        (∑ ij : Fin d × Fin d, (fderiv ℝ (A ij.1 ij.2) q (0, EuclideanSpace.single k 1) *
            H ij.1 ij.2 q + fderiv ℝ (fun y => fderiv ℝ (A ij.1 ij.2) y
              (0, EuclideanSpace.single k 1)) q (0, EuclideanSpace.single ij.2 1) * K ij.1 q)) -
        (fderiv ℝ ρ q (0, EuclideanSpace.single k 1) * R q +
          fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) q (1, 0) * U q)) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ x, ρ x * K k x * fderiv ℝ φ x (1, 0) ∂ν) =
          (∑ ij : Fin d × Fin d, ∫ x, Af ij x * H ij.1 k x * fderiv ℝ φ x (e ij) ∂ν) -
            ∫ x, C x * φ x ∂ν := by
    let Hf : ι → ℝ × E → ℝ := fun ij q => H ij.1 k q
    have hDAc (ij : ι) : MemLp
        (fun q => fderiv ℝ (Af ij) q (0, EuclideanSpace.single k 1)) ∞ ν := by
      simpa only [ν, Af] using hDA ij.1 ij.2 k
    have hDDAc (ij : ι) : MemLp
        (fun q => fderiv ℝ (fun y => fderiv ℝ (Af ij) y (0, EuclideanSpace.single k 1)) q
          (e ij)) ∞ ν := by
      simpa only [ν, Af, e] using hDDA ij.1 ij.2 k
    have hDρc : MemLp (fun q => fderiv ℝ ρ q (0, EuclideanSpace.single k 1)) ∞ ν := by
      simpa only [ν] using hDρ k
    have hTDρc : MemLp
        (fun q => fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) q (1, 0))
        ∞ ν := by
      simpa only [ν] using hTDρ k
    have hspace : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo a b ×ˢ Ω →
        (∫ x, U x * fderiv ℝ ψ x (0, EuclideanSpace.single k 1) ∂ν) =
          -∫ x, K k x * ψ x ∂ν := by
      intro ψ hψ hψc hψs
      exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
        (hU.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        ((hKmem k).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        k (hK k) ψ hψ hψc (fun q hq => ⟨mem_univ _, (hψs hq).2⟩)
    have htime : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo a b ×ˢ Ω →
        (∫ x, U x * fderiv ℝ ψ x (1, 0) ∂ν) = -∫ x, R x * ψ x ∂ν := by
      intro ψ hψ hψc hψs
      simpa only [ν] using hRweak ψ hψ hψc hψs
    have hflux (ij : ι) : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b ×ˢ Ω →
        (∫ x, V ij x * fderiv ℝ ψ x (0, EuclideanSpace.single k 1) ∂ν) =
          -∫ x, Hf ij x * ψ x ∂ν := by
      intro ψ hψ hψc hψs
      exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
        ((hKmem ij.1).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        ((Lp.memLp (H ij.1 k)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        k (hH ij.1 k) ψ hψ hψc (fun q hq => ⟨mem_univ _, (hψs hq).2⟩)
    have hdiv (ij : ι) : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b ×ˢ Ω →
        (∫ x, V ij x * fderiv ℝ ψ x (e ij) ∂ν) = -∫ x, Jf ij x * ψ x ∂ν := by
      intro ψ hψ hψc hψs
      simpa only [V, Jf, e] using
        integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
          ((hKmem ij.1).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
          ((Lp.memLp (H ij.1 ij.2)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
          ij.2 (hH ij.1 ij.2) ψ hψ hψc (fun q hq => ⟨mem_univ _, (hψs hq).2⟩)
    have hsource : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo a b ×ˢ Ω →
        (∫ x, S x * fderiv ℝ ψ x (0, EuclideanSpace.single k 1) ∂ν) =
          -∫ x, DS k x * ψ x ∂ν := by
      intro ψ hψ hψc hψs
      exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
        (hS.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        ((hDSmem k).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        k (hDS k) ψ hψ hψc (fun q hq => ⟨mem_univ _, (hψs hq).2⟩)
    obtain ⟨C, hCformula, hCweak⟩ :=
      DifferentialGeometry.Analysis.Sobolev.exists_lp_weak_deriv_weighted_divergence
        (μ := ν) (Ω := Ioo a b ×ˢ Ω) (s := Finset.univ) (isOpen_Ioo.prod hΩ)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (U := fun q => U q) (W := fun q => K k q) (R := fun q => R q)
        (ρ := ρ) (F := fun q => S q) (DF := fun q => DS k q)
        (V := V) (H := Hf) (J := Jf) (A := Af)
        (v := (0, EuclideanSpace.single k 1)) (w := (1, 0)) (e := e)
        (hU) ((hKmem k).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        (Lp.memLp R) (hDSmem k)
        (fun ij _ => hKmem ij.1)
        (fun ij _ => (Lp.memLp (H ij.1 k)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        (fun ij _ => Lp.memLp (H ij.1 ij.2)) hρ
        (fun ij _ => hAc ij) (fun ij _ => hDAc ij) (fun ij _ => hDDAc ij)
        hDρc hTDρc hspace htime (fun ij _ => hflux ij) (fun ij _ => hdiv ij)
        hsource hbase
    refine ⟨C, ?_, ?_⟩
    · filter_upwards [hCformula] with q hq
      simpa only [Af, V, Jf] using hq
    · intro φ hφ hφc hφs
      simpa only [Af, Hf, e] using hCweak φ hφ hφc hφs
  choose C hCformula hCweak using hex
  refine ⟨R, H, C, hHsym, hH, hRweak, ?_, ?_⟩
  · intro k
    simpa only [ν] using hCformula k
  · intro k φ hφ hφc hφs
    simpa only [ν] using hCweak k φ hφ hφc hφs


theorem exists_weak_time_derivative_equation_of_weighted_divergence
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {Ω : Set E} (hΩ : IsOpen Ω) {a b : ℝ}
    (A : Fin d → Fin d → ℝ × E → ℝ) (ρ : ℝ × E → ℝ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioo a b ×ˢ Ω))
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (Ioo a b ×ˢ Ω))
    (hDtA : ∀ i j, MemLp
      (fun q => fderiv ℝ (A i j) q (1, 0)) ∞ (μ.prod (volume.restrict Ω)))
    (hDDtA : ∀ i j, MemLp
      (fun q => fderiv ℝ (fun y => fderiv ℝ (A i j) y (1, 0)) q
        (0, EuclideanSpace.single j 1)) ∞ (μ.prod (volume.restrict Ω)))
    (hDtρ : MemLp
      (fun q => fderiv ℝ ρ q (1, 0)) ∞ (μ.prod (volume.restrict Ω)))
    (hTDtρ : MemLp
      (fun q => fderiv ℝ (fun y => fderiv ℝ ρ y (1, 0)) q (1, 0)) ∞
      (μ.prod (volume.restrict Ω)))
    (U S : ℝ × E → ℝ) (K : Fin d → ℝ × E → ℝ) (H : Fin d → Fin d → ℝ × E → ℝ)
    (R : ℝ × E → ℝ) (DR : Fin d → ℝ × E → ℝ) (Ft : ℝ × E → ℝ)
    (hU : MemLp U 2 (μ.prod (volume.restrict Ω)))
    (hKmem : ∀ i, MemLp (K i) 2 (μ.prod (volume.restrict Ω)))
    (hHmem : ∀ i j, MemLp (H i j) 2 (μ.prod (volume.restrict Ω)))
    (hRmem : MemLp R 2 (μ.prod (volume.restrict Ω)))
    (hDRmem : ∀ i, MemLp (DR i) 2 (μ.prod (volume.restrict Ω)))
    (hFtmem : MemLp Ft 2 (μ.prod (volume.restrict Ω)))
    (hR : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, U q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        -∫ q, R q * φ q ∂μ.prod (volume.restrict Ω))
    (hDR : ∀ i, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, K i q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        -∫ q, DR i q * φ q ∂μ.prod (volume.restrict Ω))
    (hH : ∀ i j, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, K i q * fderiv ℝ φ q (0, EuclideanSpace.single j 1)
        ∂μ.prod (volume.restrict Ω)) =
        -∫ q, H i j q * φ q ∂μ.prod (volume.restrict Ω))
    (hFt : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, S q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        -∫ q, Ft q * φ q ∂μ.prod (volume.restrict Ω))
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, ρ q * U q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ i, ∑ j, ∫ q, A i j q * K i q *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
          ∫ q, S q * φ q ∂μ.prod (volume.restrict Ω)) :
    ∃ C : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      (C =ᵐ[μ.prod (volume.restrict Ω)] fun q => Ft q +
        (∑ i, ∑ j, (fderiv ℝ (A i j) q (1, 0) * H i j q +
          fderiv ℝ (fun y => fderiv ℝ (A i j) y (1, 0)) q
            (0, EuclideanSpace.single j 1) * K i q)) -
        (fderiv ℝ ρ q (1, 0) * R q +
          fderiv ℝ (fun y => fderiv ℝ ρ y (1, 0)) q (1, 0) * U q)) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, ρ q * R q * fderiv ℝ φ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
          (∑ i, ∑ j, ∫ q, A i j q * DR i q *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂μ.prod (volume.restrict Ω)) -
            ∫ q, C q * φ q ∂μ.prod (volume.restrict Ω) := by
  classical
  have hbase : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, ρ q * U q * fderiv ℝ ψ q (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ ij : Fin d × Fin d, ∫ q, A ij.1 ij.2 q * K ij.1 q *
          fderiv ℝ ψ q (0, EuclideanSpace.single ij.2 1) ∂μ.prod (volume.restrict Ω)) -
          ∫ q, S q * ψ q ∂μ.prod (volume.restrict Ω) := by
    intro ψ hψ hψc hψs
    simpa only [Fintype.sum_prod_type] using hweak ψ hψ hψc hψs
  obtain ⟨C, hC, hCweak⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_lp_weak_deriv_weighted_divergence
      (μ := μ.prod (volume.restrict Ω)) (p := 2)
      (Finset.univ : Finset (Fin d × Fin d)) (isOpen_Ioo.prod hΩ) (by norm_num)
      (1, 0) (1, 0) (fun ij => (0, EuclideanSpace.single ij.2 1))
      hU (hRmem.locallyIntegrable (by norm_num)) hRmem hFtmem
      (fun ij _ => hKmem ij.1)
      (fun ij _ => (hDRmem ij.1).locallyIntegrable (by norm_num))
      (fun ij _ => hHmem ij.1 ij.2) hρ (fun ij _ => hA ij.1 ij.2)
      (fun ij _ => hDtA ij.1 ij.2) (fun ij _ => hDDtA ij.1 ij.2) hDtρ hTDtρ
      hR hR (fun ij _ => hDR ij.1) (fun ij _ => hH ij.1 ij.2) hFt hbase
  refine ⟨C, ?_, ?_⟩
  · filter_upwards [hC] with q hq
    simpa only [Fintype.sum_prod_type] using hq
  · intro φ hφ hφc hφs
    simpa only [Fintype.sum_prod_type] using hCweak φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic

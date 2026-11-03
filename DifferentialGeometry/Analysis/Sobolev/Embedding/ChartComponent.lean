module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.CompactChartJetBound

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma norm_iteratedFDerivWithin_chartComponent_le_euclidean
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (m : ℕ) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    ‖iteratedFDerivWithin ℝ m
        (fun z : E => tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx
          ((extChartAt I α).symm z))
        (interior (extChartAt I α).target) y‖ ≤
      ‖(toEuclidean (E := E) : E →L[ℝ] EuclN)‖ ^ m *
        ‖iteratedFDeriv ℝ m
          (tensorComponentEuclideanChart (I := I) (M := M) g r s S α Idx Jdx)
          (toEuclidean (E := E) y)‖ := by
  classical
  set e : E ≃L[ℝ] EuclN := toEuclidean (E := E) with he
  set O : Set E := interior (extChartAt I α).target with hO
  have hO_open : IsOpen O := isOpen_interior
  have hcompose : (fun z : E => tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx
        ((extChartAt I α).symm z)) =
      (tensorComponentEuclideanChart (I := I) (M := M) g r s S α Idx Jdx) ∘ ⇑e := by
    funext z
    simp only [Function.comp_apply, tensorComponentEuclideanChart, he,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hcompose]
  set Oe : Set EuclN := e '' O with hOe
  have hOe_open : IsOpen Oe := e.isOpenMap O hO_open
  have hOe_unique : UniqueDiffOn ℝ Oe := hOe_open.uniqueDiffOn
  have hpre : (⇑e) ⁻¹' Oe = O := by
    rw [hOe, Set.preimage_image_eq _ e.injective]
  have hey : e y ∈ Oe := ⟨y, hy, rfl⟩
  have hcr := e.iteratedFDerivWithin_comp_right
    (f := tensorComponentEuclideanChart (I := I) (M := M) g r s S α Idx Jdx)
    hOe_unique (x := y) hey m
  rw [hpre] at hcr
  rw [hcr]
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hOe_open hey]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]

theorem exists_iteratedFDerivWithin_chartComponent_le_toHs
    (g : SmoothRiemannianMetric I M) (α : M) (r s m k : ℕ)
    (h_super : 2 * k > Module.finrank ℝ E + 2 * m)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {B : Set E} (hB : IsCompact B)
    (hBsub : B ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) (y : E), y ∈ B →
        ‖iteratedFDerivWithin ℝ m
          (fun z : E => tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx
            ((extChartAt I α).symm z))
          (interior (extChartAt I α).target) y‖ ≤
        C * ‖SmoothCcTensor.toHs (g := g) (r := r) (s := s) (2 * k) S‖ := by
  classical
  set e : E ≃L[ℝ] EuclN := toEuclidean (E := E) with he
  set K : Set EuclN := e '' B with hK
  have hK_compact : IsCompact K := hB.image e.continuous
  have hK_sub : K ⊆ chartTargetEuclid (I := I) (M := M) α := by
    rw [hK]
    rintro z ⟨y, hy, rfl⟩
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)]
    have hy' : y ∈ (extChartAt I α).target := interior_subset (hBsub hy)
    simpa only [Set.mem_preimage, he, ContinuousLinearEquiv.symm_apply_apply] using hy'
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    rawPullR_jet_le (I := I) (M := M) g r s α Idx Jdx m k h_super hK_compact hK_sub
  refine ⟨‖(toEuclidean (E := E) : E →L[ℝ] EuclN)‖ ^ m * C₁, by positivity, ?_⟩
  intro S y hy
  have hcomp := norm_iteratedFDerivWithin_chartComponent_le_euclidean
    (I := I) (M := M) g r s S α Idx Jdx m (hBsub hy)
  have hb : ‖iteratedFDeriv ℝ m
      (tensorComponentEuclideanChart (I := I) (M := M) g r s S α Idx Jdx)
      (toEuclidean (E := E) y)‖ ≤
      C₁ * ‖SmoothCcTensor.toHs (g := g) (r := r) (s := s) (2 * k) S‖ := by
    simpa only [he] using hC₁ S (e y) ⟨y, hy, rfl⟩
  calc ‖iteratedFDerivWithin ℝ m
        (fun z : E => tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx
          ((extChartAt I α).symm z))
        (interior (extChartAt I α).target) y‖
      ≤ ‖(toEuclidean (E := E) : E →L[ℝ] EuclN)‖ ^ m *
          ‖iteratedFDeriv ℝ m
            (tensorComponentEuclideanChart (I := I) (M := M) g r s S α Idx Jdx)
            (toEuclidean (E := E) y)‖ := hcomp
    _ ≤ ‖(toEuclidean (E := E) : E →L[ℝ] EuclN)‖ ^ m *
          (C₁ * ‖SmoothCcTensor.toHs (g := g) (r := r) (s := s) (2 * k) S‖) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ‖(toEuclidean (E := E) : E →L[ℝ] EuclN)‖ ^ m * C₁ *
          ‖SmoothCcTensor.toHs (g := g) (r := r) (s := s) (2 * k) S‖ := by ring

end Sobolev
end Analysis
end DifferentialGeometry

end

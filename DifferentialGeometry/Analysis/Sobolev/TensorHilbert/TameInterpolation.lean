import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.ConnectionLaplacian.CommutatorCoefficientTame
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.SobolevBounds

noncomputable section
open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_operatorFieldApplication_tame_bound
    (g : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a)
    (eps : ℝ) (heps : 0 ≤ eps) (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i) :
    ∃ Cop : ℕ → ℝ, (∀ m, 0 ≤ Cop m) ∧
      ∀ {R : ℝ}, 0 ≤ R → ∀
        (C₂ : SmoothCcTensor g (2 + 2) 2) (T : SmoothCcTensor g 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g ((a : ℝ) + 2) T‖ ≤ R →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (2 + 2) 2 x
            (C₂.toSection x) ≤ eps ^ 2) →
        (∀ i : ℕ,
          ‖iteratedCovGrad (I := I) g (2 + 2) 2 i C₂‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) →
        ∀ m : ℕ,
          ‖smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
              (operatorFieldApply (I := I) (M := M) g (2 + 2) 2 C₂
                (iteratedCovGrad (I := I) g 0 2 2 T))‖ ≤
            eps * ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 2) T‖ +
              Cop m * (1 + R) *
                ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 1) T‖ := by
  classical
  obtain ⟨Clower, hCl_nn, hfam⟩ :=
    exists_coeffContraction_secondCovGrad_smallFibreCoeff_Hs_family_affine_le
      (I := I) (M := M) g a ha eps heps K hK
  refine ⟨Clower, hCl_nn, ?_⟩
  intro R hR C₂ T hball hsup hjets m
  have h := hfam hR C₂ T hball hsup hjets m T ⟨0, rfl⟩
  have hshift : ‖smoothCcToTensorHs (I := I) (M := M) g ((m + 1 : ℕ) : ℝ) T‖ =
      ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 1) T‖ :=
    smoothCcToTensorHs_norm_order_congr (I := I) (M := M) g
      (by push_cast; ring) T
  rw [hshift] at h
  have hraw := smoothCcToTensorHs_rawConnLap_order_le (I := I) (M := M) g m T
  have hcongr : ‖smoothCcToTensorHs (I := I) (M := M) g (((m + 2 : ℕ) : ℝ)) T‖ =
      ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 2) T‖ :=
    smoothCcToTensorHs_norm_order_congr (I := I) (M := M) g
      (by push_cast; ring) T
  rw [hcongr] at hraw
  have hmul : eps * ‖smoothCcToTensorHs (I := I) (M := M) g (m : ℝ)
        (rawTensorConnLapSmooth (I := I) g 0 2 T)‖ ≤
      eps * ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 2) T‖ :=
    mul_le_mul_of_nonneg_left hraw heps
  exact le_trans h (add_le_add hmul (le_refl _))

end DifferentialGeometry.Analysis.Sobolev

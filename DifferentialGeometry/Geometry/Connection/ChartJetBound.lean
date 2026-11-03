module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.OrderPeeling

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Metric DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma exists_lowerOrderCoeff_uniform_bound_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (N : ℕ)
    {K : Set EuclN} (hK : IsCompact K) (hK_sub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : Fin (Module.finrank ℝ E))
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx' : Fin s → Fin (Module.finrank ℝ E))
        (p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E))),
        ∀ l ≤ N, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ l
            (covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx' p.2) y‖ ≤ C := by
  classical
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_per : ∀ (w : Fin (Module.finrank ℝ E) ×
      (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)) ×
      ((Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)))),
      ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ l ≤ N, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ l
          (covDerivLowerOrderCoeff (I := I) (M := M) g r s α w.1 w.2.1
            w.2.2.2.1 w.2.2.1 w.2.2.2.2) y‖ ≤ Cw :=
    fun w => exists_iteratedFDeriv_norm_bound_on_compactR
      (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α w.1 w.2.1
        w.2.2.2.1 w.2.2.1 w.2.2.2.2)
      h_open hK hK_sub N
  choose Cw hCw_nn hCw using h_per
  refine ⟨(Finset.univ : Finset (Fin (Module.finrank ℝ E) ×
      (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)) ×
      ((Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E))))).sup'
      ⟨⟨0, fun _ => 0, fun _ => 0, ⟨fun _ => 0, fun _ => 0⟩⟩, Finset.mem_univ _⟩ Cw, ?_, ?_⟩
  · refine le_trans (hCw_nn ⟨0, fun _ => 0, fun _ => 0, ⟨fun _ => 0, fun _ => 0⟩⟩) ?_
    exact Finset.le_sup' Cw (Finset.mem_univ _)
  · intro m Idx Jdx' p l hl y hy
    exact (hCw ⟨m, Idx, Jdx', p⟩ l hl y hy).trans
      (Finset.le_sup' Cw (Finset.mem_univ ⟨m, Idx, Jdx', p⟩))

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma exists_christoffel_bound_valence_range_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (P N : ℕ)
    {K : Set EuclN} (hK : IsCompact K) (hK_sub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ p ≤ P,
      ∀ (m : Fin (Module.finrank ℝ E))
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx' : Fin (s + p) → Fin (Module.finrank ℝ E))
        (q : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin (s + p) → Fin (Module.finrank ℝ E))),
        ∀ l ≤ N, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ l
            (covDerivLowerOrderCoeff (I := I) (M := M) g r (s + p) α m Idx q.1 Jdx' q.2)
            y‖ ≤ Γ := by
  classical
  have hper : ∀ p : ℕ, ∃ Γ : ℝ, 0 ≤ Γ ∧
      ∀ (m : Fin (Module.finrank ℝ E))
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx' : Fin (s + p) → Fin (Module.finrank ℝ E))
        (q : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin (s + p) → Fin (Module.finrank ℝ E))),
        ∀ l ≤ N, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ l
            (covDerivLowerOrderCoeff (I := I) (M := M) g r (s + p) α m Idx q.1 Jdx' q.2)
            y‖ ≤ Γ :=
    fun p => exists_lowerOrderCoeff_uniform_bound_on_compact (I := I) (M := M)
      g r (s + p) α N hK hK_sub
  choose Γf hΓf_nn hΓf using hper
  refine ⟨(Finset.range (P + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos P)⟩ Γf, ?_, ?_⟩
  · exact le_trans (hΓf_nn 0)
      (Finset.le_sup' Γf (Finset.mem_range.mpr (Nat.succ_pos P)))
  · intro p hp m Idx Jdx' q l hl y hy
    exact (hΓf p m Idx Jdx' q l hl y hy).trans
      (Finset.le_sup' Γf (Finset.mem_range.mpr (by omega)))

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem exists_chartJet_le_covariantJet
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P : ℕ)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_sub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∀ j : ℕ, j ≤ P → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s)
        (l : ℕ), l ≤ j → ∀ (p : ℕ), p + l ≤ P →
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin (s + p) → Fin (Module.finrank ℝ E)),
          ∀ y ∈ K,
            ‖iteratedFDeriv ℝ l
                (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                  (iteratedCovGrad g r s p T) α Idx Jdx) y‖ ≤
              C * ∑ i ∈ Finset.range (l + 1),
                tensorComponentAbsSum (I := I) (M := M) g r (s + (p + i))
                  (iteratedCovGrad g r s (p + i) T) α y := by
  classical
  obtain ⟨Γ, hΓ_nn, hΓ⟩ :=
    exists_christoffel_bound_valence_range_on_compact (I := I) (M := M) g r s α P P hK hK_sub
  change christoffelOrderBoundOn (I := I) (M := M) K g r s α P Γ at hΓ
  intro j
  induction j with
  | zero =>
      intro _hP
      refine ⟨1, zero_le_one, fun T l hl p _ Idx Jdx y hy => ?_⟩
      have hl0 : l = 0 := Nat.le_zero.mp hl
      subst hl0
      rw [norm_iteratedFDeriv_zero,
        show (Finset.range (0 + 1)) = {0} from rfl, Finset.sum_singleton]
      simp only [Nat.add_zero, one_mul]
      have h1 := abs_rawPullR_le_zeroContentR (I := I) (M := M) g r (s + p)
        (iteratedCovGrad g r s p T) α Idx Jdx y
      calc ‖tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
              (iteratedCovGrad g r s p T) α Idx Jdx y‖
          = |tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
              (iteratedCovGrad g r s p T) α Idx Jdx y| := Real.norm_eq_abs _
        _ ≤ tensorComponentAbsSum (I := I) (M := M) g r (s + (p + 0))
              (iteratedCovGrad g r s (p + 0) T) α y := by
            rw [Nat.add_zero]; exact h1
  | succ j ih =>
      intro hjP
      obtain ⟨Cj, hCj_nn, hCj⟩ := ih (by omega)
      change rawPullOrderBoundOn (I := I) (M := M) K g r s α P j Cj at hCj
      set Np : ℝ := (Module.finrank ℝ E : ℝ) ^ (r + (s + P)) with hNp_def
      set Cstep : ℝ := (Module.finrank ℝ E : ℝ) ^ j *
        (Cj + (Np : ℝ) * ((2 : ℝ) ^ j) * Γ * Cj) with hCstep_def
      refine ⟨max Cj ((Module.finrank ℝ E : ℝ) * Cstep), le_max_of_le_left hCj_nn, ?_⟩
      intro T l hl p hpl Idx Jdx y hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hl) with hlj | hlj
      · have hl' : l ≤ j := by omega
        have hbase := hCj T l hl' p (by omega) Idx Jdx y hy
        refine le_trans hbase ?_
        apply mul_le_mul_of_nonneg_right (le_max_left _ _)
        exact Finset.sum_nonneg (fun i _ => zeroContentR_nonneg (I := I) (M := M) _ _ _ _ _ _)
      · subst hlj
        have hy_mem : y ∈ chartTargetEuclid (I := I) (M := M) α := hK_sub hy
        set RHSsum : ℝ := ∑ i ∈ Finset.range ((j + 1) + 1),
          tensorComponentAbsSum (I := I) (M := M) g r (s + (p + i))
            (iteratedCovGrad g r s (p + i) T) α y with hRHSsum_def
        have hRHSsum_nn : 0 ≤ RHSsum :=
          Finset.sum_nonneg (fun i _ => zeroContentR_nonneg (I := I) (M := M) _ _ _ _ _ _)
        set Cm : ℝ := Cj + (Np : ℝ) * ((2 : ℝ) ^ j) * Γ * Cj with hCm_def
        have h_perm : ∀ m : Fin (Module.finrank ℝ E),
            ‖iteratedFDeriv ℝ j
                (fun z => euclidPartial (E := E) m
                  (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                    (iteratedCovGrad g r s p T) α Idx Jdx) z) y‖ ≤
              Cm * RHSsum := by
          intro m
          simpa only [hCm_def, hNp_def, hRHSsum_def] using
            iteratedFDeriv_euclidPartial_le_of_order_bounds (I := I) (M := M)
              g r s α P K hK_sub Γ hΓ_nn hΓ j Cj hCj_nn hCj T p (by omega)
              Idx Jdx y hy m
        have h_peel := iteratedFDeriv_succ_norm_le_sum_euclidPartial (E := E)
          (u := tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
            (iteratedCovGrad g r s p T) α Idx Jdx)
          (O := chartTargetEuclid (I := I) (M := M) α)
          (chartTargetEuclid_isOpen (I := I) (M := M) α)
          (rawPullR_contDiffOn (I := I) (M := M) g r (s + p)
            (iteratedCovGrad g r s p T) α Idx Jdx) j hy_mem
        have h_sum_le : (∑ m : Fin (Module.finrank ℝ E),
            ‖iteratedFDeriv ℝ j
              (fun z => euclidPartial (E := E) m
                (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                  (iteratedCovGrad g r s p T) α Idx Jdx) z) y‖) ≤
            (Module.finrank ℝ E : ℝ) * (Cm * RHSsum) := by
          calc (∑ m : Fin (Module.finrank ℝ E),
                ‖iteratedFDeriv ℝ j
                  (fun z => euclidPartial (E := E) m
                    (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                      (iteratedCovGrad g r s p T) α Idx Jdx) z) y‖)
              ≤ ∑ _m : Fin (Module.finrank ℝ E), Cm * RHSsum :=
                Finset.sum_le_sum (fun m _ => h_perm m)
            _ = (Module.finrank ℝ E : ℝ) * (Cm * RHSsum) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h_final : ‖iteratedFDeriv ℝ (j + 1)
            (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
              (iteratedCovGrad g r s p T) α Idx Jdx) y‖ ≤
            ((Module.finrank ℝ E : ℝ) * Cstep) * RHSsum := by
          calc ‖iteratedFDeriv ℝ (j + 1)
                (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                  (iteratedCovGrad g r s p T) α Idx Jdx) y‖
              ≤ ((Module.finrank ℝ E) ^ j : ℝ) *
                  ∑ m : Fin (Module.finrank ℝ E),
                    ‖iteratedFDeriv ℝ j
                      (fun z => euclidPartial (E := E) m
                        (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                          (iteratedCovGrad g r s p T) α Idx Jdx) z) y‖ := h_peel
            _ ≤ ((Module.finrank ℝ E) ^ j : ℝ) *
                  ((Module.finrank ℝ E : ℝ) * (Cm * RHSsum)) := by
                apply mul_le_mul_of_nonneg_left h_sum_le (by positivity)
            _ = ((Module.finrank ℝ E : ℝ) * Cstep) * RHSsum := by
                rw [hCstep_def, hCm_def]; ring
        refine le_trans h_final ?_
        apply mul_le_mul_of_nonneg_right (le_max_right _ _) hRHSsum_nn

end Connection
end Geometry
end DifferentialGeometry

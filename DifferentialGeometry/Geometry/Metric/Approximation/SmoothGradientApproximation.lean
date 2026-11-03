module

public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
public import DifferentialGeometry.Geometry.Metric.CompactDerivative
public import DifferentialGeometry.Topology.Manifold.PartitionDerivative

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma abs_fromTangentSpace_real (y : ℝ) (v : TangentSpace 𝓘(ℝ) y) :
    |NormedSpace.fromTangentSpace y v| = ‖v‖ := rfl

theorem exists_contMDiff_approximation_with_mvfderiv_bound_of_local
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (L : ℝ)
    (hlocal : ∀ x : M, ∃ U ∈ 𝓝 x,
      ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
        (∀ y ∈ U, |u y - f y| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ L * Real.sqrt (g.inner y v v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧
      (∀ x, |F x - f x| ≤ ε) ∧
      ∀ x, ∀ v : TangentSpace I x,
        |mvfderiv I F x v| ≤ (L + 1) * Real.sqrt (g.inner x v v) := by
  classical
  by_cases hM : Nonempty M
  · let : Nonempty M := hM
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : RegularSpace M := inferInstance
    choose U hU hloc using hlocal
    have hUopen (x : M) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U x := by
      obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp (hU x)
      exact ⟨W, hWo, hxW, hWU⟩
    choose W hWo hxW hWU using hUopen
    have href (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
        closure V ⊆ W x ∧ IsCompact (closure V) := by
      obtain ⟨V, hVo, hxV, hVW, hVc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton (hWo x)
          (singleton_subset_iff.mpr (hxW x))
      exact ⟨V, hVo, hxV (mem_singleton x), hVW, hVc⟩
    choose V hVo hxV hVW hVc using href
    obtain ⟨c, hc⟩ := (isLindelof_univ (X := M)).indexed_countable_subcover V hVo
      (by intro x _; exact mem_iUnion.mpr ⟨x, hxV x⟩)
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
      (fun n : ℕ => V (c n)) (fun n => hVo (c n))
      (by intro x _; exact hc (mem_univ x))
    have hρV (n : ℕ) : tsupport (ρ n) ⊆ V (c n) := hρ n
    have hcomp (n : ℕ) : HasCompactSupport (ρ n) :=
      (hVc (c n)).of_isClosed_subset (isClosed_tsupport _)
        (fun x hx => subset_closure (hρV n hx))
    choose C hC using fun n : ℕ =>
      DifferentialGeometry.Geometry.exists_metric_mfderiv_bound_of_hasCompactSupport
        (I := I) g ((ρ n).contMDiff.of_le (by simp)) (hcomp n)
    let δ : ℕ → ℝ := fun n => min ε ((1 / 2 : ℝ) ^ (n + 1) / ((C n : ℝ) + 1))
    have hδpos (n : ℕ) : 0 < δ n := by
      apply lt_min hε
      apply div_pos (pow_pos (by norm_num) _)
      positivity
    have hδeps (n : ℕ) : δ n ≤ ε := min_le_left _ _
    have hδC (n : ℕ) : (C n : ℝ) * δ n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      have hden : 0 < (C n : ℝ) + 1 := by positivity
      have h1 : (C n : ℝ) * δ n ≤
          (C n : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) / ((C n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (C n).coe_nonneg
      have h2 : (C n : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) / ((C n : ℝ) + 1)) ≤
          (1 / 2 : ℝ) ^ (n + 1) := by
        rw [mul_div_assoc']
        rw [div_le_iff₀ hden]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]
      exact h1.trans h2
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
      have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact (h.mul_right (1 / 2)).congr (fun n => by rw [pow_succ])
    have hsummable : Summable (fun n : ℕ => (C n : ℝ) * δ n) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hδC hgeom
    have hgeom_tsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      have h := tsum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)
      calc
        (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) =
            ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 2) := by
          apply tsum_congr
          intro n
          rw [pow_succ]
        _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 2) := tsum_mul_right
        _ = 1 := by rw [h]; norm_num
    have hsum_le : (∑' n : ℕ, (C n : ℝ) * δ n) ≤ 1 := by
      calc
        (∑' n : ℕ, (C n : ℝ) * δ n) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
          hsummable.tsum_le_tsum hδC hgeom
        _ = 1 := hgeom_tsum
    choose u hu happ hdu using fun n : ℕ => hloc (c n) (δ n) (hδpos n)
    have hsub (n : ℕ) : tsupport (ρ n) ⊆ W (c n) :=
      fun x hx => hVW (c n) (subset_closure (hρV n hx))
    have huW (n : ℕ) : ContMDiffOn I 𝓘(ℝ) ∞ (u n) (W (c n)) :=
      (hu n).mono (hWU (c n))
    let F : M → ℝ := fun x => ∑ᶠ n, ρ n x * u n x
    have hFs : ContMDiff I 𝓘(ℝ) ∞ F := by
      exact ρ.contMDiff_finsum_smul (fun n x hx =>
        (huW n).contMDiffAt ((hWo (c n)).mem_nhds (hsub n hx)))
    refine ⟨F, hFs, ?_, ?_⟩
    · intro x
      have hball : F x ∈ Metric.closedBall (f x) ε := by
        apply ρ.finsum_smul_mem_convex (mem_univ x) _ (convex_closedBall _ _)
        intro n hn
        have hxs : x ∈ tsupport (ρ n) := subset_tsupport _ hn
        have herror : |u n x - f x| ≤ ε :=
          (happ n x (hWU (c n) (hsub n hxs))).trans (hδeps n)
        simpa only [Metric.mem_closedBall, Real.dist_eq] using herror
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hball
    · intro x v
      have hnorm : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
      have hCabs (n : ℕ) : |mvfderiv I (ρ n) x v| ≤
          (C n : ℝ) * Real.sqrt (g.inner x v v) := by
        have h := hC n x v
        rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
        rw [abs_fromTangentSpace_real]
        exact h
      have hfinite : (∑ n ∈ ρ.fintsupport x, (C n : ℝ) * δ n) ≤
          ∑' n : ℕ, (C n : ℝ) * δ n :=
        hsummable.sum_le_tsum (ρ.fintsupport x) (fun n _ => by positivity)
      have hfinite_le : (∑ n ∈ ρ.fintsupport x, (C n : ℝ) * δ n) ≤ 1 :=
        hfinite.trans hsum_le
      have herr : (∑ n ∈ ρ.fintsupport x,
          |mvfderiv I (ρ n) x v| * |u n x - f x|) ≤
          Real.sqrt (g.inner x v v) := by
        calc
          (∑ n ∈ ρ.fintsupport x, |mvfderiv I (ρ n) x v| * |u n x - f x|) ≤
              ∑ n ∈ ρ.fintsupport x,
                ((C n : ℝ) * Real.sqrt (g.inner x v v)) * δ n := by
            apply Finset.sum_le_sum
            intro n hn
            have hxs : x ∈ tsupport (ρ n) := (ρ.mem_fintsupport_iff x n).mp hn
            exact mul_le_mul (hCabs n) (happ n x (hWU (c n) (hsub n hxs)))
              (abs_nonneg _) (mul_nonneg (C n).coe_nonneg hnorm)
          _ = (∑ n ∈ ρ.fintsupport x, (C n : ℝ) * δ n) *
                Real.sqrt (g.inner x v v) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro n _
            ring
          _ ≤ 1 * Real.sqrt (g.inner x v v) :=
            mul_le_mul_of_nonneg_right hfinite_le hnorm
          _ = Real.sqrt (g.inner x v v) := one_mul _
      have hd := DifferentialGeometry.Topology.Manifold.abs_mvfderiv_partition_finsum_le
        ρ u x (fun n hx => ((huW n).contMDiffAt
          ((hWo (c n)).mem_nhds (hsub n hx))).mdifferentiableAt (by simp))
        v (f x) (L * Real.sqrt (g.inner x v v))
        (fun n hn => hdu n x (hWU (c n) (hsub n (subset_tsupport _ hn))) v)
      change |mvfderiv I F x v| ≤ _ at hd
      linarith
  · let : IsEmpty M := not_nonempty_iff.mp hM
    exact ⟨f, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

end DifferentialGeometry.Geometry.Metric

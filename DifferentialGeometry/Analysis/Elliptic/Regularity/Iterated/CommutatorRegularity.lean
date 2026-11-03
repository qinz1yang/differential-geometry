module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapMixed
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapStep

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic
namespace Regularity
namespace Iterated

open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergIteration
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem tsupport_finsetSum_subset_of_forall
    {ι : Type*} (S : Finset ι) (F : ι → EE → ℝ) {B : Set EE}
    (hB_closed : IsClosed B) (hF : ∀ a ∈ S, tsupport (F a) ⊆ B) :
    tsupport (fun x => ∑ a ∈ S, F a x) ⊆ B := by
  classical
  refine closure_minimal ?_ hB_closed
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxB
  exact hx (Finset.sum_eq_zero (fun a ha => by
    have hax : x ∉ tsupport (F a) := fun h => hxB (hF a ha h)
    exact image_eq_zero_of_notMem_tsupport hax))

theorem tsupport_perturbedSource_subset
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    {u f : EE → ℝ} {S : Set EE} (hS_closed : IsClosed S)
    (hu_S : tsupport u ⊆ S) (hf_S : tsupport f ⊆ S) (l : Fin d) :
    tsupport (perturbedSource (d := d) B u f l) ⊆ S := by
  classical
  set termA : EE → ℝ :=
    fun x => (fderiv ℝ f x) (EuclideanSpace.single l 1) with hA_def
  set termB : EE → ℝ :=
    fun x => (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x with hB_def
  set termC : EE → ℝ :=
    fun x => ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : EE =>
      (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
      (EuclideanSpace.single j 1) with hC_def
  have h_dlf : tsupport termA ⊆ S := by
    rw [hA_def]
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single l 1)).trans hf_S
  have h_dlc_u : tsupport termB ⊆ S := by
    rw [hB_def]
    exact (tsupport_mul_subset_right
      (f := fun x : EE => (fderiv ℝ B.c x) (EuclideanSpace.single l 1))
      (g := u)).trans hu_S
  have h_div_summand : ∀ i j : Fin d, tsupport
      (fun x : EE => (fderiv ℝ (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single j 1)) ⊆ S := by
    intro i j
    refine (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans ?_
    refine (tsupport_mul_subset_right
      (f := fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1))
      (g := fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single i 1))).trans ?_
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hu_S
  have h_row : ∀ i : Fin d, tsupport
      (fun x : EE => ∑ j : Fin d, (fderiv ℝ (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single j 1)) ⊆ S :=
    fun i => tsupport_finsetSum_subset_of_forall Finset.univ _ hS_closed
      (fun j _ => h_div_summand i j)
  have h_div : tsupport termC ⊆ S := by
    rw [hC_def]
    exact tsupport_finsetSum_subset_of_forall Finset.univ _ hS_closed
      (fun i _ => h_row i)
  have h_pert_eq : perturbedSource (d := d) B u f l =
      (fun x => (termA x - termB x) + termC x) := by
    funext x; rw [hA_def, hB_def, hC_def]; unfold perturbedSource; rfl
  rw [h_pert_eq]
  refine closure_minimal ?_ hS_closed
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxS
  apply hx
  have hx1 : termA x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxS (h_dlf h))
  have hx2 : termB x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxS (h_dlc_u h))
  have hx3 : termC x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxS (h_div h))
  rw [hx1, hx2, hx3]; ring

theorem wkpNorm_iteratedPerturbedSource_le
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE)) (m : ℕ)
    {Ω : Set EE} (hΩ_open : IsOpen Ω)
    (hΩ_compact_closure : IsCompact (closure Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : EE → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ idx : Fin m → Fin d,
        iteratedWeakSobolevNorm (d := d) 0 2
            (iteratedPerturbedSource (d := d) B m u f idx) Ω ≤
          ENNReal.ofReal C *
            (iteratedWeakSobolevNorm (d := d) m 2 f Ω + iteratedWeakSobolevNorm (d := d) (m + 1) 2 u
              Ω) := by
  classical
  induction m with
  | zero =>
      refine ⟨1, by norm_num, fun {u f} _hu_cd _hu_compact _hf_cd _hf_compact idx => ?_⟩
      rw [iteratedPerturbedSource_zero, _root_.ENNReal.ofReal_one, one_mul]
      exact le_self_add
  | succ m ih =>
      obtain ⟨C, hC_nn, hC⟩ := ih
      have h_step_data : ∀ l : Fin d, ∃ K : ℝ, 0 ≤ K ∧ ∀ {u f : EE → ℝ},
          ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
          ContDiff ℝ (⊤ : ℕ∞) f →
          MemWkp (d := d) (m + 2) 2 u Ω → MemWkp (d := d) (m + 1) 2 f Ω →
          MemWkp (d := d) m 2 (perturbedSource (d := d) B u f l) Ω ∧
            iteratedWeakSobolevNorm (d := d) m 2 (perturbedSource (d := d) B u f l) Ω ≤
              ENNReal.ofReal K *
                (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                  iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := fun l =>
        perturbedSource_memWkp_of_source_memWkp (d := d) B m hΩ_open
          hΩ_compact_closure l
      choose K_step hK_step_nn hK_step_bound using h_step_data
      set Kmax : ℝ := (Finset.univ : Finset (Fin d)).sup'
        (Finset.univ_nonempty) K_step with hKmax_def
      have hKmax_nn : 0 ≤ Kmax := by
        rw [hKmax_def]
        exact le_trans (hK_step_nn (Classical.arbitrary (Fin d)))
          (Finset.le_sup' K_step (Finset.mem_univ _))
      have hK_step_le_Kmax : ∀ l : Fin d, K_step l ≤ Kmax :=
        fun l => Finset.le_sup' K_step (Finset.mem_univ l)
      refine ⟨C * (Kmax + 1), by positivity,
        fun {u f} hu_cd hu_compact hf_cd hf_compact idx => ?_⟩
      rw [iteratedPerturbedSource_succ]
      set u' : EE → ℝ :=
        fun x => (fderiv ℝ u x) (EuclideanSpace.single (idx 0) 1) with hu'_def
      have hu'_cd : ContDiff ℝ (⊤ : ℕ∞) u' := by
        have h_fderiv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
          hu_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        exact (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (idx 0) (1 : ℝ))).contDiff.comp h_fderiv
      have hu'_compact : HasCompactSupport u' :=
        hu_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (idx 0) 1)
      set f' : EE → ℝ := perturbedSource (d := d) B u f (idx 0) with hf'_def
      have hf'_cd : ContDiff ℝ (⊤ : ℕ∞) f' :=
        contDiff_perturbedSource (d := d) B hu_cd hf_cd (idx 0)
      have hf'_compact : HasCompactSupport f' := by
        rw [hf'_def]
        refine HasCompactSupport.of_support_subset_isCompact
          (hu_compact.union hf_compact) ?_
        refine subset_trans (subset_tsupport _) ?_
        exact tsupport_perturbedSource_subset (d := d) B
          (isClosed_tsupport u |>.union (isClosed_tsupport f))
          (subset_union_left) (subset_union_right) (idx 0)
      have h_ih := hC hu'_cd hu'_compact hf'_cd hf'_compact (fun i : Fin m => idx i.succ)
      have hu_mem_succ2 : MemWkp (d := d) (m + 2) 2 u Ω :=
        memWkp_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hu_cd hu_compact
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 2)
      have hf_mem_succ : MemWkp (d := d) (m + 1) 2 f Ω :=
        memWkp_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hf_cd hf_compact
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 1)
      have hf'_norm :=
        (hK_step_bound (idx 0) hu_cd hu_compact hf_cd hu_mem_succ2 hf_mem_succ).2
      have hf'_le :
          iteratedWeakSobolevNorm (d := d) m 2 f' Ω ≤
            ENNReal.ofReal Kmax *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by
        refine hf'_norm.trans ?_
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hK_step_le_Kmax (idx 0))) (zero_le)
      have hu'_le : iteratedWeakSobolevNorm (d := d) (m + 1) 2 u' Ω ≤
          iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω :=
        wkpNorm_classicalPartial_le (d := d) hΩ_open hu_cd hu_mem_succ2 (idx 0)
      refine h_ih.trans ?_
      rw [ENNReal.ofReal_mul hC_nn, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le)
      calc iteratedWeakSobolevNorm (d := d) m 2 f' Ω + iteratedWeakSobolevNorm (d := d) (m + 1) 2 u'
             Ω
          ≤ (ENNReal.ofReal Kmax *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω)) +
              iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω :=
            add_le_add hf'_le hu'_le
        _ ≤ ENNReal.ofReal Kmax *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) +
              (1 : ℝ≥0∞) * (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by
            refine add_le_add le_rfl ?_
            rw [one_mul]
            exact le_add_self
        _ = (ENNReal.ofReal Kmax + 1) *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by rw [add_mul]
        _ = ENNReal.ofReal (Kmax + 1) *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by
            rw [ENNReal.ofReal_add hKmax_nn (by norm_num : (0 : ℝ) ≤ 1),
              _root_.ENNReal.ofReal_one]

end Iterated
end Regularity
end Elliptic
end Analysis
end DifferentialGeometry

end

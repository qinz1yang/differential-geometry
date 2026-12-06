module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import DifferentialGeometry.Geometry.Metric.MarkerRecovery
public import DifferentialGeometry.Analysis.Calculus.FDeriv.ZeroBlock

@[expose] public section

open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Collapse

variable {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

abbrev BlockSpace (V : κ → Type*) : Type _ :=
  PiLp 2 fun i => WithLp 2 (V i × ℝ)

noncomputable def blockMap {M : Type*} (R ζ : κ → M → ℝ) (η : ∀ i, M → V i) (p : M) :
    BlockSpace V :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 ((R i p * ζ i p) • η i p, R i p * ζ i p)

section Basic

variable {M : Type*} (R ζ : κ → M → ℝ) (η : ∀ i, M → V i)

theorem blockMap_apply (p : M) (i : κ) :
    blockMap R ζ η p i = WithLp.toLp 2 ((R i p * ζ i p) • η i p, R i p * ζ i p) := rfl

theorem blockMap_apply_fst (p : M) (i : κ) :
    (blockMap R ζ η p i).fst = (R i p * ζ i p) • η i p := rfl

theorem blockMap_apply_snd (p : M) (i : κ) :
    (blockMap R ζ η p i).snd = R i p * ζ i p := rfl

theorem blockMap_marker_one {M : Type*} (R ζ : κ → M → ℝ) (η : ∀ i, M → V i) {i : κ}
    {x y : M} (hR : R i x = R i y) (hR0 : R i y ≠ 0) (hy : ζ i y = 1)
    (h : blockMap R ζ η x i = blockMap R ζ η y i) : ζ i x = 1 ∧ η i x = η i y := by
  have h2 : (blockMap R ζ η x i).snd = (blockMap R ζ η y i).snd := by rw [h]
  have h1 : (blockMap R ζ η x i).fst = (blockMap R ζ η y i).fst := by rw [h]
  rw [blockMap_apply_snd, blockMap_apply_snd, hR, hy, mul_one] at h2
  have hx : ζ i x = 1 := mul_left_cancel₀ hR0 (h2.trans (mul_one _).symm)
  refine ⟨hx, ?_⟩
  rw [blockMap_apply_fst, blockMap_apply_fst, hR, hy, hx] at h1
  exact smul_right_injective _ (by rwa [mul_one]) h1

theorem blockMap_congr_of_eqOn [TopologicalSpace M] {U : κ → Set M} {η' : ∀ i, M → V i}
    (hsupp : ∀ i, tsupport (ζ i) ⊆ U i) (hη : ∀ i, EqOn (η i) (η' i) (U i)) :
    blockMap R ζ η = blockMap R ζ η' := by
  funext p
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  by_cases hp : p ∈ U i
  · simp only [hη i hp]
  · have hz : ζ i p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hsupp i h)
    simp [hz]

theorem blockMap_marker_mem_Icc {p : M} {i : κ} (hR : 0 ≤ R i p) (hζ : ζ i p ∈ Icc 0 1) :
    (blockMap R ζ η p i).snd ∈ Icc 0 (R i p) := by
  rw [blockMap_apply_snd]
  exact ⟨mul_nonneg hR hζ.1, mul_le_of_le_one_right hR hζ.2⟩

theorem norm_blockMap_fst_le {p : M} {i : κ} {C : ℝ} (hR : 0 ≤ R i p) (hζ : 0 ≤ ζ i p)
    (hC : ζ i p ≠ 0 → ‖η i p‖ ≤ C) :
    ‖(blockMap R ζ η p i).fst‖ ≤ C * (blockMap R ζ η p i).snd := by
  rw [blockMap_apply_fst, blockMap_apply_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hR hζ)]
  by_cases h0 : ζ i p = 0
  · simp [h0]
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC h0) (mul_nonneg hR hζ)

end Basic

theorem fderiv_apply_own_block {κ E : Type*} [Finite κ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : κ → Type*} [(i : κ) → NormedAddCommGroup (V i)]
    [(i : κ) → InnerProductSpace ℝ (V i)] (f : E → BlockSpace V) (t : κ)
    (L : E →L[ℝ] V t) (c : ℝ) (hown : ∀ u, f u t = WithLp.toLp 2 (L u, c))
    (u₀ : E) (hd : DifferentiableAt ℝ f u₀) (v : E) :
    fderiv ℝ f u₀ v t = WithLp.toLp 2 (L v, 0) := by
  have := Fintype.ofFinite κ
  let proj : BlockSpace V →L[ℝ] WithLp 2 (V t × ℝ) :=
    PiLp.proj (𝕜 := ℝ) 2 (fun i => WithLp 2 (V i × ℝ)) t
  have hp : HasFDerivAt (fun y : E => ((L y, c) : V t × ℝ))
      (L.prod (0 : E →L[ℝ] ℝ)) u₀ :=
    L.hasFDerivAt.prodMk (hasFDerivAt_const c u₀)
  have h2 := ((WithLp.prodContinuousLinearEquiv 2 ℝ (V t) ℝ).symm :
    (V t × ℝ) →L[ℝ] WithLp 2 (V t × ℝ)).hasFDerivAt.comp u₀ hp
  have h1 : HasFDerivAt (fun u => proj (f u)) (proj.comp (fderiv ℝ f u₀)) u₀ :=
    proj.hasFDerivAt.comp _ hd.hasFDerivAt
  have heq : (fun u => proj (f u)) =
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (V t) ℝ).symm :
        (V t × ℝ) →L[ℝ] WithLp 2 (V t × ℝ)) ∘
        fun y : E => ((L y, c) : V t × ℝ)) := by
    funext u
    exact hown u
  rw [heq] at h1
  have h3 := congrArg (fun L' : E →L[ℝ] WithLp 2 (V t × ℝ) => L' v) (h1.unique h2)
  simpa [proj] using h3

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]

theorem contMDiff_blockMap [Fintype κ] {n : WithTop ℕ∞} {R ζ : κ → M → ℝ} {η : ∀ i, M → V i}
    {U : κ → Set M} (hU : ∀ i, IsOpen (U i)) (hη : ∀ i, ContMDiffOn I 𝓘(ℝ, V i) n (η i) (U i))
    (hζ : ∀ i, ContMDiff I 𝓘(ℝ) n (ζ i)) (hR : ∀ i, ContMDiff I 𝓘(ℝ) n (R i))
    (hsupp : ∀ i, tsupport (ζ i) ⊆ U i) :
    ContMDiff I 𝓘(ℝ, BlockSpace V) n (blockMap R ζ η) := by
  have hpi : ContMDiff I 𝓘(ℝ, ∀ i, WithLp 2 (V i × ℝ)) n
      (fun p i => WithLp.toLp 2 ((R i p * ζ i p) • η i p, R i p * ζ i p)) := by
    refine contMDiff_pi_module_iff.2 fun i => ?_
    have hmark : ContMDiff I 𝓘(ℝ) n fun p => R i p * ζ i p := by
      have h := (hR i).smul (hζ i)
      exact h
    have hvec : ContMDiff I 𝓘(ℝ, V i) n fun p => (R i p * ζ i p) • η i p := by
      intro p
      by_cases hp : p ∈ tsupport (ζ i)
      · have hηp : ContMDiffAt I 𝓘(ℝ, V i) n (η i) p :=
          (hη i).contMDiffAt ((hU i).mem_nhds (hsupp i hp))
        exact ContMDiffAt.smul (hmark p) hηp
      · have hev : (fun q => (R i q * ζ i q) • η i q) =ᶠ[𝓝 p] fun _ => (0 : V i) := by
          filter_upwards [(isClosed_tsupport (ζ i)).isOpen_compl.mem_nhds hp] with q hq
          rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul]
        exact (contMDiffAt_const).congr_of_eventuallyEq hev
    have hprod : ContMDiff I 𝓘(ℝ, V i × ℝ) n
        fun p => ((R i p * ζ i p) • η i p, R i p * ζ i p) := hvec.prodMk_space hmark
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (V i) ℝ).symm :
      (V i × ℝ) →L[ℝ] WithLp 2 (V i × ℝ)).contMDiff.comp hprod
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun i => WithLp 2 (V i × ℝ)).symm :
    (∀ i, WithLp 2 (V i × ℝ)) →L[ℝ] BlockSpace V).contMDiff.comp hpi

end Smooth

section Restrict

variable [DecidableEq κ]

noncomputable def blockRestrict (s : Finset κ) : BlockSpace V →L[ℝ] BlockSpace V :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun i => WithLp 2 (V i × ℝ)).symm :
      (∀ i, WithLp 2 (V i × ℝ)) →L[ℝ] BlockSpace V).comp
    ((ContinuousLinearMap.pi fun i =>
        if i ∈ s then ContinuousLinearMap.proj i else 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun i => WithLp 2 (V i × ℝ) :
        BlockSpace V →L[ℝ] ∀ i, WithLp 2 (V i × ℝ)))

theorem blockRestrict_apply (s : Finset κ) (x : BlockSpace V) (i : κ) :
    blockRestrict s x i = if i ∈ s then x i else 0 := by
  by_cases h : i ∈ s <;> simp [blockRestrict, h]

theorem blockRestrict_comp (s t : Finset κ) :
    (blockRestrict (V := V) t).comp (blockRestrict s) = blockRestrict (s ∩ t) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, blockRestrict_apply, Finset.mem_inter]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

theorem norm_blockRestrict_apply_le [Fintype κ] (s : Finset κ) (x : BlockSpace V) :
    ‖blockRestrict s x‖ ≤ ‖x‖ := by
  have h : ‖blockRestrict s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [blockRestrict_apply]
    split_ifs <;> simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_blockRestrict_le [Fintype κ] (s : Finset κ) : ‖blockRestrict (V := V) s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_blockRestrict_apply_le s x

theorem blockRestrict_univ [Fintype κ] :
    blockRestrict (V := V) Finset.univ = ContinuousLinearMap.id ℝ _ := by
  ext x i
  simp [blockRestrict_apply]

theorem blockRestrict_of_subset {s t : Finset κ} (hst : s ⊆ t) (y : BlockSpace V) :
    blockRestrict s (blockRestrict t y) = blockRestrict s y ∧
      blockRestrict t (blockRestrict s y) = blockRestrict s y := by
  constructor
  · have h := congrArg (fun L => L y) (blockRestrict_comp (V := V) t s)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, Finset.inter_eq_right.mpr hst]
  · have h := congrArg (fun L => L y) (blockRestrict_comp (V := V) s t)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, Finset.inter_eq_left.mpr hst]

end Restrict

section Scale

variable {M : Type*}

noncomputable def scaleRadius (iρ : κ) (σ : ℝ) (x : BlockSpace V) : ℝ := σ * (x iρ).snd

theorem scaleRadius_blockMap {R ζ : κ → M → ℝ} {η : ∀ i, M → V i} {iρ : κ} {ρ : M → ℝ}
    (hR : ∀ p, R iρ p = ρ p) (hζ : ∀ p, ζ iρ p = 1) (σ : ℝ) (p : M) :
    scaleRadius iρ σ (blockMap R ζ η p) = σ * ρ p := by
  rw [scaleRadius, blockMap_apply_snd, hR, hζ, mul_one]

theorem scale_eq_of_blockMap_eq {R ζ : κ → M → ℝ} {η : ∀ i, M → V i} {iρ : κ} {ρ : M → ℝ}
    (hR : ∀ p, R iρ p = ρ p) (hζ : ∀ p, ζ iρ p = 1) {p q : M}
    (hpq : blockMap R ζ η p = blockMap R ζ η q) : ρ p = ρ q := by
  have := scaleRadius_blockMap (η := η) hR hζ 1 p
  rw [hpq, scaleRadius_blockMap hR hζ, one_mul, one_mul] at this
  exact this.symm

omit [∀ i, InnerProductSpace ℝ (V i)] in
theorem abs_scaleRadius_sub_le [Fintype κ] (iρ : κ) {σ : ℝ} (hσ : 0 ≤ σ) (x y : BlockSpace V) :
    |scaleRadius iρ σ x - scaleRadius iρ σ y| ≤ σ * ‖x - y‖ := by
  rw [scaleRadius, scaleRadius, ← mul_sub, abs_mul, abs_of_nonneg hσ]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  calc |(x iρ).snd - (y iρ).snd| = ‖((x - y) iρ).snd‖ := by
        rw [PiLp.sub_apply, Real.norm_eq_abs]; rfl
    _ ≤ ‖(x - y) iρ‖ := by apply WithLp.norm_snd_le
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le _ _

theorem exists_scaleRadius_bounds [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {R ζ : κ → M → ℝ} {η : ∀ i, M → V i} {iρ : κ} {ρ : M → ℝ} (hR : ∀ p, R iρ p = ρ p)
    (hζ : ∀ p, ζ iρ p = 1) (hρc : Continuous ρ) (hρ : ∀ p, 0 < ρ p) {σ : ℝ} (hσ : 0 < σ) :
    ∃ m Mx : ℝ, 0 < m ∧ ∀ p, m ≤ scaleRadius iρ σ (blockMap R ζ η p) ∧
      scaleRadius iρ σ (blockMap R ζ η p) ≤ Mx := by
  obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hρc.continuousOn
  obtain ⟨p₁, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hρc.continuousOn
  refine ⟨σ * ρ p₀, σ * ρ p₁, mul_pos hσ (hρ p₀), fun p => ?_⟩
  rw [scaleRadius_blockMap hR hζ]
  exact ⟨mul_le_mul_of_nonneg_left (hmin (mem_univ p)) hσ.le,
    mul_le_mul_of_nonneg_left (hmax (mem_univ p)) hσ.le⟩

end Scale

section Marker

variable {M : Type*} {R ζ : κ → M → ℝ} {η : ∀ i, M → V i}

private theorem blockMap_apply_sub_eq_smul {p q : M} {i : κ} {r : ℝ} (hRi : ∀ y, R i y = r)
    (hp : ζ i p = 1) :
    blockMap R ζ η q i - blockMap R ζ η p i =
      r • (WithLp.toLp 2 (ζ i q • η i q, ζ i q) - WithLp.toLp 2 (η i p, (1 : ℝ))) := by
  rw [blockMap_apply, blockMap_apply, hRi, hRi, hp, smul_sub, ← WithLp.toLp_smul,
    ← WithLp.toLp_smul, Prod.smul_mk, Prod.smul_mk, smul_smul, smul_eq_mul, smul_eq_mul, mul_one]

variable [TopologicalSpace M] [Fintype κ] [DecidableEq κ]

theorem marker_recovery_of_blockMap_dist {U : κ → Set M} (s : Finset κ) {i : κ} (hi : i ∈ s)
    {r A e : ℝ} (hr : 0 < r) (hRi : ∀ y, R i y = r) (hsupp : tsupport (ζ i) ⊆ U i) {p q : M}
    (hp : ζ i p = 1) (hA : ‖η i p‖ ≤ A) (he : 0 < e) (he1 : e < 1)
    (hq : ‖blockRestrict s (blockMap R ζ η q) - blockRestrict s (blockMap R ζ η p)‖ < e * r) :
    1 - e < ζ i q ∧ q ∈ U i ∧ ‖η i q - η i p‖ < (1 + A) * e / (1 - e) := by
  have hblock : ‖blockMap R ζ η q i - blockMap R ζ η p i‖ < e * r := by
    refine lt_of_le_of_lt ?_ hq
    have := PiLp.norm_apply_le
      (blockRestrict s (blockMap R ζ η q) - blockRestrict s (blockMap R ζ η p)) i
    simpa [blockRestrict_apply, hi] using this
  rw [blockMap_apply_sub_eq_smul hRi hp, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_comm e r] at hblock
  have hdist : dist (WithLp.toLp 2 (ζ i q • η i q, ζ i q)) (WithLp.toLp 2 (η i p, (1 : ℝ))) < e := by
    rw [dist_eq_norm]; exact lt_of_mul_lt_mul_left hblock hr.le
  obtain ⟨hζq, hη⟩ := DifferentialGeometry.MetricGeometry.norm_coordinate_sub_lt_of_block_dist he he1 hA hdist
  refine ⟨hζq, hsupp (subset_tsupport _ ?_), hη⟩
  rw [mem_support]
  linarith

end Marker

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Collapse

section ScaleBlock

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smul_fullBlock (R r : ℝ) (η : F) :
    r⁻¹ • (WithLp.toLp 2 ((R * 1) • η, R * 1) : WithLp 2 (F × ℝ)) =
      WithLp.toLp 2 ((R / r) • η, R / r) := by
  rw [← WithLp.toLp_smul, Prod.smul_mk, smul_smul, smul_eq_mul, mul_one, div_eq_inv_mul]

end ScaleBlock

section Segment

variable {κ : Type}

theorem segment_apply_mem (t : κ) {x y z : BlockSpace (fun _ : κ => EuclideanSpace ℝ (Fin 2))}
    (hz : z ∈ segment ℝ x y) : z t ∈ segment ℝ (x t) (y t) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact ⟨a, b, ha, hb, hab, rfl⟩

end Segment

section Singleton

variable {κ : Type*} [Finite κ] [DecidableEq κ]

theorem blockRestrict_singleton_eq_zero (t : κ)
    (w : BlockSpace (fun _ : κ => EuclideanSpace ℝ (Fin 2))) (hw : w t = 0) :
    blockRestrict {t} w = 0 := by
  have := Fintype.ofFinite κ
  refine PiLp.ext fun s => ?_
  rw [blockRestrict_apply]
  split_ifs with hs
  · rw [Finset.mem_singleton.mp hs, hw]
    rfl
  · rfl

end Singleton

section RestrictLaws

variable {κ : Type*} [DecidableEq κ] {V : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

theorem blockRestrict_idem (s : Finset κ) :
    (blockRestrict (V := V) s).comp (blockRestrict s) = blockRestrict s := by
  rw [blockRestrict_comp, Finset.inter_self]

theorem inner_blockRestrict [Fintype κ] (s : Finset κ) (x y : BlockSpace V) :
    ⟪blockRestrict s x, y⟫_ℝ = ⟪x, blockRestrict s y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blockRestrict_apply, blockRestrict_apply]
  split_ifs <;> simp

end RestrictLaws

section OwnBlock

variable {κ : Type*} [Finite κ]

theorem own_block_fderiv (f : EuclideanSpace ℝ (Fin 2) → BlockSpace (fun _ : κ => EuclideanSpace ℝ (Fin 2)))
    (t : κ) (hown : ∀ u, f u t = WithLp.toLp 2 (u, (1 : ℝ))) (u₀ : EuclideanSpace ℝ (Fin 2))
    (hd : DifferentiableAt ℝ f u₀) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ f u₀ v t = WithLp.toLp 2 (v, (0 : ℝ)) := by
  exact fderiv_apply_own_block f t (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 hown u₀ hd v

end OwnBlock

section BlockMapClose

variable {M W : Type*} [TopologicalSpace M] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_sub_lt_of_blockMap_close (η₀ : M → W) {r e A : ℝ} (hr : 0 < r)
    (he : 0 < e) (he1 : e < 1) {p q : M} (hA : ‖η₀ p‖ ≤ A)
    (hq : ‖blockMap (V := fun _ : Fin 1 => W) (fun _ _ => r) (fun _ _ => 1) (fun _ => η₀) q -
      blockMap (V := fun _ : Fin 1 => W) (fun _ _ => r) (fun _ _ => 1) (fun _ => η₀) p‖ <
        e * r) :
    ‖η₀ q - η₀ p‖ < (1 + A) * e / (1 - e) := by
  have h := marker_recovery_of_blockMap_dist (κ := Fin 1) (V := fun _ => W)
    (R := fun _ _ => r) (ζ := fun _ _ => 1) (η := fun _ => η₀) (U := fun _ => univ) Finset.univ
    (Finset.mem_univ 0) hr (fun _ => rfl) (subset_univ _) rfl hA he he1
    (by rwa [blockRestrict_univ])
  exact h.2.2

end BlockMapClose

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Collapse

section NormSubBlock

variable {κ : Type*} [Fintype κ] {V : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

theorem norm_sub_block_of_fullBlock_eq {y m : BlockSpace V} {r e R : ℝ} (t : κ) {η : V t}
    (h : ‖r⁻¹ • y - m‖ < e) (hy : y t = WithLp.toLp 2 ((R * 1) • η, R * 1)) :
    ‖(WithLp.toLp 2 ((R / r) • η, R / r) : WithLp 2 (V t × ℝ)) - m t‖ < e := by
  have h1 : ‖(r⁻¹ • y - m) t‖ ≤ ‖r⁻¹ • y - m‖ := PiLp.norm_apply_le _ _
  have h2 : (r⁻¹ • y - m) t = r⁻¹ • y t - m t := rfl
  rw [h2, hy, DifferentialGeometry.Geometry.Metric.smul_fullBlock] at h1
  exact lt_of_le_of_lt h1 h

end NormSubBlock

section Lipschitz

variable {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]

theorem lipschitzWith_blockSpace_snd [Fintype κ] (t : κ) :
    LipschitzWith 1 (fun y : BlockSpace V => (y t).snd) :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (WithLp.dist_snd_le (y t) (y' t)).trans (PiLp.dist_apply_le y y' t)

end Lipschitz

section BlockSpaceAPI

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem BlockSpace.dist_lt_of_eq {y x : BlockSpace (fun _ : ι ⊕ κ => EuclideanSpace ℝ (Fin 2))} {t : ι}
    {u v : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)} (hy : y (Sum.inl t) = u)
    (hx : x (Sum.inl t) = v) {r : ℝ} (h : dist y x < r) : dist u v < r := by
  rw [← hy, ← hx]
  exact (PiLp.dist_apply_le y x (Sum.inl t)).trans_lt h

end BlockSpaceAPI

section BlockSpaceDeriv

variable {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, InnerProductSpace ℝ (W i)]

theorem BlockSpace.fderiv_eq_zero_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → BlockSpace W) (t : κ) (hc : ∀ u, Φ u t = 0) (a h : E) :
    fderiv ℝ Φ a h t = 0 := by
  have := Fintype.ofFinite κ
  by_cases hd : DifferentiableAt ℝ Φ a
  · have hzero := DifferentialGeometry.Analysis.clm_apply_fderiv_eq_zero
      (L := PiLp.proj (𝕜 := ℝ) 2 (fun i => WithLp 2 (W i × ℝ)) t) hd
      (Filter.Eventually.of_forall fun u => by simp [hc u]) h
    simpa using hzero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

end BlockSpaceDeriv

section BlockRestrictRange

variable {κ : Type*} [DecidableEq κ] {V : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

theorem mem_range_blockRestrict_iff {s : Finset κ} {v : BlockSpace V} :
    v ∈ (blockRestrict (V := V) s).range ↔ blockRestrict s v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    change (blockRestrict s).comp (blockRestrict s) w = blockRestrict s w
    rw [DifferentialGeometry.Geometry.Metric.blockRestrict_idem]
  · intro h
    exact ⟨v, h⟩

end BlockRestrictRange


section BlockSpaceMarkerConst

variable {κ : Type*} [Finite κ]

theorem BlockSpace.snd_fderiv_eq_zero_of_const (Φ : ℝ → BlockSpace (fun _ : κ => EuclideanSpace ℝ (Fin 2)))
    (t : κ) (c : ℝ) (hc : ∀ u, (Φ u t).snd = c) (u v : ℝ) :
    ((fderiv ℝ Φ u v) t).snd = 0 := by
  have := Fintype.ofFinite κ
  let L : BlockSpace (fun _ : κ => EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (PiLp.proj 2 (fun _ : κ => WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) t)
  have hL : ∀ y, L y = (y t).snd := fun y => by simp [L]
  by_cases hd : DifferentiableAt ℝ Φ u
  · have h1 : HasFDerivAt (fun y => L (Φ y)) (L.comp (fderiv ℝ Φ u)) u :=
      L.hasFDerivAt.comp u hd.hasFDerivAt
    have h2 : HasFDerivAt (fun y => L (Φ y)) (0 : ℝ →L[ℝ] ℝ) u :=
      (hasFDerivAt_const c u).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          change L (Φ y) = c
          rw [hL, hc y])
    have h3 := h1.unique h2
    have h4 := congrArg (fun L' : ℝ →L[ℝ] ℝ => L' v) h3
    simpa [hL] using h4
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

end BlockSpaceMarkerConst

section BlockSpaceNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem BlockSpace.norm_inl_sub_le (y x : BlockSpace (fun _ : ι ⊕ κ => EuclideanSpace ℝ (Fin 2))) (t : ι) :
    ‖y (Sum.inl t) - x (Sum.inl t)‖ ≤ ‖y - x‖ := by
  simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (y - x) (Sum.inl t)

end BlockSpaceNorm

section BlockRestrictStar

variable {κ : Type*} [DecidableEq κ] {V : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
variable [Fintype κ] [∀ i, FiniteDimensional ℝ (V i)]

theorem blockRestrict_eq_starProjection (s : Finset κ) :
    ((blockRestrict (V := V) s).range).starProjection = blockRestrict s := by
  have hP : IsStarProjection (blockRestrict (V := V) s) := by
    refine ⟨DifferentialGeometry.Geometry.Metric.blockRestrict_idem s, ?_⟩
    refine ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_
    exact ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      fun x y => DifferentialGeometry.Geometry.Metric.inner_blockRestrict s x y).symm
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  exact h.symm

omit [Fintype κ] [∀ i, FiniteDimensional ℝ (V i)] in
theorem range_fderiv_le_range_blockRestrict [Finite κ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset κ) (f : E → BlockSpace V)
    (hf : ∀ u, blockRestrict s (f u) = f u) (a : E) :
    (fderiv ℝ f a).range ≤ (blockRestrict (V := V) s).range := by
  cases nonempty_fintype κ
  by_cases hd : DifferentiableAt ℝ f a
  · have hcomp : HasFDerivAt (fun u => blockRestrict (V := V) s (f u))
        ((blockRestrict (V := V) s).comp (fderiv ℝ f a)) a :=
      (blockRestrict (V := V) s).hasFDerivAt.comp a hd.hasFDerivAt
    have hfun : (fun u => blockRestrict (V := V) s (f u)) = f := funext hf
    rw [hfun] at hcomp
    rw [hcomp.fderiv]
    rintro v ⟨w, rfl⟩
    exact ⟨fderiv ℝ f a w, rfl⟩
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rintro v ⟨w, rfl⟩
    exact ⟨0, by simp⟩

end BlockRestrictStar

end DifferentialGeometry.Geometry.Collapse

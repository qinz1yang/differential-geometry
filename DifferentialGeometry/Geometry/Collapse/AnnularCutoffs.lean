module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.AnnularCutoffComp
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_pairwise_disjoint_annular_cutoffs {M : Type u} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [ProperSpace M] (g : SmoothRiemannianMetric I M) (J : Set M)
    (r : M → ℝ) (hr : ∀ i, 0 < r i) (hdisj : J.PairwiseDisjoint fun i => ball i (r i))
    (η : M → M → ℝ) (O : M → Set M) {ε e : ℝ} (hε : 0 ≤ ε) (he : e < 1 / 40)
    (hηc : ∀ i ∈ J, Continuous (η i)) (hO : ∀ i ∈ J, IsOpen (O i))
    (hηO : ∀ i ∈ J, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) (O i))
    (hband : ∀ i ∈ J, η i ⁻¹' Icc (1 / 5 : ℝ) (9 / 10) ⊆ O i)
    (hclose : ∀ i ∈ J, ∀ x, |η i x - (r i)⁻¹ * dist x i| < e)
    (hgrad : ∀ i ∈ J, ∀ q ∈ η i ⁻¹' Icc (1 / 5 : ℝ) (9 / 10),
      Real.sqrt ((scaleMetric ((r i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hr i)) 2) g).inner q
        (gradFun (scaleMetric ((r i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hr i)) 2) g) (η i) q)
        (gradFun (scaleMetric ((r i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hr i)) 2) g) (η i) q)) ≤
        1 + ε) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ i ∈ J,
        let ζ : M → ℝ := fun x => annularCutoff cutoffProfile (η i x)
        let gr := scaleMetric ((r i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hr i)) 2) g
        ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, η i x ∈ Icc (3 / 10 : ℝ) (4 / 5) → ζ x = 1) ∧
        tsupport ζ ⊆ {x | (1 / 5 - e) * r i < dist x i ∧ dist x i < (9 / 10 + e) * r i} ∧
        tsupport ζ ⊆ ball i (r i) ∧ HasCompactSupport ζ ∧
        (∀ q, Real.sqrt (gr.inner q (gradFun gr ζ q) (gradFun gr ζ q)) ≤ L * (1 + ε)) ∧
        ball i (r i / 10) ⊆ {x | η i x < 1 / 5}) ∧
      J.PairwiseDisjoint fun i => tsupport fun x => annularCutoff cutoffProfile (η i x) := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_annularCutoff_le cutoffProfile_contDiff
    (fun t ht => cutoffProfile_eq_zero ht)
  have key : ∀ i ∈ J,
      let ζ : M → ℝ := fun x => annularCutoff cutoffProfile (η i x)
      let gr := scaleMetric ((r i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hr i)) 2) g
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, η i x ∈ Icc (3 / 10 : ℝ) (4 / 5) → ζ x = 1) ∧
      tsupport ζ ⊆ {x | (1 / 5 - e) * r i < dist x i ∧ dist x i < (9 / 10 + e) * r i} ∧
      tsupport ζ ⊆ ball i (r i) ∧ HasCompactSupport ζ ∧
      (∀ q, Real.sqrt (gr.inner q (gradFun gr ζ q) (gradFun gr ζ q)) ≤ L * (1 + ε)) ∧
      ball i (r i / 10) ⊆ {x | η i x < 1 / 5} := by
    intro i hi ζ gr
    have hri := hr i
    have h31 := by
      letI : MetricSpace M := (inferInstance : MetricSpace M).rescale (r i)⁻¹ (inv_pos.mpr hri)
      exact DifferentialGeometry.Analysis.annularCutoff_comp_radial (I := I) cutoffProfile_contDiff cutoffProfile_mem_Icc
        (fun t ht => cutoffProfile_eq_one ht) (fun t ht => cutoffProfile_eq_zero ht) gr i
        hε (hηc i hi) (hO i hi) (hηO i hi) (hband i hi) (hclose i hi) (hgrad i hi) hL
    obtain ⟨hsm, hrange, hone, hsupp, hgr⟩ := h31
    have hsupp' : tsupport ζ ⊆
        {x | (1 / 5 - e) * r i < dist x i ∧ dist x i < (9 / 10 + e) * r i} := by
      intro x hx
      obtain ⟨h1, h2⟩ := hsupp hx
      have h1' : 1 / 5 - e < (r i)⁻¹ * dist x i := h1
      have h2' : (r i)⁻¹ * dist x i < 9 / 10 + e := h2
      rw [inv_mul_eq_div, lt_div_iff₀ hri] at h1'
      rw [inv_mul_eq_div, div_lt_iff₀ hri] at h2'
      exact ⟨h1', h2'⟩
    have hball : tsupport ζ ⊆ ball i (r i) := by
      intro x hx
      rw [mem_ball]
      have h := (hsupp' hx).2
      nlinarith
    refine ⟨hsm, hrange, hone, hsupp', hball, ?_, hgr, ?_⟩
    · exact IsCompact.of_isClosed_subset (isCompact_closedBall i (r i)) (isClosed_tsupport _)
        (hball.trans ball_subset_closedBall)
    · intro x hx
      rw [mem_ball] at hx
      have h := abs_lt.mp (hclose i hi x)
      have hd : (r i)⁻¹ * dist x i < 1 / 10 := by
        rw [inv_mul_eq_div, div_lt_iff₀ hri]
        linarith
      change η i x < 1 / 5
      linarith [h.2]
  refine ⟨L, hL0, key, ?_⟩
  exact hdisj.mono_on fun i hi => (key i hi).2.2.2.2.1

end DifferentialGeometry.Geometry.Collapse

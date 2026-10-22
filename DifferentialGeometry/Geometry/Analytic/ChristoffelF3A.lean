import DifferentialGeometry.Geometry.Analytic.ChartIndependenceF3A

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Analytic

section Matrix

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

theorem analyticAt_det_F3A {A : E → Matrix ι ι ℝ} {y : E}
    (h : ∀ i j, AnalyticAt ℝ (fun z => A z i j) y) : AnalyticAt ℝ (fun z => (A z).det) y := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i)

theorem analyticAt_inv_apply_F3A {A : E → Matrix ι ι ℝ} {y : E}
    (h : ∀ i j, AnalyticAt ℝ (fun z => A z i j) y) (hdet : (A y).det ≠ 0) (k l : ι) :
    AnalyticAt ℝ (fun z => (A z)⁻¹ k l) y := by
  have hadj : AnalyticAt ℝ (fun z => (A z).adjugate k l) y := by
    simp_rw [Matrix.adjugate_apply]
    refine analyticAt_det_F3A fun i j => ?_
    simp_rw [Matrix.updateRow_apply]
    split_ifs
    · exact analyticAt_const
    · exact h i j
  have hinv : AnalyticAt ℝ (fun z => Ring.inverse (A z).det) y := by
    simp_rw [Ring.inverse_eq_inv']
    exact (analyticAt_det_F3A h).inv hdet
  have heq : (fun z => (A z)⁻¹ k l) = fun z => Ring.inverse (A z).det * (A z).adjugate k l := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hinv.mul hadj

end Matrix

section Christoffel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def metricGram_F3A {ι : Type*} (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : OpenPartialHomeomorph M E) (b : Module.Basis ι ℝ E) (y : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => metricCoeff_F3A G e (b i) (b j) y

def christoffel_F3A {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (b : Module.Basis ι ℝ E) (i j k : ι) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (metricGram_F3A G e b y)⁻¹ k l *
    (fderiv ℝ (metricCoeff_F3A G e (b l) (b j)) y (b i) +
      fderiv ℝ (metricCoeff_F3A G e (b l) (b i)) y (b j) -
      fderiv ℝ (metricCoeff_F3A G e (b i) (b j)) y (b l))

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem mfderiv_symm_injective_F3A {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E} (hy : y ∈ e.target) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (ENat.LEInfty.out : (1 : ℕ∞ω) ≤ ∞) he
  have hmd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt,
      fun z hz => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hz).mdifferentiableWithinAt⟩
  exact hmd.symm.mfderiv_injective hy

theorem metricGram_F3A_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (b : Module.Basis ι ℝ E) {y : E}
    (hy : y ∈ e.target) : (metricGram_F3A G e b y).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set w : E := ∑ i, v i • b i with hw
  have hrepr : b.repr w = v := by
    ext i
    rw [hw, b.repr_sum_self]
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv
    rw [← hrepr, h0, map_zero]
    rfl
  have hquad : metricCoeff_F3A G e w w y = dotProduct v ((metricGram_F3A G e b y).mulVec v) := by
    rw [metricCoeff_F3A_eq_sum_basis G e b, hrepr]
    simp only [dotProduct, Matrix.mulVec, metricGram_F3A, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hpos : 0 < metricCoeff_F3A G e w w y :=
    G.pos _ _ fun h0 => hw0 (mfderiv_symm_injective_F3A he hy (h0.trans (map_zero _).symm))
  rw [hquad, hMv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

theorem IsAnalyticMetricOn_F3A.analyticOnNhd_christoffel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : Set (OpenPartialHomeomorph M E)} {P : Set M} {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : IsAnalyticMetricOn_F3A 𝒜 P G) (hP : IsOpen P)
    (h𝒜 : ∀ e ∈ 𝒜, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {e : OpenPartialHomeomorph M E}
    (he : e ∈ 𝒜) (b : Module.Basis ι ℝ E) (i j k : ι) :
    AnalyticOnNhd ℝ (christoffel_F3A G e b i j k) (e '' (P ∩ e.source)) := by
  have hopen : IsOpen (e '' (P ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hP.inter e.open_source) inter_subset_right
  have hG' : ∀ ξ η : E, AnalyticOnNhd ℝ (metricCoeff_F3A G e ξ η) (e '' (P ∩ e.source)) :=
    fun ξ η => hopen.analyticOn_iff_analyticOnNhd.mp (hG e he ξ η)
  have hD : ∀ (ξ η v : E), AnalyticOnNhd ℝ (fun z => fderiv ℝ (metricCoeff_F3A G e ξ η) z v)
      (e '' (P ∩ e.source)) := fun ξ η v z hz =>
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ((hG' ξ η).fderiv z hz)
  intro y hy
  have hyt : y ∈ e.target := by
    obtain ⟨x, ⟨-, hxe⟩, rfl⟩ := hy
    exact e.map_source hxe
  have hinv : ∀ l, AnalyticAt ℝ (fun z => (metricGram_F3A G e b z)⁻¹ k l) y := fun l =>
    analyticAt_inv_apply_F3A (fun i' j' => hG' (b i') (b j') y hy)
      (metricGram_F3A_det_ne_zero G (h𝒜 e he) b hyt) k l
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (hinv l).mul ?_)
  exact ((hD _ _ _ y hy).add (hD _ _ _ y hy)).sub (hD _ _ _ y hy)

theorem IsAnalyticCompatibleAtlas_F3A.analyticOnNhd_christoffel {ι : Type*} [Fintype ι]
    [DecidableEq ι] {𝒜 : Set (OpenPartialHomeomorph M E)} {P : Set M}
    (h : IsAnalyticCompatibleAtlas_F3A P 𝒜) (hP : IsOpen P)
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hG : IsAnalyticMetricOn_F3A 𝒜 P G)
    {e : OpenPartialHomeomorph M E} (he : e ∈ 𝒜) (b : Module.Basis ι ℝ E) (i j k : ι) :
    AnalyticOnNhd ℝ (christoffel_F3A G e b i j k) (e '' (P ∩ e.source)) :=
  hG.analyticOnNhd_christoffel hP h.mem_maximalAtlas he b i j k

end Christoffel

end DifferentialGeometry.Geometry.Analytic

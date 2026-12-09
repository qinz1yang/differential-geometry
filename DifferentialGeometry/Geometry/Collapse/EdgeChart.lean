module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBCutoff
public import DifferentialGeometry.Geometry.Collapse.Fibration.BorderWitness
public import DifferentialGeometry.Topology.MetricSpace.WithLpProduct
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeBuffer
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section EdgeChart

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}
  {β : ℕ → ℝ} {Λ σs : ℝ} {K : ℕ} {Δ σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem exists_weak_edge_point_of_coarse_border_chart
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {Λ : ℝ} (hlip : LipschitzWith (Real.toNNReal Λ) ρ)
    {i : X} (hi : i ∈ F.centres) (Q : X → WithLp 2 (ℝ × ℝ))
    (hQ0 : Q i = 0) (hQnn : ∀ x, 0 ≤ (Q x).snd)
    (hQd : ∀ x y, (ρ i)⁻¹ * dist x i < 200 * Δ → (ρ i)⁻¹ * dist y i < 200 * Δ →
      |dist (Q x) (Q y) - (ρ i)⁻¹ * dist x y| ≤ τ * Δ)
    (hQlow : ∀ z ∈ closure {y | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'},
      (ρ i)⁻¹ * dist z i < 190 * Δ → (Q z).snd ≤ τ * Δ)
    (hQcov : ∀ t, |t| ≤ 100 * Δ → ∃ a ∈ closure
      {y | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'},
      (ρ i)⁻¹ * dist a i < 190 * Δ ∧
        dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hQval : ∀ x, (ρ i)⁻¹ * dist x i < 100 * Δ →
      |F.coord i x - (Q x).fst| < μ * Δ)
    (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8)
    {q : X} (hq : q ∈ ball i (100 * Δ * ρ i))
    (hηq : |F.coord i q| ≤ 401 / 100 * Δ)
    (htq : F.smoothing q / ρ q ≤ 401 / 100 * Δ) :
    ∃ q' : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ q')⁻¹ (inv_pos.mpr (hρ q'))) q' Δ b' s' ∧
      dist q' i < 41 / 10 * Δ * ρ i ∧ dist q q' < 42 / 10 * Δ * ρ i ∧
      |F.coord i q' - F.coord i q| < Δ / 100 ∧
      F.smoothing q' / ρ q' < Δ / 100 := by
  set A : Set X := closure
    {y : X | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'} with hA
  have hr : 0 < ρ i := hρ i
  have hiA : i ∈ A := F.mem_closure_weakEdge hi
  have hval := F.smoothing_value i hi
  have hD : 0 < Δ * ρ i := mul_pos hΔ hr
  have hμΔ : μ * Δ ≤ Δ / 10 ^ 8 := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using mul_le_mul_of_nonneg_right hμ hΔ.le
  have hτΔ : τ * Δ ≤ Δ / 10 ^ 8 := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using mul_le_mul_of_nonneg_right hτ hΔ.le
  have hμD : μ * (Δ * ρ i) ≤ 1 / 10 ^ 8 * (Δ * ρ i) :=
    mul_le_mul_of_nonneg_right hμ hD.le
  have hΛbound : ((Real.toNNReal Λ : ℝ)) * (100 * Δ * ρ i) ≤ 1 / 10 ^ 8 * ρ i := by
    rcases le_total 0 Λ with h | h
    · rw [Real.coe_toNNReal _ h]
      nlinarith [hlam, hr.le, hΔ.le]
    · rw [Real.toNNReal_of_nonpos h]
      simp only [NNReal.coe_zero, zero_mul]
      nlinarith [hr.le]
  have hΛbound' : ((Real.toNNReal Λ : ℝ)) * (41 / 10 * Δ * ρ i) ≤ 1 / 10 ^ 8 * ρ i := by
    rcases le_total 0 Λ with h | h
    · rw [Real.coe_toNNReal _ h]
      nlinarith [hlam, hr.le, hΔ.le]
    · rw [Real.toNNReal_of_nonpos h]
      simp only [NNReal.coe_zero, zero_mul]
      nlinarith [hr.le]
  have hqd : (ρ i)⁻¹ * dist q i < 100 * Δ := inv_mul_dist_lt_of_mem_ball hr hq
  have hq200 : (ρ i)⁻¹ * dist q i < 200 * Δ := by linarith only [hqd, hΔ]
  have hii : (ρ i)⁻¹ * dist i i < 200 * Δ := by rw [dist_self, mul_zero]; positivity
  set t := (Q q).fst with htdef
  have hqv : |F.coord i q - t| < μ * Δ := hQval q hqd
  have htb : |t| < 401 / 100 * Δ + μ * Δ := by
    have h1 := abs_sub_abs_le_abs_sub t (F.coord i q)
    rw [abs_sub_comm] at h1
    linarith only [h1, hqv, hηq]
  obtain ⟨a, haA, haB, hat⟩ := hQcov t (by linarith only [htb, hμΔ, hΔ])
  have ha200 : (ρ i)⁻¹ * dist a i < 200 * Δ := by linarith only [haB, hΔ]
  have hai : (ρ i)⁻¹ * dist a i ≤ |t| + 2 * (τ * Δ) := by
    have h1 := (abs_le.mp (hQd a i ha200 hii)).1
    rw [hQ0] at h1
    have h2 := dist_triangle (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) 0
    rw [DifferentialGeometry.Metric.WithLp.dist_toLp_zero_eq_abs] at h2
    linarith only [h1, h2, hat]
  obtain ⟨q', hq'E, hq'a⟩ := Metric.mem_closure_iff.mp haA (Δ * ρ i / 1000) (by positivity)
  have hq'a' : (ρ i)⁻¹ * dist q' a < Δ / 1000 := by
    rw [dist_comm, inv_mul_lt_iff₀ hr]
    linarith only [hq'a]
  have hq'i : (ρ i)⁻¹ * dist q' i < 41 / 10 * Δ := by
    have htri : (ρ i)⁻¹ * dist q' i ≤ (ρ i)⁻¹ * dist q' a + (ρ i)⁻¹ * dist a i := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle q' a i) (inv_pos.mpr hr).le
    linarith only [htri, hq'a', hai, htb, hμΔ, hτΔ, hΔ]
  have hq'i' : dist q' i < 41 / 10 * Δ * ρ i := by
    simpa only [mul_comm] using (inv_mul_lt_iff₀ hr).mp hq'i
  have hq'100 : (ρ i)⁻¹ * dist q' i < 100 * Δ := by linarith only [hq'i, hΔ]
  have hq'200 : (ρ i)⁻¹ * dist q' i < 200 * Δ := by linarith only [hq'i, hΔ]
  have hcoord : |F.coord i q' - F.coord i q| < Δ / 100 := by
    have h1 := hQval q' hq'100
    have h2 : |(Q q').fst - (Q a).fst| ≤ (ρ i)⁻¹ * dist q' a + τ * Δ := by
      have h := WithLp.dist_fst_le (Q q') (Q a)
      rw [Real.dist_eq] at h
      linarith only [h, (abs_le.mp (hQd q' a hq'200 ha200)).2]
    have h3 : |(Q a).fst - t| ≤ τ * Δ := by
      have h := WithLp.dist_fst_le (Q a) (WithLp.toLp 2 (t, (0 : ℝ)))
      rw [Real.dist_eq] at h
      exact h.trans hat
    have h4 := abs_sub_le (F.coord i q') ((Q q').fst) ((Q a).fst)
    have h5 := abs_sub_le (F.coord i q') ((Q a).fst) t
    have h6 := abs_sub_le (F.coord i q') t (F.coord i q)
    rw [abs_sub_comm t] at h6
    linarith only [h1, h2, h3, h4, h5, h6, hqv, hq'a', hμΔ, hτΔ, hΔ]
  have hρq : ρ q ≤ ρ i * (1 + 1 / 10 ^ 8) := by
    have h1 := hlip.dist_le_mul q i
    rw [Real.dist_eq] at h1
    have h2 : ((Real.toNNReal Λ : ℝ)) * dist q i ≤
        ((Real.toNNReal Λ : ℝ)) * (100 * Δ * ρ i) :=
      mul_le_mul_of_nonneg_left (le_of_lt hq) (NNReal.coe_nonneg _)
    linarith only [(abs_le.mp (h1.trans h2)).2, hΛbound]
  have hinf : (ρ i)⁻¹ * infDist q A < 4011 / 1000 * Δ := by
    have h1 := (abs_lt.mp (hval q)).1
    have h2 : F.smoothing q ≤ 401 / 100 * Δ * ρ q := by
      rwa [div_le_iff₀ (hρ q)] at htq
    have h3 : 401 / 100 * Δ * ρ q ≤ 401 / 100 * Δ * (ρ i * (1 + 1 / 10 ^ 8)) :=
      mul_le_mul_of_nonneg_left hρq (by positivity)
    rw [inv_mul_lt_iff₀ hr]
    linarith only [h1, h2, h3, hμD, hD]
  have hsnd : (Q q).snd ≤ 4011 / 1000 * Δ + 2 * (τ * Δ) := by
    have hinf' : infDist q A < ρ i * (4011 / 1000 * Δ) := (inv_mul_lt_iff₀ hr).mp hinf
    obtain ⟨z, hzA, hz⟩ := (infDist_lt_iff ⟨i, hiA⟩).mp hinf'
    have hzq : (ρ i)⁻¹ * dist q z < 4011 / 1000 * Δ := by
      rw [inv_mul_lt_iff₀ hr]
      linarith only [hz]
    have hzi : (ρ i)⁻¹ * dist z i < 190 * Δ := by
      have htri := dist_triangle z q i
      rw [dist_comm z q] at htri
      have htri' : (ρ i)⁻¹ * dist z i ≤ (ρ i)⁻¹ * dist q z + (ρ i)⁻¹ * dist q i := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left htri (inv_pos.mpr hr).le
      linarith only [htri', hzq, hqd, hΔ]
    have hz200 : (ρ i)⁻¹ * dist z i < 200 * Δ := by linarith only [hzi, hΔ]
    have h1 := (abs_le.mp (hQd q z hq200 hz200)).2
    have h2 : (Q q).snd - (Q z).snd ≤ dist (Q q) (Q z) := by
      have h := WithLp.dist_snd_le (Q q) (Q z)
      rw [Real.dist_eq] at h
      exact (le_abs_self _).trans h
    linarith only [h1, h2, hQlow z hzA hzi, hzq]
  have hqq' : dist q q' < 42 / 10 * Δ * ρ i := by
    have h1 := (abs_le.mp (hQd q q' hq200 hq'200)).1
    have h2 := dist_triangle (Q q) (WithLp.toLp 2 (t, (0 : ℝ))) (Q q')
    have h3 := dist_triangle (WithLp.toLp 2 (t, (0 : ℝ))) (Q a) (Q q')
    have h4 : dist (Q q) (WithLp.toLp 2 (t, (0 : ℝ))) = (Q q).snd := by
      rw [htdef, DifferentialGeometry.Metric.WithLp.dist_toLp_fst_zero, abs_of_nonneg (hQnn q)]
    have h5 := (abs_le.mp (hQd a q' ha200 hq'200)).2
    rw [dist_comm a q'] at h5
    rw [dist_comm] at hat
    have h6 : (ρ i)⁻¹ * dist q q' < 42 / 10 * Δ := by
      linarith only [h1, h2, h3, h4, h5, hat, hq'a', hsnd, hτΔ, hΔ]
    simpa only [mul_comm] using (inv_mul_lt_iff₀ hr).mp h6
  have htq' : F.smoothing q' / ρ q' < Δ / 100 := by
    have hq'A : q' ∈ A := subset_closure hq'E
    have h1 := (abs_lt.mp (hval q')).2
    rw [infDist_zero_of_mem hq'A] at h1
    have hρq' : ρ i * (1 - 1 / 10 ^ 8) ≤ ρ q' := by
      have h2 := hlip.dist_le_mul q' i
      rw [Real.dist_eq] at h2
      have h3 : ((Real.toNNReal Λ : ℝ)) * dist q' i ≤
          ((Real.toNNReal Λ : ℝ)) * (41 / 10 * Δ * ρ i) :=
        mul_le_mul_of_nonneg_left hq'i'.le (NNReal.coe_nonneg _)
      linarith only [(abs_le.mp (h2.trans h3)).1, hΛbound', hr]
    rw [div_lt_iff₀ (hρ q')]
    have h6 : Δ / 100 * (ρ i * (1 - 1 / 10 ^ 8)) ≤ Δ / 100 * ρ q' :=
      mul_le_mul_of_nonneg_left hρq' (by positivity)
    linarith only [h1, hμD, h6, hD]
  exact ⟨q', hq'E, hq'i', hqq', hcoord, htq'⟩

theorem dist_lt_of_coord_height_le
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8)
    {j : X} (hj : j ∈ F.edgeB.centres) {x : X} {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 5)
    (hx : x ∈ ball j (100 * Δ * ρ j)) (hfx : |F.edgeB.coord j x| ≤ a * Δ)
    (htx : F.edgeB.smoothing x / ρ x ≤ a * Δ) :
    dist x j < 8 * Δ * ρ j ∧ (a ≤ 21 / 5 → dist x j < 6 * Δ * ρ j) := by
  have hco := F.edgeB_coarse j hj
  have hcen := F.edgeB.chart_center j hj
  have hval := F.edgeB.smoothing_value j hj
  have hlip := F.lipschitz_scale
  have hrj := hρ j
  have hrx := hρ x
  have hd : (ρ j)⁻¹ * dist x j < 100 * Δ := inv_mul_dist_lt_of_mem_ball hrj hx
  set A : Set X := closure
    {y | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'} with hA
  set lam : ℝ := 100 * Δ * (Real.toNNReal Λ : ℝ) with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 / 10 ^ 8 := by
    rcases le_total 0 Λ with h | h
    · rw [hlamdef, Real.coe_toNNReal _ h]
      exact hlam
    · rw [hlamdef, Real.toNNReal_of_nonpos h]
      norm_num
  have hρx : ρ x / ρ j ≤ 1 + lam := by
    have h1 := hlip.dist_le_mul x j
    rw [Real.dist_eq] at h1
    have h2 : ((Real.toNNReal Λ : ℝ)) * dist x j ≤ (Real.toNNReal Λ : ℝ) * (100 * Δ * ρ j) := by
      have hxj : dist x j < 100 * Δ * ρ j := hx
      exact mul_le_mul_of_nonneg_left hxj.le (NNReal.coe_nonneg _)
    rw [div_le_iff₀ hrj]
    have he : (1 + lam) * ρ j = ρ j + (Real.toNNReal Λ : ℝ) * (100 * Δ * ρ j) := by
      rw [hlamdef]
      ring
    rw [he]
    linarith [(abs_le.mp (h1.trans h2)).2]
  have hcoord : |F.edgeB.coord j x| ≤ a * Δ := hfx
  rw [F.edgeB.coord_eq_coordOfMem_of_mem hj] at hcoord
  unfold EdgeFamilyOn.coordOfMem at hcoord
  have hFn : |F.edgeB.smoothing x / ρ j -
      @infDist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toPseudoMetricSpace x A| ≤ μ * Δ := by
    rw [Metric.infDist_rescale, div_eq_inv_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hrj)]
    have h := hval x
    rw [← div_eq_inv_mul, div_le_iff₀ hrj]
    linarith
  have htn : F.edgeB.smoothing x / ρ j / (ρ x / ρ j) ≤ a * Δ := by
    have hq : F.edgeB.smoothing x / ρ j / (ρ x / ρ j) = F.edgeB.smoothing x / ρ x := by
      field_simp
    rw [hq]
    exact htx
  let C := F.edgeB.chart j hj
  let Fs := F.edgeB.smoothing
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hcen' : C.center = j := hcen
  obtain ⟨hQp, hdist, hheight, -, hborder, -⟩ := hco
  have hxR : x ∈ ball j (100 * Δ) := hd
  have hxC : x ∈ ball C.center (100 * Δ) := by rw [hcen']; exact hxR
  have hf : |C.coord x - (C.Qn x).fst| ≤ μ * Δ := by
    have hv := C.value x hxC
    rw [← C.Qn_fst x] at hv
    exact hv.le
  have hpA : j ∈ A := by
    have h := C.center_mem
    rw [hcen'] at h
    exact h
  have henc := coarseBorder_slab_dist_le (Y := X) (Q := C.Qn) (p := j) (A := A)
    (f := C.coord) (F := fun y => Fs y / ρ j) (ρ := fun y => ρ y / ρ j) hΔ ha0 ha
    hμ hlam1 hQp hdist hheight hpA hborder hxR hf hFn (div_pos hrx hrj) hρx hcoord htn
  have hdn : (ρ j)⁻¹ * @dist X mX.toDist x j ≤
      Δ * (Real.sqrt ((a + μ) ^ 2 + (a * (1 + lam) + μ + 2 * τ) ^ 2) + τ) := henc
  have hμ0 : 0 ≤ μ := by
    by_contra h
    push Not at h
    nlinarith [abs_nonneg (C.coord x - (C.Qn x).fst)]
  have hτ0 : 0 ≤ τ := by
    have hjj : j ∈ ball j (200 * Δ) := mem_ball_self (by positivity)
    have h := hdist j hjj j hjj
    rw [dist_self, dist_self, sub_self, abs_zero] at h
    by_contra h'
    push Not at h'
    nlinarith
  obtain ⟨h8, h6⟩ := EdgeDisk.edgeDist_enclosure_lt ha0 hlam0 (by norm_num at hlam1 ⊢; exact hlam1)
    hμ0 (by norm_num at hμ ⊢; exact hμ) hτ0 (by norm_num at hτ ⊢; exact hτ)
  rw [inv_mul_le_iff₀ hrj] at hdn
  refine ⟨?_, fun ha' => ?_⟩
  · have := mul_lt_mul_of_pos_left (h8 ha) hΔ
    change @dist X mX.toDist x j < 8 * Δ * ρ j
    nlinarith
  · have := mul_lt_mul_of_pos_left (h6 ha') hΔ
    change @dist X mX.toDist x j < 6 * Δ * ρ j
    nlinarith

end EdgeChart

end DifferentialGeometry.Geometry.Collapse

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Calculus.Manifold.RiemannChartBounds
public import DifferentialGeometry.Analysis.Calculus.Manifold.GramUpperBound
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
public import DifferentialGeometry.Geometry.Metric.Coordinates.QuadraticBounds

public section

open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform



open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
private lemma pouTsupport_subset_goodSet (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      chartLeviCivitaGoodSet (I := I) α := by
  intro b hb
  have heq : chartLeviCivitaGoodSet (I := I) α = (chartAt H α).source := by
    rw [DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet_eq_extChartAt_source
          (I := I) α]
    exact extChartAt_source_eq_chartAt_source (I := I) α
  rw [heq]
  exact chartAtlasPOU_isSubordinate I M α hb

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_chartGramMatrix_quadForm_lower_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j := by
  obtain ⟨c, hc, hbound⟩ :=
    DifferentialGeometry.Geometry.Metric.Coordinates.exists_pos_mul_dotProduct_le_chartGramMatrix g α
      (DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_isCompact (I := I) α)
      (DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) α)
  refine ⟨c, hc, fun b hb ξ => ?_⟩
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, sq, mul_comm, mul_left_comm,
    mul_assoc] using hbound b hb ξ

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma gInner_self_eq_chartGram_quadForm
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I x) :
    g.inner x v v =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j *
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx).repr v i *
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx).repr v j := by
  classical
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx).repr v i with hc_def
  have hv : v = ∑ i, c i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x := by
    have h := (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx).sum_repr v
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc_def, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) α hx i]
  have hdot := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g α x c
  have hgi : g.inner x (∑ i, c i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
        (∑ j, c j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
      = ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j * c i * c j := by
    rw [← hdot]
    simp only [dotProduct, Matrix.mulVec, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  calc g.inner x v v
      = g.inner x (∑ i, c i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
          (∑ j, c j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) := by rw [← hv]
    _ = _ := hgi

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannOp_LeviCivita_chartAlpha_frame_expand
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (v w u : TangentSpace I x) :
    riemannOp (cov := leviCivitaConnection (I := I) g) x v w u =
      ∑ l : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr u i *
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr v j *
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr w k *
                chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x := by
  classical
  set eα : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x with heα_def
  set a : Fin (Module.finrank ℝ E) → ℝ :=
    fun j => (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr v j with ha_def
  set b : Fin (Module.finrank ℝ E) → ℝ :=
    fun k => (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr w k with hb_def
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr u i with hc_def
  have hv : v = ∑ j, a j • eα j := by
    have h := (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).sum_repr v
    rw [← h]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ha_def, heα_def, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) α hx_base j]
  have hw : w = ∑ k, b k • eα k := by
    have h := (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).sum_repr w
    rw [← h]; refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hb_def, heα_def, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) α hx_base k]
  have hu : u = ∑ i, c i • eα i := by
    have h := (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).sum_repr u
    rw [← h]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc_def, heα_def, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) α hx_base i]
  have hbasis : ∀ i j k : Fin (Module.finrank ℝ E),
      riemannOp (cov := leviCivitaConnection (I := I) g) x (eα j) (eα k) (eα i) =
        ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) g α i j k l (extChartAt I α x) • eα l := by
    intro i j k
    have hgood : x ∈ chartLeviCivitaGoodSet (I := I) α := hx_good
    exact riemannOp_chartBasisVec_alpha_eq (I := I) g α i j k hgood
  have htri : riemannOp (cov := leviCivitaConnection (I := I) g) x v w u =
      ∑ i, ∑ k, ∑ j, (c i * (b k * a j)) •
        riemannOp (cov := leviCivitaConnection (I := I) g) x (eα j) (eα k) (eα i) := by
    conv_lhs => rw [hv, hw, hu]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, Finset.smul_sum, smul_smul]
  rw [htri]
  have hexpand : (∑ i, ∑ k, ∑ j, (c i * (b k * a j)) •
        riemannOp (cov := leviCivitaConnection (I := I) g) x (eα j) (eα k) (eα i)) =
      ∑ i, ∑ k, ∑ j, ∑ l,
        (c i * a j * b k *
          chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)) • eα l := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hbasis i j k, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [smul_smul]
    congr 1
    ring
  rw [hexpand]
  set t : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i j k l => (c i * a j * b k *
      chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)) • eα l with ht_def
  change (∑ i, ∑ k, ∑ j, ∑ l, t i j k l) =
      ∑ l, (∑ i, ∑ j, ∑ k, (c i * a j * b k *
        chartRiemannTensor (I := I) g α i j k l (extChartAt I α x))) • eα l
  have hRHS_distr : (∑ l, (∑ i, ∑ j, ∑ k, (c i * a j * b k *
          chartRiemannTensor (I := I) g α i j k l (extChartAt I α x))) • eα l) =
      ∑ l, ∑ i, ∑ j, ∑ k, t i j k l := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_smul]
  rw [hRHS_distr]
  rw [show (∑ i, ∑ k, ∑ j, ∑ l, t i j k l) = ∑ i, ∑ k, ∑ l, ∑ j, t i j k l from by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]]
  rw [show (∑ i, ∑ k, ∑ l, ∑ j, t i j k l) = ∑ i, ∑ l, ∑ k, ∑ j, t i j k l from by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannOp_normSq_le_chartConstants
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α)
    {CR CG cg : ℝ} (hCG : 0 ≤ CG) (hcg : 0 < cg)
    (hCRbound : ∀ i j k l : Fin (Module.finrank ℝ E),
      |chartRiemannTensor (I := I) g α i j k l (extChartAt I α x)| ≤ CR)
    (hCGbound : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j * ξ i * ξ j ≤
        CG * ∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2)
    (hcgbound : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      cg * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j * ξ i * ξ j)
    (v w u : TangentSpace I x) :
    g.inner x (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
        (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u) ≤
      CG * CR ^ 2 * (Module.finrank ℝ E : ℝ) ^ 4 * cg⁻¹ ^ 3 *
        g.inner x v v * g.inner x w w * g.inner x u u := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set a : Fin n → ℝ := fun j => (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr v j with ha_def
  set b : Fin n → ℝ := fun k => (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr w k with hb_def
  set c : Fin n → ℝ := fun i => (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hx_base).repr u i with hc_def
  set R : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i j k l => chartRiemannTensor (I := I) g α i j k l (extChartAt I α x) with hR_def
  set coeff : Fin n → ℝ := fun l => ∑ i, ∑ j, ∑ k, c i * a j * b k * R i j k l with hcoeff_def
  have hRvwu : riemannOp (cov := leviCivitaConnection (I := I) g) x v w u =
      ∑ l, coeff l • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x := by
    rw [riemannOp_LeviCivita_chartAlpha_frame_expand (I := I) g α hx_base hx_good v w u]
  have hgnorm_eq : g.inner x (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
        (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u) =
      ∑ l, ∑ l', DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x l l' * coeff l * coeff l' := by
    rw [hRvwu]
    have hdot := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g α x coeff
    rw [← hdot]
    simp only [dotProduct, Matrix.mulVec, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    ring
  have hgnorm_le_CGcoeff : g.inner x (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
        (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u) ≤
      CG * ∑ l, coeff l ^ 2 := by
    rw [hgnorm_eq]; exact hCGbound coeff
  set Sa : ℝ := ∑ j, |a j| with hSa_def
  set Sb : ℝ := ∑ k, |b k| with hSb_def
  set Sc : ℝ := ∑ i, |c i| with hSc_def
  have hk_collapse : ∀ i j : Fin n,
      (∑ k, |c i| * |a j| * |b k|) = |c i| * |a j| * Sb := by
    intro i j
    rw [hSb_def, Finset.mul_sum]
  have hj_collapse : ∀ i : Fin n,
      (∑ j, |c i| * |a j| * Sb) = |c i| * Sa * Sb := by
    intro i
    rw [hSa_def]
    rw [show |c i| * (∑ j, |a j|) * Sb = (∑ j, |a j|) * (|c i| * Sb) from by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_); ring
  have hprod_factor : (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k|) = Sc * (Sa * Sb) := by
    have hstep : (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k|) =
        ∑ i, |c i| * Sa * Sb := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show (∑ j, ∑ k, |c i| * |a j| * |b k|) = ∑ j, |c i| * |a j| * Sb from
        Finset.sum_congr rfl (fun j _ => hk_collapse i j)]
      exact hj_collapse i
    rw [hstep, hSc_def]
    rw [show (∑ i, |c i| * Sa * Sb) = (∑ i, |c i|) * (Sa * Sb) from by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_); ring]
  have hcoeff_abs : ∀ l, |coeff l| ≤ CR * (Sc * Sa * Sb) := by
    intro l
    rw [hcoeff_def]
    have hstep : |∑ i, ∑ j, ∑ k, c i * a j * b k * R i j k l| ≤
        ∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k| * CR := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => ?_))
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCRbound i j k l)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    refine le_trans hstep ?_
    have heq : (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k| * CR) =
        (∑ i, ∑ j, ∑ k, |c i| * |a j| * |b k|) * CR := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
    rw [heq, hprod_factor]
    exact le_of_eq (by ring)
  have hcoeff_sq : ∀ l, coeff l ^ 2 ≤ CR ^ 2 * (Sc * Sa * Sb) ^ 2 := by
    intro l
    have h1 : |coeff l| ≤ CR * (Sc * Sa * Sb) := hcoeff_abs l
    calc coeff l ^ 2 = |coeff l| ^ 2 := (sq_abs _).symm
      _ ≤ (CR * (Sc * Sa * Sb)) ^ 2 := by
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = CR ^ 2 * (Sc * Sa * Sb) ^ 2 := by ring
  have hsum_coeff_sq : ∑ l, coeff l ^ 2 ≤
      (n : ℝ) * (CR ^ 2 * (Sc * Sa * Sb) ^ 2) := by
    calc ∑ l, coeff l ^ 2 ≤ ∑ _l : Fin n, CR ^ 2 * (Sc * Sa * Sb) ^ 2 :=
          Finset.sum_le_sum (fun l _ => hcoeff_sq l)
      _ = (n : ℝ) * (CR ^ 2 * (Sc * Sa * Sb) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSa_sq : Sa ^ 2 ≤ (n : ℝ) * ∑ j, a j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => |a j|)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ j, |a j| ^ 2 = ∑ j, a j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => sq_abs _)
    rw [heq] at h
    exact h
  have hSb_sq : Sb ^ 2 ≤ (n : ℝ) * ∑ k, b k ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => |b k|)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ k, |b k| ^ 2 = ∑ k, b k ^ 2 :=
      Finset.sum_congr rfl (fun k _ => sq_abs _)
    rw [heq] at h
    exact h
  have hSc_sq : Sc ^ 2 ≤ (n : ℝ) * ∑ i, c i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => |c i|)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ i, |c i| ^ 2 = ∑ i, c i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs _)
    rw [heq] at h
    exact h
  have hgvv_eq : g.inner x v v =
      ∑ i, ∑ j, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j * a i * a j := by
    rw [gInner_self_eq_chartGram_quadForm (I := I) g α hx_base v]
  have hgww_eq : g.inner x w w =
      ∑ i, ∑ j, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j * b i * b j := by
    rw [gInner_self_eq_chartGram_quadForm (I := I) g α hx_base w]
  have hguu_eq : g.inner x u u =
      ∑ i, ∑ j, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j * c i * c j := by
    rw [gInner_self_eq_chartGram_quadForm (I := I) g α hx_base u]
  have hQa_le : ∑ j, a j ^ 2 ≤ cg⁻¹ * g.inner x v v := by
    have hlow : cg * (∑ j, a j ^ 2) ≤ g.inner x v v := by rw [hgvv_eq]; exact hcgbound a
    rw [inv_mul_eq_div, le_div_iff₀' hcg]; exact hlow
  have hQb_le : ∑ k, b k ^ 2 ≤ cg⁻¹ * g.inner x w w := by
    have hlow : cg * (∑ k, b k ^ 2) ≤ g.inner x w w := by rw [hgww_eq]; exact hcgbound b
    rw [inv_mul_eq_div, le_div_iff₀' hcg]; exact hlow
  have hQc_le : ∑ i, c i ^ 2 ≤ cg⁻¹ * g.inner x u u := by
    have hlow : cg * (∑ i, c i ^ 2) ≤ g.inner x u u := by rw [hguu_eq]; exact hcgbound c
    rw [inv_mul_eq_div, le_div_iff₀' hcg]; exact hlow
  have hgvv_nonneg : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) g x v
  have hgww_nonneg : 0 ≤ g.inner x w w := metric_inner_self_nonneg (I := I) g x w
  have hguu_nonneg : 0 ≤ g.inner x u u := metric_inner_self_nonneg (I := I) g x u
  have hQa_nonneg : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQb_nonneg : 0 ≤ ∑ k, b k ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQc_nonneg : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hCG_nonneg : 0 ≤ CG := hCG
  have hScab_sq : (Sc * Sa * Sb) ^ 2 ≤
      (n : ℝ) ^ 3 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by
    have hexp : (Sc * Sa * Sb) ^ 2 = Sc ^ 2 * Sa ^ 2 * Sb ^ 2 := by ring
    rw [hexp]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hScsq_nn : (0 : ℝ) ≤ Sc ^ 2 := sq_nonneg _
    have hSasq_nn : (0 : ℝ) ≤ Sa ^ 2 := sq_nonneg _
    have hnQc_nn : (0 : ℝ) ≤ (n : ℝ) * ∑ i, c i ^ 2 :=
      mul_nonneg hn_nonneg hQc_nonneg
    have hnQa_nn : (0 : ℝ) ≤ (n : ℝ) * ∑ j, a j ^ 2 :=
      mul_nonneg hn_nonneg hQa_nonneg
    calc Sc ^ 2 * Sa ^ 2 * Sb ^ 2
        ≤ ((n : ℝ) * ∑ i, c i ^ 2) * ((n : ℝ) * ∑ j, a j ^ 2) *
            ((n : ℝ) * ∑ k, b k ^ 2) :=
          mul_le_mul (mul_le_mul hSc_sq hSa_sq hSasq_nn hnQc_nn) hSb_sq (sq_nonneg _)
            (mul_nonneg hnQc_nn hnQa_nn)
      _ = (n : ℝ) ^ 3 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by ring
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcg_inv_nonneg : (0 : ℝ) ≤ cg⁻¹ := le_of_lt (inv_pos.mpr hcg)
  have hCR2_nonneg : (0 : ℝ) ≤ CR ^ 2 := sq_nonneg _
  have hsum_coeff_sq' : ∑ l, coeff l ^ 2 ≤
      CR ^ 2 * (n : ℝ) ^ 4 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by
    calc ∑ l, coeff l ^ 2 ≤ (n : ℝ) * (CR ^ 2 * (Sc * Sa * Sb) ^ 2) := hsum_coeff_sq
      _ ≤ (n : ℝ) * (CR ^ 2 *
            ((n : ℝ) ^ 3 * ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)))) := by
          gcongr
      _ = CR ^ 2 * (n : ℝ) ^ 4 *
            ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)) := by ring
  have hQprod_le : (∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2) ≤
      cg⁻¹ ^ 3 * (g.inner x u u * g.inner x v v * g.inner x w w) := by
    calc (∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2)
        ≤ (cg⁻¹ * g.inner x u u) * (cg⁻¹ * g.inner x v v) * (cg⁻¹ * g.inner x w w) := by
          gcongr
      _ = cg⁻¹ ^ 3 * (g.inner x u u * g.inner x v v * g.inner x w w) := by ring
  calc g.inner x (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
        (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
      ≤ CG * ∑ l, coeff l ^ 2 := hgnorm_le_CGcoeff
    _ ≤ CG * (CR ^ 2 * (n : ℝ) ^ 4 *
          ((∑ i, c i ^ 2) * (∑ j, a j ^ 2) * (∑ k, b k ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_coeff_sq' hCG_nonneg
    _ ≤ CG * (CR ^ 2 * (n : ℝ) ^ 4 *
          (cg⁻¹ ^ 3 * (g.inner x u u * g.inner x v v * g.inner x w w))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQprod_le
            (mul_nonneg hCR2_nonneg (pow_nonneg hn_nonneg 4))) hCG_nonneg
    _ = CG * CR ^ 2 * (n : ℝ) ^ 4 * cg⁻¹ ^ 3 *
          g.inner x v v * g.inner x w w * g.inner x u u := by ring

theorem exists_uniform_riemannOp_LeviCivita_gNorm_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ Kbase : ℝ, 0 ≤ Kbase ∧
      ∀ (x : M) (v w u : TangentSpace I x),
        g.inner x (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
            (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u) ≤
          Kbase * g.inner x v v * g.inner x w w * g.inner x u u := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  have hCR_ex : ∀ α : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ i j k l : Fin n,
          |chartRiemannTensor (I := I) g α i j k l (extChartAt I α b)| ≤ C := by
    intro α
    obtain ⟨C, hC0, hCbound⟩ :=
      Analysis.Calculus.Manifold.exists_chartRiemannData_uniform_bound_pouTsupport (I := I) g α
    refine ⟨C, hC0, fun b hb i j k l => ?_⟩
    exact hCbound ⟨hb, pouTsupport_subset_goodSet (I := I) α hb⟩ i j k l
  have hCG_ex : ∀ α : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ ξ : Fin n → ℝ,
          ∑ i, ∑ j, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j ≤ C * ∑ i, ξ i ^ 2 := by
    intro α
    obtain ⟨C, hC0, hCbound⟩ :=
      Analysis.Calculus.Manifold.exists_chartGramMatrix_quadForm_upper_bound_on_pouTsupport (I := I) g α
    refine ⟨C, hC0, fun b hb ξ => ?_⟩
    have h := hCbound hb ξ
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  choose CR hCR0 hCRbound using hCR_ex
  choose CG hCG0 hCGbound using hCG_ex
  choose cg hcg0 hcgbound using fun α =>
    exists_chartGramMatrix_quadForm_lower_bound_on_pouTsupport (I := I) g α
  set Kα : M → ℝ := fun α =>
    CG α * CR α ^ 2 * (n : ℝ) ^ 4 * (cg α)⁻¹ ^ 3 with hKα_def
  have hKα_nonneg : ∀ α, 0 ≤ Kα α := by
    intro α
    rw [hKα_def]
    have hcgα : 0 < cg α := hcg0 α
    have hinv : 0 ≤ (cg α)⁻¹ ^ 3 := by positivity
    have hCRα : 0 ≤ CR α := hCR0 α
    have hCGα : 0 ≤ CG α := hCG0 α
    positivity
  refine ⟨∑ α ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), Kα α, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun α _ => hKα_nonneg α)
  intro x v w u
  have hsum := DifferentialGeometry.Analysis.Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one
    (I := I) (M := M) x
  have hex_pos : ∃ α ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ((chartAtlasPOU I M) α) x ≠ 0 := by
    by_contra hno
    have hno' : ∀ α ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M) α) x = 0 := by
      intro α hα
      by_contra hne
      exact hno ⟨α, hα, hne⟩
    have hzero : ∑ α ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M) α) x = 0 :=
      Finset.sum_eq_zero (fun α hα => hno' α hα)
    rw [hzero] at hsum
    exact one_ne_zero hsum.symm
  obtain ⟨α, hα_mem, hα_pos⟩ := hex_pos
  have hx_tsupport : x ∈ tsupport
      (fun y : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) := by
    apply subset_tsupport
    exact hα_pos
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α :=
    pouTsupport_subset_goodSet (I := I) α hx_tsupport
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hpt := riemannOp_normSq_le_chartConstants (I := I) g α hx_base hx_good
    (CR := CR α) (CG := CG α) (cg := cg α) (hCG0 α) (hcg0 α)
    (fun i j k l => hCRbound α x hx_tsupport i j k l)
    (fun ξ => hCGbound α x hx_tsupport ξ)
    (fun ξ => hcgbound α x hx_tsupport ξ) v w u
  have hKα_le : Kα α ≤ ∑ β ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), Kα β :=
    Finset.single_le_sum (fun β _ => hKα_nonneg β) hα_mem
  have hgvv_nonneg : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) g x v
  have hgww_nonneg : 0 ≤ g.inner x w w := metric_inner_self_nonneg (I := I) g x w
  have hguu_nonneg : 0 ≤ g.inner x u u := metric_inner_self_nonneg (I := I) g x u
  calc g.inner x (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
        (riemannOp (cov := leviCivitaConnection (I := I) g) x v w u)
      ≤ Kα α * g.inner x v v * g.inner x w w * g.inner x u u := by
        rw [hKα_def]; exact hpt
    _ ≤ (∑ β ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), Kα β) *
          g.inner x v v * g.inner x w w * g.inner x u u := by
        gcongr



end DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform

end

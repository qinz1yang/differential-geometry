import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import DifferentialGeometry.Geometry.Metric.CurveEnergy.CompactBall
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]

theorem exists_uniform_speed_path (g : SmoothRiemannianMetric I M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : M, ∃ γ : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t : ℝ, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ t 1) ≤ D ^ 2 := by
  classical
  obtain ⟨p0⟩ := (inferInstance : Nonempty M)
  have hcont : Continuous (fun q : M => riemannianEDistOf (I := I) g p0 q) :=
    DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p0
  obtain ⟨q0, -, hmax⟩ :=
    (isCompact_univ (X := M)).exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
  have hq0 : riemannianEDistOf (I := I) g p0 q0 ≠ ⊤ :=
    riemannianEDistOf_ne_top (I := I) g p0 q0
  let B : ℝ := (riemannianEDistOf (I := I) g p0 q0).toReal
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hB : ∀ q : M, (riemannianEDistOf (I := I) g p0 q).toReal ≤ B := by
    intro q
    exact ENNReal.toReal_mono hq0 (hmax (Set.mem_univ q))
  have hdist_le : ∀ x y : M,
      riemannianEDistOf (I := I) g x y ≤ ENNReal.ofReal (2 * B) := by
    intro x y
    have hx : riemannianEDistOf (I := I) g p0 x ≤ riemannianEDistOf (I := I) g p0 q0 :=
      hmax (Set.mem_univ x)
    have hy : riemannianEDistOf (I := I) g p0 y ≤ riemannianEDistOf (I := I) g p0 q0 :=
      hmax (Set.mem_univ y)
    have hx' : (riemannianEDistOf (I := I) g p0 x).toReal ≤ B := hB x
    have hy' : (riemannianEDistOf (I := I) g p0 y).toReal ≤ B := hB y
    calc
      riemannianEDistOf (I := I) g x y ≤
          riemannianEDistOf (I := I) g x p0 + riemannianEDistOf (I := I) g p0 y :=
        riemannianEDistOf_triangle (I := I) g x p0 y
      _ = riemannianEDistOf (I := I) g p0 x + riemannianEDistOf (I := I) g p0 y := by
        rw [riemannianEDistOf_comm (I := I) g x p0]
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := by
        refine add_le_add ?_ ?_
        · rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hq0 hx)]
          exact ENNReal.ofReal_le_ofReal hx'
        · rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hq0 hy)]
          exact ENNReal.ofReal_le_ofReal hy'
      _ = ENNReal.ofReal (2 * B) := by
        rw [← ENNReal.ofReal_add hB0 hB0]
        congr 1
        ring
  let D₁ : ℝ := 2 * B + 1
  have hD₁0 : 0 ≤ D₁ := by dsimp [D₁]; linarith
  have hR : ∀ x y : M,
      riemannianEDistOf (I := I) g x y < ENNReal.ofReal D₁ := by
    intro x y
    refine lt_of_le_of_lt (hdist_le x y) ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by dsimp [D₁]; linarith)]
    dsimp [D₁]
    linarith
  have hclosed : ∀ x : M, IsClosed (riemannianClosedBallOf (I := I) g x D₁) := by
    intro x
    change IsClosed {y : M | riemannianEDistOf (I := I) g x y ≤ ENNReal.ofReal D₁}
    exact isClosed_le (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g x)
      continuous_const
  have hcompact : ∀ x : M, IsCompact (riemannianClosedBallOf (I := I) g x D₁) :=
    fun x => (isCompact_univ (X := M)).of_isClosed_subset (hclosed x) (Set.subset_univ _)
  have hderiv_cont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont.continuousOn
  let K : ℝ := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hK₀ t ht).trans (le_max_left _ _)
    · have ht' : t < 0 ∨ 1 < t := by
        rw [mem_Icc] at ht
        rcases lt_or_ge t 0 with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge fun h1 => ht ⟨h, h1⟩)
      have hzero : deriv Real.smoothTransition t = 0 := by
        rcases ht' with ht' | ht'
        · rw [show deriv Real.smoothTransition t = deriv (fun _ : ℝ => (0 : ℝ)) t from ?_]
          · simp
          · apply Filter.EventuallyEq.deriv_eq
            filter_upwards [Iio_mem_nhds ht'] with s hs
            exact Real.smoothTransition.zero_of_nonpos hs.le
        · rw [show deriv Real.smoothTransition t = deriv (fun _ : ℝ => (1 : ℝ)) t from ?_]
          · simp
          · apply Filter.EventuallyEq.deriv_eq
            filter_upwards [Ioi_mem_nhds ht'] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
      rw [hzero, abs_zero]
      exact hK0
  refine ⟨K * D₁, mul_nonneg hK0 hD₁0, ?_⟩
  intro x y
  obtain ⟨γ, hγ, hγ0, hγ1, -, hspeed⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiff_minimizer_in_riemannianClosedBall
      (I := I) g x y (hR x y) (hcompact x)
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ :=
    Real.smoothTransition.contDiff.contMDiff
  have hτmem : ∀ t : ℝ, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨γ ∘ τ, hγ.comp hτ, by simpa [Function.comp, τ] using hγ0,
    by simpa [Function.comp, τ] using hγ1, ?_⟩
  intro t
  have hdiffγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (τ t) :=
    hγ.mdifferentiableAt (by simp)
  have hdiffτ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ t :=
    hτ.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ τ) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (τ t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ t) :=
    mfderiv_comp t hdiffγ hdiffτ
  let d : TangentSpace 𝓘(ℝ, ℝ) (τ t) := deriv τ t
  have hderiv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ t 1 = d := by
    dsimp [d]
    rw [mfderiv_eq_fderiv]
    rfl
  have hspeedτ := hspeed (τ t) (hτmem t)
  have hinner : g.inner ((γ ∘ τ) t) (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ τ) t 1)
      (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ τ) t 1) =
      (deriv τ t) ^ 2 * g.inner (γ (τ t)) (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1) := by
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [hderiv]
    change g.inner (γ (τ t))
        ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) d)
        ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) d) =
      deriv τ t ^ 2 * g.inner (γ (τ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1)
    have harg : (mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) d =
        deriv τ t • (mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) (1 : TangentSpace 𝓘(ℝ, ℝ) (τ t)) := by
      have h := ContinuousLinearMap.map_smul
        (mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) (deriv τ t)
        (1 : TangentSpace 𝓘(ℝ, ℝ) (τ t))
      convert h using 2
      change deriv τ t = deriv τ t * 1
      ring
    rw [harg]
    calc
      g.inner (γ (τ t)) (deriv τ t • (mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1)
          (deriv τ t • (mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1) =
          deriv τ t * g.inner (γ (τ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1)
            (deriv τ t • (mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1) := by
        simp [smul_eq_mul]
      _ = deriv τ t * (deriv τ t * g.inner (γ (τ t))
            ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1) ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1)) := by
        congr 1
        simp [smul_eq_mul]
      _ = deriv τ t ^ 2 * g.inner (γ (τ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1)
            ((mfderiv 𝓘(ℝ, ℝ) I γ (τ t)) 1) := by ring
  rw [hinner]
  have hderiv_sq : (deriv τ t) ^ 2 ≤ K ^ 2 := by
    have := hK t
    have h1 : (deriv τ t) ^ 2 = |deriv τ t| ^ 2 := (sq_abs _).symm
    rw [h1]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hD₁sq : g.inner (γ (τ t)) (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1)
      (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1) ≤ D₁ ^ 2 := by
    rw [hspeedτ]
    have hdist : (riemannianEDistOf (I := I) g x y).toReal ≤ D₁ := by
      refine ENNReal.toReal_le_of_le_ofReal hD₁0 ?_
      exact (hR x y).le
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hdist 2
  calc
    (deriv τ t) ^ 2 * g.inner (γ (τ t)) (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1) ≤ K ^ 2 * D₁ ^ 2 :=
      mul_le_mul hderiv_sq hD₁sq (metric_inner_self_nonneg g _ _) (sq_nonneg K)
    _ = (K * D₁) ^ 2 := by ring

end DifferentialGeometry.Geometry.Metric

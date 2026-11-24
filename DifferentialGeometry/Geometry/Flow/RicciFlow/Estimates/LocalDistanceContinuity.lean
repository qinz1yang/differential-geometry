module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalDistance
public import DifferentialGeometry.Geometry.Metric.Family.Continuity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

omit [I.Boundaryless] in
private theorem min_restrictOpen_edist_eq
    (g : SmoothRiemannianMetric I M) (V : Opens M) (p x : V) (R : ℝ)
    (hball : riemannianBallOf g p.val R ⊆ V) :
    min (riemannianEDistOf (g.restrictOpen V) p x) (ENNReal.ofReal R) =
      min (riemannianEDistOf g p.val x.val) (ENNReal.ofReal R) := by
  by_cases hx : riemannianEDistOf g p.val x.val < ENNReal.ofReal R
  · have hball' : riemannianBallOf g p.val R ⊆ range (Subtype.val : V → M) := by
      intro y hy
      exact ⟨⟨y, hball hy⟩, rfl⟩
    obtain ⟨z, hz, heq⟩ := exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range
      g (isLocalDiffeomorph_subtype_val V) Subtype.val_injective p hball' hx
    have hzx : z = x := Subtype.ext hz
    subst z
    rw [localPullMetric_subtype_val] at heq
    rw [heq]
  · have hlow : ENNReal.ofReal R ≤ riemannianEDistOf g p.val x.val := not_lt.mp hx
    rw [min_eq_right (hlow.trans (riemannianEDistOf_le_restrictOpen g V p x)),
      min_eq_right hlow]

theorem continuousOn_min_edist_of_compact_protected_domain
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    (V : Opens M) (C : Set M) (hC : IsCompact C)
    (hVC : (V : Set M) ⊆ C) (p : V) (R : ℝ)
    (hball : ∀ t ∈ Icc a b, riemannianBallOf (S.base.metric t) p.val R ⊆ V) :
    ContinuousOn (fun q : ℝ × M =>
      min (riemannianEDistOf (S.base.metric q.1) p.val q.2) (ENNReal.ofReal R))
      (Icc a b ×ˢ (univ : Set M)) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod hC).bddAbove_image
    (hS.continuousOn_rmNormSq.mono (fun q hq => ⟨hcarrier hq.1, mem_univ q.2⟩))
  let c : ℝ := (Module.finrank ℝ E : ℝ)^2 * Real.sqrt K
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hlocal (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : V) :
      riemannianEDistOf ((S.base.metric s).restrictOpen V) p x ≤
        ENNReal.ofReal (Real.exp (c * |s-t|)) *
          riemannianEDistOf ((S.base.metric t).restrictOpen V) p x := by
    have hh := edistOf_le_of_quad ((S.base.metric t).restrictOpen V)
      ((S.base.metric s).restrictOpen V) (Real.exp_pos _)
      (fun z w => (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular z.val
        (fun v hv => hK ⟨(v, z.val), ⟨hv, hVC z.property⟩, rfl⟩) hs ht w).2) p x
    rw [← Real.exp_half] at hh
    have he : 2*(Module.finrank ℝ E : ℝ)^2 * Real.sqrt K * |s-t| / 2 = c*|s-t| := by
      dsimp only [c]
      ring
    simpa only [he] using hh
  let d : ℝ → M → ℝ≥0∞ := fun t x =>
    min (riemannianEDistOf (S.base.metric t) p.val x) (ENNReal.ofReal R)
  have hupper (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : M) :
      d s x ≤ ENNReal.ofReal (Real.exp (c*|s-t|)) * d t x := by
    have hA : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c*|s-t|)) := by
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hc (abs_nonneg _)))
    by_cases hx : x ∈ V
    · let z : V := ⟨x, hx⟩
      have hs' := min_restrictOpen_edist_eq (S.base.metric s) V p z R (hball s hs)
      have ht' := min_restrictOpen_edist_eq (S.base.metric t) V p z R (hball t ht)
      have hmin :
          min (riemannianEDistOf ((S.base.metric s).restrictOpen V) p z)
              (ENNReal.ofReal R) ≤
            ENNReal.ofReal (Real.exp (c*|s-t|)) *
              min (riemannianEDistOf ((S.base.metric t).restrictOpen V) p z)
                (ENNReal.ofReal R) := by
        by_cases he : riemannianEDistOf ((S.base.metric t).restrictOpen V) p z ≤
            ENNReal.ofReal R
        · rw [min_eq_left he]
          exact (min_le_left _ _).trans (hlocal s t hs ht z)
        · rw [min_eq_right (le_of_not_ge he)]
          exact (min_le_right _ _).trans (by
            simpa only [one_mul] using mul_le_mul' hA (le_refl (ENNReal.ofReal R)))
      change min (riemannianEDistOf (S.base.metric s) p.val z.val) (ENNReal.ofReal R) ≤
        ENNReal.ofReal (Real.exp (c*|s-t|)) *
          min (riemannianEDistOf (S.base.metric t) p.val z.val) (ENNReal.ofReal R)
      rw [← hs', ← ht']
      exact hmin
    · have hlarge (v : ℝ) (hv : v ∈ Icc a b) :
          ENNReal.ofReal R ≤ riemannianEDistOf (S.base.metric v) p.val x := by
        apply le_of_not_gt
        intro hh
        exact hx (hball v hv hh)
      dsimp only [d]
      rw [min_eq_right (hlarge s hs), min_eq_right (hlarge t ht)]
      simpa only [one_mul] using mul_le_mul' hA (le_refl (ENNReal.ofReal R))
  apply continuousOn_min_riemannianEDist_of_uniform_equiv
    (g := S.base.metric) (p := p.val) (c := c)
  · intro s hs t ht x
    simpa only [d, abs_sub_comm t s] using hupper t s ht hs x
  · intro s hs t ht x
    simpa only [d] using hupper s t hs ht x

theorem continuousOn_min_edist_toReal_of_compact_protected_domain
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    (V : Opens M) (C : Set M) (hC : IsCompact C)
    (hVC : (V : Set M) ⊆ C) (p : V) (R : ℝ)
    (hball : ∀ t ∈ Icc a b, riemannianBallOf (S.base.metric t) p.val R ⊆ V) :
    ContinuousOn (fun q : ℝ × M =>
      (min (riemannianEDistOf (S.base.metric q.1) p.val q.2) (ENNReal.ofReal R)).toReal)
      (Icc a b ×ˢ (univ : Set M)) := by
  apply ENNReal.continuousOn_toReal.comp'
    (continuousOn_min_edist_of_compact_protected_domain S hS hcarrier hregular V C hC hVC p R hball)
  intro q _
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)

end DifferentialGeometry.RicciFlow

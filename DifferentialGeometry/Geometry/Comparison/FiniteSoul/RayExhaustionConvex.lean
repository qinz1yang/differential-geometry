module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.SquaredDistanceGeodesic
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ShaveMaximalSet
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TotallyConvex
public import DifferentialGeometry.Geometry.Comparison.Soul.BusemannLevels
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.HopfRinow
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

section BusemannConvexity

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.Soul

variable {X : Type*} [MetricSpace X]

theorem convexOn_busemann_comp_of_convexOn_mul_sq_sub_sq {c : ℝ≥0 → X} (hc : Isometry c)
    {σ : ℝ → X} {a : ℝ} {D : Set ℝ}
    (hσ : ∀ s : ℝ≥0, ConvexOn ℝ D (fun t => a * t ^ 2 - dist (c s) (σ t) ^ 2)) :
    ConvexOn ℝ D (fun t => Busemann.Ray.busemann c (σ t)) := by
  let F : ℝ≥0 → ℝ → ℝ := fun s t =>
    (1 / 2 * (s : ℝ)⁻¹) * (a * t ^ 2 - dist (c s) (σ t) ^ 2 + (s : ℝ) ^ 2)
  have hF (s : ℝ≥0) : ConvexOn ℝ D (F s) :=
    ((hσ s).add_const ((s : ℝ) ^ 2)).smul (by positivity)
  have hlim (t : ℝ) : Tendsto (fun s => F s t) atTop (𝓝 (Busemann.Ray.busemann c (σ t))) := by
    have hB := Busemann.Ray.tendsto_busemannApprox hc (σ t)
    have hinv : Tendsto (fun s : ℝ≥0 => (s : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have hcorr := ((tendsto_const_nhds :
      Tendsto (fun _ : ℝ≥0 => a * t ^ 2) atTop (𝓝 (a * t ^ 2))).sub (hB.pow 2)).mul
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))).mul hinv)
    have h := hB.add hcorr
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s hs
    have hs' : (s : ℝ) ≠ 0 := ne_of_gt hs
    dsimp only [F, Busemann.Ray.busemannApprox]
    rw [dist_comm (c s) (σ t)]
    field_simp
    ring
  refine ⟨(hσ 0).1, ?_⟩
  intro x hx y hy p q hp hq hpq
  exact le_of_tendsto_of_tendsto (hlim (p • x + q • y))
    (((hlim x).const_mul p).add ((hlim y).const_mul q))
    (Eventually.of_forall fun s => (hF s).2 hx hy hp hq hpq)

theorem convexOn_busemann_comp_of_convexOn_sq_sub_sq
    {c : ℝ≥0 → X} (hc : Isometry c) {σ : ℝ → X}
    (hσ : ∀ s : ℝ≥0, ConvexOn ℝ univ (fun t => t ^ 2 - dist (c s) (σ t) ^ 2)) :
    ConvexOn ℝ univ (fun t => Busemann.Ray.busemann c (σ t)) :=
  convexOn_busemann_comp_of_convexOn_mul_sq_sub_sq hc (a := 1)
    (fun s => (hσ s).congr fun t _ => by rw [one_mul])

theorem convexOn_rayExhaustion_comp (o : X) {σ : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D)
    (h : ∀ c : ℝ≥0 → X, Isometry c → c 0 = o → ConvexOn ℝ D (fun t => Busemann.Ray.busemann c (σ t))) :
    ConvexOn ℝ D (fun t => rayExhaustion o (σ t)) := by
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  have hR : 0 ≤ a • rayExhaustion o (σ x) + b • rayExhaustion o (σ y) :=
    add_nonneg (smul_nonneg ha (rayExhaustion_nonneg o _))
      (smul_nonneg hb (rayExhaustion_nonneg o _))
  refine (rayExhaustion_le_iff hR).2 fun c hc hc0 => ?_
  exact ((h c hc hc0).2 hx hy ha hb hab).trans
    (add_le_add (smul_le_smul_of_nonneg_left (busemann_le_rayExhaustion hc hc0 _) ha)
      (smul_le_smul_of_nonneg_left (busemann_le_rayExhaustion hc hc0 _) hb))

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end

end BusemannConvexity

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.Busemann.Ray (busemann busemann_ray)
open DifferentialGeometry.Geometry.Comparison.Soul (rayExhaustion busemann_le_rayExhaustion lipschitzWith_rayExhaustion rayExhaustion_self)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem convexOn_busemann_geodesicFlow
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {c : ℝ≥0 → M} (hc : Isometry c) (p : TangentBundle I M) :
    ConvexOn ℝ univ (fun t => busemann c (g.geodesicFlow p t).proj) :=
  convexOn_busemann_comp_of_convexOn_mul_sq_sub_sq hc (a := g.inner p.proj p.snd p.snd)
    fun s => FiniteMetric.convexOn_inner_mul_sq_sub_sq_dist_geodesicFlow_finite g hr hnorm
      hsec p (c s)

theorem convexOn_rayExhaustion_geodesicFlow
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (o : M) (p : TangentBundle I M) :
    ConvexOn ℝ univ (fun t => rayExhaustion o (g.geodesicFlow p t).proj) :=
  convexOn_rayExhaustion_comp o convex_univ fun _ hc _ =>
    convexOn_busemann_geodesicFlow g hr hnorm hsec hc p

theorem isTotallyConvexFinite_rayExhaustion_sublevel
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (o : M) (t : ℝ) :
    IsTotallyConvexFinite g {x : M | rayExhaustion o x ≤ t} :=
  isTotallyConvexFinite_sublevel (one_le_two.trans hr)
    (fun p ℓ _ => (convexOn_rayExhaustion_geodesicFlow g hr hnorm hsec o p).subset
      (subset_univ _) (convex_Icc 0 ℓ)) t

theorem isCompact_rayExhaustion_sublevel
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (o : M) (t : ℝ) :
    IsCompact {x : M | rayExhaustion o x ≤ t} := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hclosed : ∀ k : ℝ, IsClosed {x : M | rayExhaustion o x ≤ k} := fun k =>
    isClosed_le (lipschitzWith_rayExhaustion o).continuous continuous_const
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ g hr hnorm
  have hmem : ∀ (P : TangentBundle I M) (τ : ℝ), (P, τ) ∈ g.geodesicFlowDomain := fun P τ => by
    rw [hD]; exact mem_univ _
  have : ProperSpace M := (Bundle.ContMDiffRiemannianMetric.hopfRinow_finite g hr hnorm).1
  have key : ∀ k : ℝ, 0 ≤ k → IsCompact {x : M | rayExhaustion o x ≤ k} := by
    intro k hk
    set C := {x : M | rayExhaustion o x ≤ k} with hC
    have hconv : IsTotallyConvexFinite g C :=
      isTotallyConvexFinite_rayExhaustion_sublevel g hr hnorm hsec o k
    have hoC : o ∈ C := by
      change rayExhaustion o o ≤ k
      rw [rayExhaustion_self]
      exact hk
    by_contra hnc
    have hex : ∀ n : ℕ, ∃ x ∈ C, (n : ℝ) + 1 < dist o x := by
      intro n
      by_contra h
      push Not at h
      apply hnc
      refine (isCompact_closedBall o ((n : ℝ) + 1)).of_isClosed_subset (hclosed k) ?_
      intro x hx
      rw [mem_closedBall, dist_comm]
      exact h x hx
    choose x hx hfar using hex
    have hseg := fun n => Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm
      o (x n)
    choose u hu hiso hend using hseg
    have hsegC : ∀ n, ∀ s ∈ Icc 0 (dist o (x n)),
        g.expMap (⟨o, s • u n⟩ : TangentBundle I M) ∈ C := by
      intro n s hs
      have hflow : ∀ τ : ℝ, g.expMap (⟨o, τ • u n⟩ : TangentBundle I M) =
          (g.geodesicFlow (⟨o, u n⟩ : TangentBundle I M) τ).proj := fun τ =>
        g.expMap_smul_eq_proj_geodesicFlow hr1 o (u n) τ (hmem _ _)
      rw [hflow]
      refine hconv _ (dist o (x n)) dist_nonneg hoC ?_ s hs
      rw [← hflow, hend n]
      exact hx n
    have hS := DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.isCompact_finite_unitSphere g o
    obtain ⟨u₀, -, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := u) (fun n => hu n)
    have hcontE : Continuous (fun v : E => g.expMap (⟨o, v⟩ : TangentBundle I M)) := by
      have h := (Bundle.ContMDiffRiemannianMetric.contMDiffOn_expMap_fiber g hr1 o).continuousOn
      have hdom : {v : E | (⟨o, v⟩ : TangentBundle I M) ∈ g.expDomain} = univ := by
        ext v
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact hmem _ 1
      rw [hdom] at h
      exact continuousOn_univ.mp h
    set c₀ : ℝ → M := fun s => g.expMap (⟨o, s • u₀⟩ : TangentBundle I M) with hc₀
    have hpt : ∀ s : ℝ, Tendsto (fun n => g.expMap (⟨o, s • u (φ n)⟩ : TangentBundle I M))
        atTop (𝓝 (c₀ s)) := fun s =>
      ((hcontE.comp (continuous_const_smul s)).tendsto u₀).comp hlim
    have hdiv : Tendsto (fun n => dist o (x (φ n))) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        hφ.tendsto_atTop)
      have := hfar (φ n)
      simp only [Function.comp_apply]
      linarith
    have hev : ∀ s : ℝ, ∀ᶠ n in atTop, s ≤ dist o (x (φ n)) := fun s =>
      hdiv.eventually (eventually_ge_atTop s)
    have hc₀C : ∀ s, 0 ≤ s → c₀ s ∈ C := fun s hs =>
      (hclosed k).mem_of_tendsto (hpt s) ((hev s).mono fun n hn => hsegC (φ n) s ⟨hs, hn⟩)
    have hc₀iso : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (c₀ s) (c₀ t) = |s - t| := by
      intro s hs t ht
      refine tendsto_nhds_unique ((hpt s).dist (hpt t)) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev s, hev t] with n hns hnt
      exact (hiso (φ n) s ⟨hs, hns⟩ t ⟨ht, hnt⟩).symm
    set c : ℝ≥0 → M := fun s => c₀ s with hcdef
    have hcI : Isometry c := by
      refine Isometry.of_dist_eq fun s t => ?_
      rw [hcdef, hc₀iso s s.2 t t.2, NNReal.dist_eq]
    have hc0 : c 0 = o := by
      change g.expMap (⟨o, ((0 : ℝ≥0) : ℝ) • u₀⟩ : TangentBundle I M) = o
      rw [NNReal.coe_zero, zero_smul]
      exact g.expMap_zero hr1 o
    set T : ℝ≥0 := ⟨k + 1, by linarith⟩ with hT
    have hbound := (busemann_le_rayExhaustion hcI hc0 (c T)).trans (hc₀C T T.2)
    rw [busemann_ray hcI T] at hbound
    change k + 1 ≤ k at hbound
    linarith
  by_cases ht : 0 ≤ t
  · exact key t ht
  · exact (key 0 le_rfl).of_isClosed_subset (hclosed t) fun x hx =>
      (show rayExhaustion o x ≤ t from hx).trans (le_of_not_ge ht)

theorem isCompact_isTotallyConvexFinite_rayExhaustion_sublevel
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (o : M) (t : ℝ) :
    IsCompact {x : M | rayExhaustion o x ≤ t} ∧
      IsTotallyConvexFinite g {x : M | rayExhaustion o x ≤ t} :=
  ⟨isCompact_rayExhaustion_sublevel g hr hnorm hsec o t,
    isTotallyConvexFinite_rayExhaustion_sublevel g hr hnorm hsec o t⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

section ShaveRayExhaustion

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.Soul (rayExhaustion)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem shave_rayExhaustion_sublevel_dim_two [ConnectedSpace M] [NoncompactSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) (o : M) {t : ℝ}
    (hne : {x : M | rayExhaustion o x ≤ t}.Nonempty) :
    (frontier {x : M | rayExhaustion o x ≤ t}).Nonempty ∧
      IsCompact {x ∈ {x : M | rayExhaustion o x ≤ t} | ∀ y ∈ {x : M | rayExhaustion o x ≤ t},
        infDist y (frontier {x : M | rayExhaustion o x ≤ t}) ≤
          infDist x (frontier {x : M | rayExhaustion o x ≤ t})} ∧
      {x ∈ {x : M | rayExhaustion o x ≤ t} | ∀ y ∈ {x : M | rayExhaustion o x ≤ t},
        infDist y (frontier {x : M | rayExhaustion o x ≤ t}) ≤
          infDist x (frontier {x : M | rayExhaustion o x ≤ t})}.Nonempty ∧
      IsTotallyConvexFinite g {x ∈ {x : M | rayExhaustion o x ≤ t} |
        ∀ y ∈ {x : M | rayExhaustion o x ≤ t},
          infDist y (frontier {x : M | rayExhaustion o x ≤ t}) ≤
            infDist x (frontier {x : M | rayExhaustion o x ≤ t})} ∧
      {x ∈ {x : M | rayExhaustion o x ≤ t} | ∀ y ∈ {x : M | rayExhaustion o x ≤ t},
        infDist y (frontier {x : M | rayExhaustion o x ≤ t}) ≤
          infDist x (frontier {x : M | rayExhaustion o x ≤ t})} ⊆ {x : M | rayExhaustion o x ≤ t} ∧
      interior {x ∈ {x : M | rayExhaustion o x ≤ t} | ∀ y ∈ {x : M | rayExhaustion o x ≤ t},
        infDist y (frontier {x : M | rayExhaustion o x ≤ t}) ≤
          infDist x (frontier {x : M | rayExhaustion o x ≤ t})} = ∅ := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨hCc, hconv⟩ :=
    isCompact_isTotallyConvexFinite_rayExhaustion_sublevel g (le_trans (by norm_num) hr) hnorm hsec o t
  have hB := nonempty_frontier_iff.2 ⟨hne, hCc.ne_univ⟩
  exact ⟨hB, isCompact_isTotallyConvexFinite_argmax_infDist_frontier g hr hnorm hsec hdim hCc hne
    hconv hB⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end

end ShaveRayExhaustion

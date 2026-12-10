module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteInjectivity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Approximation.MarkedPointEvaluation
public import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficientConvergence
public import DifferentialGeometry.Topology.Manifold.ChartPatch.FiniteCover
public import DifferentialGeometry.Topology.Manifold.CompactCoreEmbedding
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.Approximation

theorem eventually_abs_dist_sub_dist_lt_of_pointedBallApprox
    {X : Type*} [MetricSpace X] {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)]
    {p : ∀ i, Y i} {q : X} {R ε : ℕ → ℝ} (F : ∀ i, PointedBallApprox (p i) q (R i) (ε i))
    (hε : Tendsto ε atTop (𝓝 0)) (f : ∀ i, X → Y i) {C : Set X}
    (hmaps : ∀ᶠ i in atTop, MapsTo (f i) C (closedBall (p i) (R i)))
    (hconv : TendstoUniformlyOn (fun i x => (F i).extendToWholeSpace (f i x)) id atTop C)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ x ∈ C, ∀ y ∈ C, |dist (f i x) (f i y) - dist x y| < η := by
  have hη3 : 0 < η / 3 := by positivity
  have hεη : ∀ᶠ i in atTop, ε i < η / 3 := hε.eventually (gt_mem_nhds hη3)
  have hunif := Metric.tendstoUniformlyOn_iff.mp hconv (η / 3) hη3
  filter_upwards [hmaps, hεη, hunif] with i hmi hεi hui x hx y hy
  have hxR : dist (f i x) (p i) ≤ R i := mem_closedBall.mp (hmi hx)
  have hyR : dist (f i y) (p i) ≤ R i := mem_closedBall.mp (hmi hy)
  have hdist := (F i).distortion ⟨f i x, hxR⟩ ⟨f i y, hyR⟩
  rw [← (F i).extendToWholeSpace_apply (f i x) hxR,
    ← (F i).extendToWholeSpace_apply (f i y) hyR] at hdist
  have hx' := hui x hx
  have hy' := hui y hy
  simp only [id_eq] at hx' hy'
  have htri := dist_dist_dist_le x y ((F i).extendToWholeSpace (f i x))
    ((F i).extendToWholeSpace (f i y))
  rw [Real.dist_eq] at htri
  rw [abs_lt] at hdist ⊢
  constructor
  · nlinarith [abs_lt.mp (lt_of_le_of_lt htri (add_lt_add hx' hy'))]
  · nlinarith [abs_lt.mp (lt_of_le_of_lt htri (add_lt_add hx' hy'))]

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eventually_isLocalDiffeomorphOn_and_injOn_of_chart_convergence
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {K : ℕ} (hK : 1 ≤ K)
    {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace E (Y i)]
    (σ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E X K)
    (d : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (Y i) K)
    (F : ∀ i, X → Y i) {W : Set X} (hW : IsOpen W)
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (F i) W)
    {L : Set E} (hLconv : Convex ℝ L) (hLW : L ⊆ σ.source ∩ σ ⁻¹' W)
    (hcap : ∀ᶠ i in atTop, MapsTo (F i ∘ σ) L (d i).target)
    (hcoord : Analysis.Calculus.MapConvergence.MapCPConvergenceOn L 1 (fun i x => (d i).symm (F i (σ x))) id) :
    ∀ᶠ i in atTop, IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (F i) (σ '' L) ∧
      InjOn (F i) (σ '' L) := by
  have hK0 : ((K : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hK
  have hdiff : ∀ᶠ i in atTop, ∀ z ∈ L,
      DifferentiableAt ℝ (fun x => (d i).symm (F i (σ x))) z := by
    filter_upwards [hcap] with i hi z hz
    have hσz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) K σ z :=
      σ.contMDiffOn_toFun.contMDiffAt (σ.open_source.mem_nhds (hLW hz).1)
    have hFz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) K (F i) (σ z) :=
      (hF i).contMDiffAt (hW.mem_nhds (hLW hz).2)
    have hdz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) K (d i).symm (F i (σ z)) :=
      (d i).contMDiffOn_invFun.contMDiffAt ((d i).open_target.mem_nhds (hi hz))
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hdz.comp z (hFz.comp z hσz)).mdifferentiableAt hK0)
  have hinj := Analysis.Calculus.MapConvergence.MapCPConvergenceOn.eventually_injOn hcoord hLconv hdiff
  filter_upwards [eventually_isLocalDiffeomorphOn_of_chart_convergence hK σ d F hW hF hLW hcap
    hcoord, hinj] with i hloc hi
  refine ⟨hloc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [hi hx hy (by simp only [hxy])]

theorem eventually_exists_partialDiffeomorph_of_chart_cover_convergence
    {X : Type*} [MetricSpace X] [ChartedSpace E X] [Nonempty X]
    {K : ℕ} (hK : 1 ≤ K)
    {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace E (Y i)] {α : Type*}
    (σ : α → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E X K)
    (d : α → ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (Y i) K)
    (F : ∀ i, X → Y i) {W : Set X} (hW : IsOpen W)
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (F i) W)
    (hcover : W ⊆ ⋃ a, (σ a).target)
    (hcoord : ∀ a (L : Set E), IsCompact L → L ⊆ (σ a).source ∩ σ a ⁻¹' W →
      (∀ᶠ i in atTop, MapsTo (F i ∘ σ a) L (d a i).target) ∧
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn L 1 (fun i x => (d a i).symm (F i (σ a x))) id)
    (q : ∀ i, Y i → X) {O : Set X} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOW : closure O ⊆ W)
    (hconv : TendstoUniformlyOn (fun i x => q i (F i x)) id atTop (closure O)) :
    ∀ᶠ i in atTop, ∃ e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) X (Y i) K,
      e.source = O ∧ (e : X → Y i) = F i := by
  have hlocal : ∀ x ∈ closure O, ∃ V ∈ 𝓝 x, ∀ᶠ i in atTop,
      IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (F i) V ∧ InjOn (F i) V := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp (hcover (hOW hx))
    set u : E := (σ a).symm x with hu
    have hus : u ∈ (σ a).source := (σ a).toPartialEquiv.map_target hxa
    have hσu : σ a u = x := (σ a).toPartialEquiv.right_inv hxa
    have hU : IsOpen ((σ a).source ∩ σ a ⁻¹' W) :=
      (σ a).toOpenPartialHomeomorph.isOpen_inter_preimage hW
    have huU : u ∈ (σ a).source ∩ σ a ⁻¹' W := ⟨hus, by rw [mem_preimage, hσu]; exact hOW hx⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU u huU
    have hL : IsCompact (closedBall u (r / 2)) := isCompact_closedBall u (r / 2)
    have hLU : closedBall u (r / 2) ⊆ (σ a).source ∩ σ a ⁻¹' W :=
      (closedBall_subset_ball (by linarith)).trans hrU
    obtain ⟨hcap, hconvL⟩ := hcoord a _ hL hLU
    refine ⟨σ a '' ball u (r / 2), ?_, ?_⟩
    · rw [← hσu]
      exact (σ a).toOpenPartialHomeomorph.image_mem_nhds hus (ball_mem_nhds u (by linarith))
    · filter_upwards [eventually_isLocalDiffeomorphOn_and_injOn_of_chart_convergence hK (σ a)
        (d a) F hW hF (convex_closedBall u (r / 2)) hLU hcap hconvL] with i hi
      have hsub : σ a '' ball u (r / 2) ⊆ σ a '' closedBall u (r / 2) :=
        image_mono ball_subset_closedBall
      exact ⟨fun y => hi.1 ⟨y, hsub y.2⟩, hi.2.mono hsub⟩
  filter_upwards [DifferentialGeometry.Topology.Manifold.eventually_exists_partialDiffeomorph_of_local_diffeomorphs
    hOc hO subset_closure F q (K : ℕ∞ω) hlocal hconv.tendstoLocallyUniformlyOn continuousOn_id
    (injOn_id _)] with i hi
  obtain ⟨e, he, -, hef⟩ := hi
  exact ⟨e, he, hef⟩

end Embedding

theorem exists_stage_comparison_maps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type*} [MetricSpace N] [ChartedSpace E N]
    {K : ℕ} (hK : 1 ≤ K) [IsManifold 𝓘(ℝ, E) K N]
    {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E (Y i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (Y i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (Y i))
    {α : Type*} (σ : α → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E N K)
    (d : α → ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (Y i) ∞)
    (D : α → Set E)
    (hD : ∀ a, IsOpen (D a) ∧ Convex ℝ (D a) ∧ (σ a).source ⊆ D a ∧ ∀ i, D a ⊆ (d a i).source)
    (htrans : ∀ a c (L : Set E), IsCompact L → L ⊆ ((σ a).trans (σ c).symm).source →
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn L K (fun i x => (d c i).symm (d a i x)) ((σ a).trans (σ c).symm) ∧
      ∀ᶠ i in atTop, L ⊆ ((d a i).trans (d c i).symm).source)
    (b : α → E → E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ a, ContDiffOn ℝ (K - 1 : ℕ) (b a) (D a) ∧
      ∀ S : Set E, IsCompact S → S ⊆ D a →
        Analysis.Calculus.MapConvergence.MapCPConvergenceOn S (K - 1) (fun i => pullbackMetricCoefficients (g i) (d a i)) (b a))
    (q : N) (p : ∀ i, Y i) (a₀ : α)
    (h₀ : 0 ∈ (σ a₀).source ∧ σ a₀ 0 = q ∧ ∀ i, d a₀ i 0 = p i)
    (R ε : ℕ → ℝ) (F : ∀ i, PointedBallApprox (p i) q (R i) (ε i))
    (hε : Tendsto ε atTop (𝓝 0))
    (hchart : ∀ a (L : Set E), IsCompact L → L ⊆ (σ a).source →
      (∀ᶠ i in atTop, MapsTo (d a i) L (closedBall (p i) (R i))) ∧
      TendstoUniformlyOn (fun i u => (F i).extendToWholeSpace (d a i u)) (σ a) atTop L)
    (S : Finset α) (C : α → Set N) (hC : ∀ a ∈ S, IsCompact (C a) ∧ C a ⊆ (σ a).target) :
    ∃ (W : Set N) (Fm : ∀ i, N → Y i),
      IsOpen W ∧ IsCompact (closure W) ∧ ((⋃ a ∈ S, C a) ∪ {q}) ⊆ W ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (Fm i) W) ∧
      (∀ᶠ i in atTop, Fm i q = p i) ∧
      (∀ a (L : Set E), IsCompact L → L ⊆ (σ a).source ∩ σ a ⁻¹' W →
        (∀ᶠ i in atTop, MapsTo (Fm i ∘ σ a) L (d a i).target) ∧
        Analysis.Calculus.MapConvergence.MapCPConvergenceOn L K (fun i x => (d a i).symm (Fm i (σ a x))) id ∧
        Analysis.Calculus.MapConvergence.MapCPConvergenceOn L (K - 1)
          (fun i => pullbackMetricCoefficients (g i) (Fm i ∘ σ a)) (b a)) ∧
      (∀ C' : Set N, IsCompact C' → C' ⊆ W →
        TendstoUniformlyOn (fun i x => (F i).extendToWholeSpace (Fm i x)) id atTop C' ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ x ∈ C', ∀ y ∈ C',
          |dist (Fm i x) (Fm i y) - dist x y| < η) ∧
      (∀ O : Set N, IsOpen O → IsCompact (closure O) → closure O ⊆ W →
        ∀ᶠ i in atTop, ∃ e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N (Y i) K,
          e.source = O ∧ (e : N → Y i) = Fm i) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hb ⊢
  have : Nonempty N := ⟨q⟩
  let d' : α → ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (Y i) (k + 1 : ℕ) := fun a i =>
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (d a i) (by exact_mod_cast le_top)
  have hq : q ∈ (σ a₀).target := h₀.2.1 ▸ (σ a₀).toPartialEquiv.map_source h₀.1
  obtain ⟨W, Fm, hW, hWc, hCW, hWσ, hFm, hgerm, hcoord⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_contMDiffOn_with_chart_convergence_on_finite_union
      σ d' D (fun a => (hD a).1) (fun a => (hD a).2.1) (fun a => (hD a).2.2.1)
      (fun a i => (hD a).2.2.2 i) htrans a₀ q hq S C (fun a ha => (hC a ha).1)
      (fun a ha => (hC a ha).2)
  have hcover : W ⊆ ⋃ a, (σ a).target := by
    intro x hx
    rcases hWσ (subset_closure hx) with hx₀ | hxS
    · exact mem_iUnion.mpr ⟨a₀, hx₀⟩
    · obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hxS
      exact mem_iUnion.mpr ⟨a, hxa⟩
  have hcap : ∀ C' : Set N, IsCompact C' → C' ⊆ W →
      (∀ᶠ i in atTop, MapsTo (Fm i) C' (closedBall (p i) (R i))) ∧
      TendstoUniformlyOn (fun i x => (F i).extendToWholeSpace (Fm i x)) id atTop C' :=
    fun C' hC' hC'W =>
      eventually_mapsTo_and_tendstoUniformlyOn_of_chart_cover hC' hC'W
        (fun a => (σ a).toOpenPartialHomeomorph) (fun a i => (d a i).toOpenPartialHomeomorph)
        Fm (fun i => (F i).extendToWholeSpace) (fun i => closedBall (p i) (R i)) hcover
        (fun a L hL hLW => ⟨(hcoord a L hL hLW).1, Analysis.Calculus.MapConvergence.tendstoUniformlyOn_of_cPConvergence
          ((hcoord a L hL hLW).2.mono_order (Nat.zero_le _))⟩)
        (fun a L hL hLs => (hchart a L hL hLs).2) (fun a L hL hLs => (hchart a L hL hLs).1)
  refine ⟨W, Fm, hW, hWc, hCW, hFm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgerm] with i hi
    rw [hi.eq_of_nhds]
    have h0 : (σ a₀).symm q = 0 := by
      rw [← h₀.2.1]
      exact (σ a₀).toPartialEquiv.left_inv h₀.1
    change d a₀ i ((σ a₀).symm q) = p i
    rw [h0]
    exact h₀.2.2 i
  · intro a L hL hLW
    refine ⟨(hcoord a L hL hLW).1, (hcoord a L hL hLW).2, ?_⟩
    exact DifferentialGeometry.Geometry.pullbackMetricCoefficients_comp_mapCP_convergence_of_chart_convergence
      hW (hD a).1 (σ a) (fun _ hx => (hD a).2.2.1 hx.1) g (d a) (fun i => (hD a).2.2.2 i) Fm
      (Eventually.of_forall hFm) (fun L hL hLW => (hcoord a L hL hLW).1)
      (fun L hL hLW => (hcoord a L hL hLW).2) (fun S hS hSD => (hb a).2 S hS hSD) (hb a).1 hL
      hLW
  · intro C' hC' hC'W
    exact ⟨(hcap C' hC' hC'W).2, fun η hη =>
      eventually_abs_dist_sub_dist_lt_of_pointedBallApprox F hε Fm (hcap C' hC' hC'W).1
        (hcap C' hC' hC'W).2 hη⟩
  · intro O hO hOc hOW
    exact eventually_exists_partialDiffeomorph_of_chart_cover_convergence hK σ d' Fm hW hFm hcover
      (fun a L hL hLW => ⟨(hcoord a L hL hLW).1, (hcoord a L hL hLW).2.mono_order hK⟩)
      (fun i => (F i).extendToWholeSpace) hO hOc hOW (hcap _ hOc (hOW.trans subset_rfl)).2

theorem exists_stage_comparison_maps_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type*} [MetricSpace N] [ChartedSpace E N]
    {K : ℕ} (hK : 1 ≤ K) [IsManifold 𝓘(ℝ, E) K N]
    {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E (Y i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (Y i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (Y i))
    {α : Type*} (σ : α → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E N K)
    (d : α → ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (Y i) ∞)
    (D : α → Set E)
    (hD : ∀ a, IsOpen (D a) ∧ Convex ℝ (D a) ∧ (σ a).source ⊆ D a ∧ ∀ i, D a ⊆ (d a i).source)
    (htrans : ∀ a c (L : Set E), IsCompact L → L ⊆ ((σ a).trans (σ c).symm).source →
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn L K (fun i x => (d c i).symm (d a i x)) ((σ a).trans (σ c).symm) ∧
      ∀ᶠ i in atTop, L ⊆ ((d a i).trans (d c i).symm).source)
    (b : α → E → E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ a, ContDiffOn ℝ (K - 1 : ℕ) (b a) (D a) ∧
      ∀ S : Set E, IsCompact S → S ⊆ D a →
        Analysis.Calculus.MapConvergence.MapCPConvergenceOn S (K - 1) (fun i => pullbackMetricCoefficients (g i) (d a i)) (b a))
    (q : N) (p : ∀ i, Y i) (a₀ : α)
    (h₀ : 0 ∈ (σ a₀).source ∧ σ a₀ 0 = q ∧ ∀ i, d a₀ i 0 = p i)
    (R ε : ℕ → ℝ) (F : ∀ i, PointedBallApprox (p i) q (R i) (ε i))
    (hε : Tendsto ε atTop (𝓝 0))
    (hchart : ∀ a (L : Set E), IsCompact L → L ⊆ (σ a).source →
      (∀ᶠ i in atTop, MapsTo (d a i) L (closedBall (p i) (R i))) ∧
      TendstoUniformlyOn (fun i u => (F i).extendToWholeSpace (d a i u)) (σ a) atTop L)
    {B : Set N} (hB : IsCompact B) (hBσ : B ⊆ ⋃ a, (σ a).target) :
    ∃ (W : Set N) (Fm : ∀ i, N → Y i),
      IsOpen W ∧ IsCompact (closure W) ∧ B ∪ {q} ⊆ W ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (Fm i) W) ∧
      (∀ᶠ i in atTop, Fm i q = p i) ∧
      (∀ a (L : Set E), IsCompact L → L ⊆ (σ a).source ∩ σ a ⁻¹' W →
        (∀ᶠ i in atTop, MapsTo (Fm i ∘ σ a) L (d a i).target) ∧
        Analysis.Calculus.MapConvergence.MapCPConvergenceOn L K (fun i x => (d a i).symm (Fm i (σ a x))) id ∧
        Analysis.Calculus.MapConvergence.MapCPConvergenceOn L (K - 1)
          (fun i => pullbackMetricCoefficients (g i) (Fm i ∘ σ a)) (b a)) ∧
      (∀ C' : Set N, IsCompact C' → C' ⊆ W →
        TendstoUniformlyOn (fun i x => (F i).extendToWholeSpace (Fm i x)) id atTop C' ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ x ∈ C', ∀ y ∈ C',
          |dist (Fm i x) (Fm i y) - dist x y| < η) ∧
      (∀ O : Set N, IsOpen O → IsCompact (closure O) → closure O ⊆ W →
        ∀ᶠ i in atTop, ∃ e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N (Y i) K,
          e.source = O ∧ (e : N → Y i) = Fm i) := by
  obtain ⟨S, hS⟩ := hB.elim_finite_subcover (fun a => (σ a).target) (fun a => (σ a).open_target)
    hBσ
  obtain ⟨C, hCc, hCσ, hBC⟩ :=
    hB.finite_compact_cover S (fun a => (σ a).target) (fun a _ => (σ a).open_target) hS
  obtain ⟨W, Fm, hW, hWc, hCW, hrest⟩ := exists_stage_comparison_maps hK g σ d D hD htrans b hb
    q p a₀ h₀ R ε F hε hchart S C (fun a _ => ⟨hCc a, hCσ a⟩)
  refine ⟨W, Fm, hW, hWc, ?_, hrest⟩
  rw [hBC]
  exact hCW

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

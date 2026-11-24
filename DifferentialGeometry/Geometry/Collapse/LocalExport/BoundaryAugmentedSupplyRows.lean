module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedModelTable
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSlimDifferential
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupportSlot
public import DifferentialGeometry.Geometry.Metric.Comparison.RiemannianLipschitzDerivative

@[expose] public section

section ModelBinding


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem mvfderiv_smul_block (W : CompactCarrier.{0})
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}
    (P : BoundaryCollar W g K A w₀ ε) (b : Fin P.cusp.count) (c R : ℝ)
    (x : W.pieceInterior ⊤)
    (hx : ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = x.val ∧ 2 < q.2.val 0 ∧ q.2.val 0 < 98)
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => R⁻¹ • P.block b y) x u =
      fderiv ℝ boundaryBlock (P.height b x)
        (mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (P.height b y - c) / R) x u) := by
  obtain ⟨q, -, hqx, hq2, hq98⟩ := hx
  have hO : IsOpen ((P.cusp.collar b).toFun ''
      {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 98}) :=
    (P.cusp.collar b).isOpen_image ((isOpen_lt continuous_const continuous_cusp_height).inter
      (isOpen_lt continuous_cusp_height continuous_const))
      fun q hq => cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hq.2.le
  have hmem : x.val ∈ (P.cusp.collar b).toFun ''
      {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 98} := ⟨q, ⟨hq2, hq98⟩, hqx⟩
  have hev : P.block b =ᶠ[𝓝 x.val] fun y => boundaryBlock (P.height b y) := by
    filter_upwards [hO.mem_nhds hmem] with y hy
    exact indicator_of_mem hy _
  have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (P.height b) x.val :=
    (P.contMDiff_height b _).mdifferentiableAt (by simp)
  have hBd : MDifferentiableAt W.model 𝓘(ℝ, ℝ × ℝ) (P.block b) x.val :=
    (P.contMDiff_block b _).mdifferentiableAt (by simp)
  set w := mfderiv (𝓡 3) W.model Subtype.val x u with hw
  have hblock : mvfderiv W.model (P.block b) x.val w =
      fderiv ℝ boundaryBlock (P.height b x) (mvfderiv W.model (P.height b) x.val w) := by
    rw [DifferentialGeometry.Analysis.mvfderiv_congr hev w]
    exact DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hηd (differentiable_boundaryBlock _).hasFDerivAt w
  have hBdv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y : W.pieceInterior ⊤ => P.block b y) x :=
    hBd.comp x (mdifferentiableAt_val W x)
  have hηdv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y : W.pieceInterior ⊤ => P.height b y) x :=
    hηd.comp x (mdifferentiableAt_val W x)
  have hL : mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => R⁻¹ • P.block b y) x u =
      R⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => P.block b y) x u := by
    have h := DifferentialGeometry.Analysis.mvfderiv_clm_comp (R⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) hBdv u
    simpa using h
  have hRr : mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (P.height b y - c) / R) x u =
      R⁻¹ * mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => P.height b y) x u := by
    have hφ : HasDerivAt (fun t : ℝ => (t - c) / R) R⁻¹ (P.height b x) := by
      have := ((hasDerivAt_id (P.height b x)).sub_const c).div_const R
      simpa [div_eq_mul_inv] using this
    rw [DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hηdv hφ.hasFDerivAt u,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  rw [hL, hRr, mvfderiv_comp_val W (P.block b) x hBd u,
    mvfderiv_comp_val W (P.height b) x hηd u, ← hw, hblock, ← smul_eq_mul, map_smul]

theorem norm_sign_row_le_one {a : ℝ} (ha : a = 1 ∨ a = -1) :
    ‖a • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
  have ha1 : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> norm_num
  rw [norm_smul, ha1, one_mul]
  exact ContinuousLinearMap.norm_id_le

theorem model_errors_sign (W : CompactCarrier.{0})
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}
    (P : BoundaryCollar W g K A w₀ ε) (b : Fin P.cusp.count)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) (ρ : W.Carrier → ℝ)
    (hρ : ∀ p, 0 < ρ p) {Pst : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ Pst)
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ Pst) (j x : W.pieceInterior ⊤)
    (hρ1 : ρ j ≤ 1)
    (hx : ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = x.val ∧ 2 < q.2.val 0 ∧ q.2.val 0 < 98)
    (η : W.pieceInterior ⊤ → ℝ) {a θ : ℝ} (ha : a = 1 ∨ a = -1)
    (hval : |(P.height b x - P.height b j) / ρ j - a * (η x - η j)| < θ)
    (hdiff : ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      |mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (P.height b y - P.height b j) / ρ j) x u -
        a * mvfderiv 𝓘(ℝ, E3) η x u| ≤
        θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
          x u u))
    (hη : ∀ u : TangentSpace 𝓘(ℝ, E3) x, |mvfderiv 𝓘(ℝ, E3) η x u| ≤
      2 * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u)) :
    ‖(ρ j)⁻¹ • P.block b x - boundaryModel (P.height b j) (ρ j)
        (a • ContinuousLinearMap.id ℝ ℝ) (η j) (η x)‖ ≤ Pst * θ ∧
    ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      ‖mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (ρ j)⁻¹ • P.block b y) x u -
        fderiv ℝ (boundaryModel (P.height b j) (ρ j) (a • ContinuousLinearMap.id ℝ ℝ)
          (η j)) (η x) (mvfderiv 𝓘(ℝ, E3) η x u)‖ ≤
        3 * Pst * θ * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u) := by
  have hρj := hρ j
  have hA := norm_sign_row_le_one ha
  have hrow : ∀ r : ℝ, (a • ContinuousLinearMap.id ℝ ℝ) r = a * r := fun r => by simp
  have hval' : |(P.height b x - P.height b j) / ρ j -
      (a • ContinuousLinearMap.id ℝ ℝ) (η x - η j)| < θ := by rw [hrow]; exact hval
  have hblock : P.block b x = boundaryBlock (P.height b x) := by
    obtain ⟨q, -, hqx, hq2, hq98⟩ := hx
    have hmem : x.val ∈ (P.cusp.collar b).toFun ''
        {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 98} := ⟨q, ⟨hq2, hq98⟩, hqx⟩
    exact indicator_of_mem hmem _
  refine ⟨?_, fun u => ?_⟩
  · rw [hblock]
    exact boundaryModel_value_error hP _ hρj _ _ _ hval'
  · obtain ⟨θ', hθ', hθ'u⟩ := hdiff
    rw [mvfderiv_smul_block W g P b (P.height b j) (ρ j) x hx u]
    refine boundaryModel_differential_error hP hP2 _ hρj hρ1 hA _ hval' ?_ hθ'.le ?_
    · rw [hrow]; exact hθ'u u
    · rw [Real.norm_eq_abs]; exact hη u

section ChartBounds

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

theorem abs_mvfderiv_slim_coord_le {β₁ Δ σs : ℝ} {K : ℕ} {j : X}
    (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) (hσs : 0 ≤ σs) {x : X}
    (hx : dist x j < 10 ^ 6 * Δ * ρ j) (u : TangentSpace 𝓘(ℝ, E3) x) :
    |mvfderiv 𝓘(ℝ, E3) c.coord x u| ≤ (1 + σs) *
      Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  obtain ⟨-, hlipc, hdiffc, -⟩ := c.split_test hσs
  have hxb : x ∈ ball j (10 ^ 6 * Δ * ρ j) := mem_ball.mpr hx
  have h := DifferentialGeometry.norm_mvfderiv_le_of_lipschitz_rescale g hmetric isOpen_ball hxb
    (hdiffc x hx) (L := 1 + σs) (by linarith only [hσs]) (hρ j)
    (fun y' _ z' _ => by rw [Real.norm_eq_abs]; exact hlipc y' z') u
  rwa [Real.norm_eq_abs] at h

theorem abs_mvfderiv_edge_coord_le {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}
    {U₁ U₂ : Set X} (E : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ E.centres) (hσc : 0 ≤ σc) {x : X} (hx : dist x j < 100 * Δ * ρ j)
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    |mvfderiv 𝓘(ℝ, E3) (E.coordOfMem j hj) x u| ≤ (1 + σc) *
      Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  obtain ⟨Y, mY, q, f, -, -, hlipc, hdiffc, -⟩ := E.exists_split_test hj hσc
  have hxb : x ∈ ball j (100 * Δ * ρ j) := mem_ball.mpr hx
  have h := DifferentialGeometry.norm_mvfderiv_le_of_lipschitz_rescale g hmetric isOpen_ball hxb
    (hdiffc x hx) (L := 1 + σc) (by linarith only [hσc]) (hρ j)
    (fun y' _ z' _ => by rw [Real.norm_eq_abs]; exact hlipc y' z') u
  rwa [Real.norm_eq_abs] at h

end ChartBounds

theorem model_errors_reference (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ εB : ℝ}
    (P : BoundaryCollar W g K A w₀ εB) (hεB : εB ≤ 1 / 4) (ρ : W.Carrier → ℝ)
    (hρ : ∀ p, 0 < ρ p) {Λ Δ β₁ C K₀ : ℝ} (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ) (hβ₁ : 0 < β₁)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β₁ ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β₁ ^ 3 * (1000000 * Δ) < 1)
    (hC : C ≤ 95 / 100 * (1000000 * Δ)) (hCK : C ≤ K₀) {Pst : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ Pst)
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ Pst)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) :
    letI := inducedMetricSpace ĝ
    ∀ (j : W.pieceInterior ⊤),
    (∀ y ∈ Metric.ball j (K₀ * ρ j), ∀ z ∈ Metric.ball j (K₀ * ρ j),
      riemannianEDistOf g y.val z.val = edist y z) →
    ∀ (b : Fin P.cusp.count), b ∈ P.boundarySupportList j.val (C * ρ j) →
    ∀ (η : W.pieceInterior ⊤ → ℝ) (a θ : ℝ), (a = 1 ∨ a = -1) →
    (∀ y : W.pieceInterior ⊤, dist y j < C * ρ j →
      |(P.height b y - P.height b j) / ρ j - a * (η y - η j)| < θ) →
    (∀ x : W.pieceInterior ⊤, dist x j < C * ρ j → ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      |mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (P.height b y - P.height b j) / ρ j) x u -
        a * mvfderiv 𝓘(ℝ, E3) η x u| ≤
        θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
          x u u)) →
    (∀ x : W.pieceInterior ⊤, dist x j < C * ρ j → ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      |mvfderiv 𝓘(ℝ, E3) η x u| ≤
        2 * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
          x u u)) →
    ∀ x : W.pieceInterior ⊤, dist x j < C * ρ j →
      ‖(ρ j)⁻¹ • P.block b x - boundaryModel (P.height b j) (ρ j)
          (a • ContinuousLinearMap.id ℝ ℝ) (η j) (η x)‖ ≤ Pst * θ ∧
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        ‖mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (ρ j)⁻¹ • P.block b y) x u -
          fderiv ℝ (boundaryModel (P.height b j) (ρ j) (a • ContinuousLinearMap.id ℝ ℝ)
            (η j)) (η x) (mvfderiv 𝓘(ℝ, E3) η x u)‖ ≤
          3 * Pst * θ * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u) := by
  intro j hcons b hb η a θ ha hval hdiff hη x hx
  let instM_BCG8b : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have hρj := hρ j
  obtain ⟨hρp, hband, -⟩ := P.mem_boundarySupportList hεB hρ hΛ hΔ0 hβ₁ hlip hcol hΛΔ
    hreq hC (Empty.elim : Empty → W.Carrier) (Empty.elim : Empty → ℝ) (fun k => k.elim) hb
  have hρ1 : ρ j ≤ 1 := by
    have h1 : β₁ ^ 3 < 1 := by nlinarith only [hreq, hΔ, pow_pos hβ₁ 3]
    have h2 : ρ j < β₁ ^ 3 / 500 := hρp
    linarith only [h1, h2]
  have hxg : x.val ∈ riemannianBallOf g j.val (C * ρ j) := by
    have hCρ : 0 < C * ρ j := lt_of_le_of_lt dist_nonneg hx
    have hK₀ρ : C * ρ j ≤ K₀ * ρ j := mul_le_mul_of_nonneg_right hCK hρj.le
    have hjb : j ∈ Metric.ball j (K₀ * ρ j) := Metric.mem_ball_self (lt_of_lt_of_le hCρ hK₀ρ)
    have hxb : x ∈ Metric.ball j (K₀ * ρ j) := Metric.mem_ball.mpr (lt_of_lt_of_le hx hK₀ρ)
    change riemannianEDistOf g j.val x.val < ENNReal.ofReal (C * ρ j)
    rw [hcons j hjb x hxb, edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hCρ).mpr hx
  obtain ⟨q, hq, hqx, hq19, hq91, -, -⟩ := hband x.val hxg
  exact model_errors_sign W g P b ĝ ρ hρ hP hP2 j x hρ1
    ⟨q, hq, hqx, by linarith only [hq19], by linarith only [hq91]⟩ η ha (hval x hx) (hdiff x hx)
    (hη x hx)

theorem model_errors_slim_edge (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ εB : ℝ}
    (P : BoundaryCollar W g K A w₀ εB) (hεB : εB ≤ 1 / 4) (ρ : W.Carrier → ℝ)
    (hρ : ∀ p, 0 < ρ p) {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs K₀ : ℝ} (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ₁ : 0 < β 1)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1) (hσc : 0 ≤ σc) (hσc1 : σc ≤ 1) (hK₀ : 950000 * Δ ≤ K₀)
    {Pst : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ Pst)
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ Pst)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) :
    letI := inducedMetricSpace ĝ
    ∀ (_ : CompleteSpace (W.pieceInterior ⊤)) (U₁ U₂ Ue₁ Ue₂ : Set (W.pieceInterior ⊤))
      (F : LocalChartFamilyWithEdgeFamilyOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂),
    (∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.slim.centres),
      (∀ y ∈ Metric.ball j (K₀ * ρ j), ∀ z ∈ Metric.ball j (K₀ * ρ j),
        riemannianEDistOf g y.val z.val = edist y z) →
      ∀ bb ∈ P.boundarySupportList j.val (950000 * Δ * ρ j),
      ∀ a θ : ℝ, (a = 1 ∨ a = -1) →
      (∀ y : W.pieceInterior ⊤, dist y j < 950000 * Δ * ρ j →
        |(P.height bb y - P.height bb j) / ρ j -
          a * ((F.slim.centre j hj).coord y - (F.slim.centre j hj).coord j)| < θ) →
      (∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * ρ j → ∃ θ' < θ,
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (P.height bb y - P.height bb j) / ρ j) x u -
          a * mvfderiv 𝓘(ℝ, E3) (F.slim.centre j hj).coord x u| ≤
          θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
            x u u)) →
      ∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * ρ j →
        ‖(ρ j)⁻¹ • P.block bb x - boundaryModel (P.height bb j) (ρ j)
            (a • ContinuousLinearMap.id ℝ ℝ) ((F.slim.centre j hj).coord j)
            ((F.slim.centre j hj).coord x)‖ ≤ Pst * θ ∧
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          ‖mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (ρ j)⁻¹ • P.block bb y) x u -
            fderiv ℝ (boundaryModel (P.height bb j) (ρ j) (a • ContinuousLinearMap.id ℝ ℝ)
              ((F.slim.centre j hj).coord j)) ((F.slim.centre j hj).coord x)
              (mvfderiv 𝓘(ℝ, E3) (F.slim.centre j hj).coord x u)‖ ≤
            3 * Pst * θ * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u)) ∧
    ∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.edgeB.centres),
      (∀ y ∈ Metric.ball j (K₀ * ρ j), ∀ z ∈ Metric.ball j (K₀ * ρ j),
        riemannianEDistOf g y.val z.val = edist y z) →
      ∀ bb ∈ P.boundarySupportList j.val (20 * Δ * ρ j),
      ∀ a θ : ℝ, (a = 1 ∨ a = -1) →
      (∀ y : W.pieceInterior ⊤, dist y j < 20 * Δ * ρ j →
        |(P.height bb y - P.height bb j) / ρ j -
          a * (F.edgeB.coordOfMem j hj y - F.edgeB.coordOfMem j hj j)| < θ) →
      (∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * ρ j → ∃ θ' < θ,
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (P.height bb y - P.height bb j) / ρ j) x u -
          a * mvfderiv 𝓘(ℝ, E3) (F.edgeB.coordOfMem j hj) x u| ≤
          θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
            x u u)) →
      ∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * ρ j →
        ‖(ρ j)⁻¹ • P.block bb x - boundaryModel (P.height bb j) (ρ j)
            (a • ContinuousLinearMap.id ℝ ℝ) (F.edgeB.coordOfMem j hj j)
            (F.edgeB.coordOfMem j hj x)‖ ≤ Pst * θ ∧
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          ‖mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (ρ j)⁻¹ • P.block bb y) x u -
            fderiv ℝ (boundaryModel (P.height bb j) (ρ j) (a • ContinuousLinearMap.id ℝ ℝ)
              (F.edgeB.coordOfMem j hj j)) (F.edgeB.coordOfMem j hj x)
              (mvfderiv 𝓘(ℝ, E3) (F.edgeB.coordOfMem j hj) x u)‖ ≤
            3 * Pst * θ * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u) := by
  intro _ U₁ U₂ Ue₁ Ue₂ F
  let instM_BCG8b : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have hCslim : 950000 * Δ ≤ 95 / 100 * (1000000 * Δ) := by
    norm_num [← mul_assoc]
  have hC20 : 20 * Δ ≤ 950000 * Δ :=
    mul_le_mul_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 950000) hΔ0.le
  have hσs2 : 1 + σs ≤ 2 := by
    calc
      1 + σs ≤ 1 + 1 := add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hσs1
      _ = 2 := by norm_num
  have hσc2 : 1 + σc ≤ 2 := by
    calc
      1 + σc ≤ 1 + 1 := add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hσc1
      _ = 2 := by norm_num
  refine ⟨fun j hj hcons bb hbb a θ ha hval hdiff => ?_,
    fun j hj hcons bb hbb a θ ha hval hdiff => ?_⟩
  · refine model_errors_reference W g P hεB ρ hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq
      (C := 950000 * Δ) hCslim hK₀ hP hP2 ĝ j hcons bb hbb (F.slim.centre j hj).coord
      a θ ha hval hdiff
      (fun x hx u => ?_)
    have hx' : dist x j < 10 ^ 6 * Δ * ρ j :=
      lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (950000 : ℝ) ≤ 10 ^ 6) hΔ0.le) (hρ j).le)
    have h := abs_mvfderiv_slim_coord_le (F.slim.centre j hj) hσs hx' u
    have hN := Real.sqrt_nonneg
      ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u)
    exact h.trans (mul_le_mul_of_nonneg_right hσs2 hN)
  · refine model_errors_reference W g P hεB ρ hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq
      (C := 20 * Δ) (hC20.trans hCslim) (hC20.trans hK₀) hP hP2 ĝ j hcons bb hbb
      (F.edgeB.coordOfMem j hj) a θ ha hval hdiff (fun x hx u => ?_)
    have hx' : dist x j < 100 * Δ * ρ j :=
      lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 100) hΔ0.le) (hρ j).le)
    have h := abs_mvfderiv_edge_coord_le F.edgeB hj hσc hx' u
    have hN := Real.sqrt_nonneg
      ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u)
    exact h.trans (mul_le_mul_of_nonneg_right hσc2 hN)

end DifferentialGeometry.Geometry.Collapse
end

end ModelBinding

section ModelCircle


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section ChartBound

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

theorem norm_mvfderiv_circle_coord_le {β : ℕ → ℝ} {γ : ℝ} {U₁ U₂ : Set X}
    (C : CircleFamilyOn 𝓘(ℝ, E3) X ρ hρ β U₁ U₂) {j : X} (hj : j ∈ C.centres)
    (ad : CircleAdaptedCentreOn X g hmetric ρ hρ β γ U₁ U₂ C j hj) (hγ : 0 ≤ γ) {x : X}
    (hx : dist x j < 200 * ρ j) (u : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (let c := C.chart j hj;
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord) x u‖ ≤
      (1 + γ) *
        Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  have hρj := hρ j
  have hcc0 := C.chart_center j hj
  have hlip0 := ad.lipschitz
  have hlip : ∀ y ∈ ball j (200 * ρ j), ∀ z ∈ ball j (200 * ρ j),
      ‖(let c := C.chart j hj; letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord) y -
        (let c := C.chart j hj; letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord) z‖ ≤
        (1 + γ) * ((ρ j)⁻¹ * dist y z) := by
    intro y hy z hz
    have hya : (ρ j)⁻¹ * dist y j < 200 := by
      rw [inv_mul_lt_iff₀ hρj]; linarith only [mem_ball.mp hy]
    have hza : (ρ j)⁻¹ * dist z j < 200 := by
      rw [inv_mul_lt_iff₀ hρj]; linarith only [mem_ball.mp hz]
    let c := C.chart j hj
    let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    have hcc : c.center = j := hcc0
    have hl : LipschitzOnWith (Real.toNNReal (1 + γ)) c.coord (ball j 200) := hlip0
    have hyB : y ∈ ball j 200 := hya
    have hzB : z ∈ ball j 200 := hza
    have hd := hl.dist_le_mul y hyB z hzB
    rw [Real.coe_toNNReal _ (by linarith only [hγ]), dist_eq_norm] at hd
    exact hd
  have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²)
      (let c := C.chart j hj; letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord) x := by
    have hxa : (ρ j)⁻¹ * dist x j < 200 := by
      rw [inv_mul_lt_iff₀ hρj]; linarith only [hx]
    let c := C.chart j hj
    let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    have hcc : c.center = j := hcc0
    have hsm : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ c.coord (ball c.center 200) :=
      c.contMDiffOn_coord
    have hxB : x ∈ ball c.center 200 := by rw [hcc]; exact hxa
    exact (hsm.contMDiffAt (isOpen_ball.mem_nhds hxB)).mdifferentiableAt (by simp)
  exact DifferentialGeometry.norm_mvfderiv_le_of_lipschitz_rescale g hmetric isOpen_ball (mem_ball.mpr hx) hdiff
    (L := 1 + γ) (by linarith only [hγ]) hρj hlip u

end ChartBound

theorem norm_circleRow_le_one (Ab : ℝ² →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hAb : Ab.comp (ContinuousLinearMap.adjoint Ab) = ContinuousLinearMap.id ℝ _) :
    ‖(EuclideanSpace.proj (0 : Fin 1)).comp Ab‖ ≤ 1 := by
  have hp : ‖(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact PiLp.norm_apply_le v 0
  calc ‖(EuclideanSpace.proj (0 : Fin 1)).comp Ab‖
      ≤ ‖(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ * ‖Ab‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul hp (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint Ab hAb)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

attribute [local instance] interiorCharted interiorManifold

theorem model_errors_row {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ}
    {A : ℝ → ℝ} {w₀ ε : ℝ} (P : BoundaryCollar W g K A w₀ ε) (b : Fin P.cusp.count)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) (ρ : W.Carrier → ℝ)
    (hρ : ∀ p, 0 < ρ p) {Pst : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ Pst)
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ Pst) (j x : W.pieceInterior ⊤)
    (hρ1 : ρ j ≤ 1)
    (hx : ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = x.val ∧ 2 < q.2.val 0 ∧ q.2.val 0 < 98)
    (η : W.pieceInterior ⊤ → E) {Ar : E →L[ℝ] ℝ} (hA : ‖Ar‖ ≤ 1) {θ : ℝ}
    (hval : |(P.height b x - P.height b j) / ρ j - Ar (η x - η j)| < θ)
    (hdiff : ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      |mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (P.height b y - P.height b j) / ρ j) x u -
        Ar (mvfderiv 𝓘(ℝ, E3) η x u)| ≤
        θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
          x u u))
    (hη : ∀ u : TangentSpace 𝓘(ℝ, E3) x, ‖mvfderiv 𝓘(ℝ, E3) η x u‖ ≤
      2 * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
        x u u)) :
    ‖(ρ j)⁻¹ • P.block b x - boundaryModel (P.height b j) (ρ j) Ar (η j) (η x)‖ ≤
      Pst * θ ∧
    ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      ‖mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (ρ j)⁻¹ • P.block b y) x u -
        fderiv ℝ (boundaryModel (P.height b j) (ρ j) Ar (η j)) (η x)
          (mvfderiv 𝓘(ℝ, E3) η x u)‖ ≤
        3 * Pst * θ * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u) := by
  have hρj := hρ j
  have hblock : P.block b x = boundaryBlock (P.height b x) := by
    obtain ⟨q, -, hqx, hq2, hq98⟩ := hx
    have hmem : x.val ∈ (P.cusp.collar b).toFun ''
        {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 98} := ⟨q, ⟨hq2, hq98⟩, hqx⟩
    exact indicator_of_mem hmem _
  refine ⟨?_, fun u => ?_⟩
  · rw [hblock]
    exact boundaryModel_value_error hP _ hρj _ _ _ hval
  · obtain ⟨θ', hθ', hθ'u⟩ := hdiff
    rw [mvfderiv_smul_block W g P b (P.height b j) (ρ j) x hx u]
    exact boundaryModel_differential_error hP hP2 _ hρj hρ1 hA _ hval (hθ'u u) hθ'.le
      (hη u)

theorem model_errors_circle (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ εB : ℝ}
    (P : BoundaryCollar W g K A w₀ εB) (hεB : εB ≤ 1 / 4) (ρ : W.Carrier → ℝ)
    (hρ : ∀ p, 0 < ρ p) {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V K₀ : ℝ} (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ₁ : 0 < β 1)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hK₀ : 10 ≤ K₀)
    {Pst : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ Pst)
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ Pst)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) :
    letI := inducedMetricSpace ĝ
    ∀ (_ : CompleteSpace (W.pieceInterior ⊤)) (U₁ U₂ : Set (W.pieceInterior ⊤))
      (F : LocalChartFamilyWithZeroModelsOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁ U₂)
      (j : W.pieceInterior ⊤) (hj : j ∈ F.circle.centres),
      (∀ y ∈ Metric.ball j (K₀ * ρ j), ∀ z ∈ Metric.ball j (K₀ * ρ j),
        riemannianEDistOf g y.val z.val = edist y z) →
      ∀ bb ∈ P.boundarySupportList j.val (10 * ρ j),
      ∀ (Ab : ℝ² →L[ℝ] EuclideanSpace ℝ (Fin 1)) (θ : ℝ),
        Ab.comp (ContinuousLinearMap.adjoint Ab) = ContinuousLinearMap.id ℝ _ →
      (∀ y : W.pieceInterior ⊤, dist y j < 10 * ρ j →
        ‖EuclideanSpace.single 0 ((P.height bb y - P.height bb j) / ρ j) -
          Ab ((let c := F.circle.chart j hj;
              letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord y) -
            (let c := F.circle.chart j hj;
              letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord j))‖
          < θ) →
      (∀ x : W.pieceInterior ⊤, dist x j < 10 * ρ j → ∃ θ' < θ,
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (P.height bb y - P.height bb j) / ρ j) x u -
          Ab (mvfderiv 𝓘(ℝ, E3) (let c := F.circle.chart j hj;
              letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord)
            x u) 0| ≤
          θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner
            x u u)) →
      ∀ x : W.pieceInterior ⊤, dist x j < 10 * ρ j →
        ‖(ρ j)⁻¹ • P.block bb x - boundaryModel (P.height bb j) (ρ j)
            ((EuclideanSpace.proj (0 : Fin 1)).comp Ab)
            (let c := F.circle.chart j hj;
              letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord j)
            (let c := F.circle.chart j hj;
              letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord x)‖ ≤
          Pst * θ ∧
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          ‖mvfderiv 𝓘(ℝ, E3) (fun y : W.pieceInterior ⊤ => (ρ j)⁻¹ • P.block bb y) x u -
            fderiv ℝ (boundaryModel (P.height bb j) (ρ j)
              ((EuclideanSpace.proj (0 : Fin 1)).comp Ab)
              (let c := F.circle.chart j hj;
                letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord j))
              (let c := F.circle.chart j hj;
                letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord x)
              (mvfderiv 𝓘(ℝ, E3) (let c := F.circle.chart j hj;
                letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord)
                x u)‖ ≤
            3 * Pst * θ * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u) := by
  intro _ U₁ U₂ F j hj hcons bb hbb Ab θ hAb hval hdiff x hx
  let instM_BCG8b : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have hρj := hρ j
  obtain ⟨hρp, hband, -⟩ := P.mem_boundarySupportList hεB hρ hΛ hΔ0 hβ₁ hlip hcol hΛΔ
    hreq (C := 10) (by linarith only [hΔ]) (Empty.elim : Empty → W.Carrier)
    (Empty.elim : Empty → ℝ) (fun k => k.elim) hbb
  have hρ1 : ρ j ≤ 1 := by
    have h1 : β 1 ^ 3 < 1 := by nlinarith only [hreq, hΔ, pow_pos hβ₁ 3]
    linarith only [h1, hρp]
  have hxg : x.val ∈ riemannianBallOf g j.val (10 * ρ j) := by
    have hCρ : 0 < 10 * ρ j := by positivity
    have hK₀ρ : 10 * ρ j ≤ K₀ * ρ j := mul_le_mul_of_nonneg_right hK₀ hρj.le
    have hjb : j ∈ Metric.ball j (K₀ * ρ j) := Metric.mem_ball_self (lt_of_lt_of_le hCρ hK₀ρ)
    have hxb : x ∈ Metric.ball j (K₀ * ρ j) := Metric.mem_ball.mpr (lt_of_lt_of_le hx hK₀ρ)
    change riemannianEDistOf g j.val x.val < ENNReal.ofReal (10 * ρ j)
    rw [hcons j hjb x hxb, edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hCρ).mpr hx
  obtain ⟨q, hq, hqx, hq19, hq91, -, -⟩ := hband x.val hxg
  have hrow : ∀ v : ℝ², ((EuclideanSpace.proj (0 : Fin 1)).comp Ab) v = Ab v 0 := fun v => rfl
  refine model_errors_row W g P bb ĝ ρ hρ hP hP2 j x hρ1
    ⟨q, hq, hqx, by linarith only [hq19], by linarith only [hq91]⟩ _
    (norm_circleRow_le_one Ab hAb) ?_ ?_ ?_
  · rw [hrow]
    have h := hval x hx
    refine lt_of_le_of_lt ?_ h
    have h0 := PiLp.norm_apply_le (EuclideanSpace.single 0 ((P.height bb x - P.height bb j) / ρ j) -
      Ab ((let c := F.circle.chart j hj;
          letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord x) -
        (let c := F.circle.chart j hj;
          letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord j))) 0
    simpa [Real.norm_eq_abs] using h0
  · obtain ⟨θ', hθ', h⟩ := hdiff x hx
    exact ⟨θ', hθ', fun u => by rw [hrow]; exact h u⟩
  · intro u
    have h := norm_mvfderiv_circle_coord_le F.circle hj (F.circleAdapted j hj) hγ
      (x := x) (by nlinarith only [hx, hρj]) u
    have hN := Real.sqrt_nonneg
      ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u)
    nlinarith only [h, hN, hγ1]

end DifferentialGeometry.Geometry.Collapse
end

end ModelCircle


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem norm_circleRow_le_one (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) :
    ‖S.circleRow j i‖ ≤ 1 := by
  unfold circleRow
  split_ifs with h
  · exact Collapse.norm_circleRow_le_one _ (Classical.choose_spec (S.ba_spec.1 j h.1 i h.2)).1
  · rw [norm_zero]
    exact zero_le_one

theorem norm_edgeRow_le_one (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) :
    ‖S.edgeRow j i‖ ≤ 1 := by
  unfold edgeRow
  split_ifs with h
  · exact norm_sign_row_le_one (Classical.choose_spec (S.ba_spec.2.1 j h.1 i h.2)).1
  · rw [norm_zero]
    exact zero_le_one

theorem norm_slimRow_le_one (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) :
    ‖S.slimRow j i‖ ≤ 1 := by
  unfold slimRow
  split_ifs with h
  · exact norm_sign_row_le_one (Classical.choose_spec (S.ba_spec.2.2 j h.1 i h.2)).1
  · rw [norm_zero]
    exact zero_le_one

theorem circleRow_value_bound {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 0)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 0 j) :
    letI := inducedMetricSpace S.completion.metric
    ∀ y : W.pieceInterior ⊤, dist y j < 10 * S.rho j →
      |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
        S.circleRow j i (S.circleEta j y - S.circleEta j j)| < θ := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.circle.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (10 * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.circleRow j i = (EuclideanSpace.proj (0 : Fin 1)).comp
      (Classical.choose (S.ba_spec.1 j hj' i hmeet)) := by
    unfold circleRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : S.circleEta j =
      (let c := S.family.forgetZeroSublevelTypes.circle.chart j hj'
       letI := (inducedMetricSpace S.completion.metric).rescale (S.rho j)⁻¹
         (inv_pos.mpr (S.rho_pos j))
       c.coord) := by
    unfold BoundarySupplyCore.circleEta
    rw [dite_eq_left (show j ∈ S.family.circle.centres from hj)]
    rfl
  intro y hy
  have hle : |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
      S.circleRow j i (S.circleEta j y - S.circleEta j j)| ≤
      ‖EuclideanSpace.single 0
        ((S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j) -
        (Classical.choose (S.ba_spec.1 j hj' i hmeet))
          (S.circleEta j y - S.circleEta j j)‖ := by
    rw [hrow]
    have h := PiLp.norm_apply_le (EuclideanSpace.single 0
      ((S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j) -
      (Classical.choose (S.ba_spec.1 j hj' i hmeet))
        (S.circleEta j y - S.circleEta j j)) (0 : Fin 1)
    rw [Real.norm_eq_abs] at h
    convert h using 2
    simp
  exact lt_of_le_of_lt hle (by simpa [heta] using (Classical.choose_spec (S.ba_spec.1 j hj' i hmeet)).2.1 y hy)

theorem circleRow_deriv_bound {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 0)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 0 j) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x : W.pieceInterior ⊤, dist x j < 10 * S.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j)
            x u - S.circleRow j i (mvfderiv 𝓘(ℝ, E3) (S.circleEta j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((S.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (S.rho_pos j)) 2) S.completion.metric).inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.circle.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (10 * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.circleRow j i = (EuclideanSpace.proj (0 : Fin 1)).comp
      (Classical.choose (S.ba_spec.1 j hj' i hmeet)) := by
    unfold circleRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : S.circleEta j =
      (let c := S.family.forgetZeroSublevelTypes.circle.chart j hj'
       letI := (inducedMetricSpace S.completion.metric).rescale (S.rho j)⁻¹
         (inv_pos.mpr (S.rho_pos j))
       c.coord) := by
    unfold BoundarySupplyCore.circleEta
    rw [dite_eq_left (show j ∈ S.family.circle.centres from hj)]
    rfl
  intro x hx
  rw [hrow, heta]
  exact (Classical.choose_spec (S.ba_spec.1 j hj' i hmeet)).2.2 x hx

theorem edgeRow_value_and_deriv_bounds {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 1 j) :
    letI := inducedMetricSpace S.completion.metric
    (∀ y : W.pieceInterior ⊤, dist y j < 20 * Δ * S.rho j →
      |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
        S.edgeRow j i (S.edgeEta j y - S.edgeEta j j)| < θ) ∧
    ∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * S.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j)
            x u - S.edgeRow j i (mvfderiv 𝓘(ℝ, E3) (S.edgeEta j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((S.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (S.rho_pos j)) 2) S.completion.metric).inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.edgeB.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.edgeRow j i =
      Classical.choose (S.ba_spec.2.1 j hj' i hmeet) • ContinuousLinearMap.id ℝ ℝ := by
    unfold edgeRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : S.edgeEta j = S.family.forgetZeroSublevelTypes.edgeB.coordOfMem j hj' := by
    unfold BoundarySupplyCore.edgeEta
    rw [dite_eq_left (show j ∈ S.family.edgeB.centres from hj)]
    rfl
  have hspec := Classical.choose_spec (S.ba_spec.2.1 j hj' i hmeet)
  rw [hrow, heta]
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · exact hspec.2.1 y hy
  · obtain ⟨θ', hθ', hu⟩ := hspec.2.2 x hx
    exact ⟨θ', hθ', hu⟩

theorem slimRow_value_and_deriv_bounds {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 2)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 2 j) :
    letI := inducedMetricSpace S.completion.metric
    (∀ y : W.pieceInterior ⊤, dist y j < 950000 * Δ * S.rho j →
      |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
        S.slimRow j i (S.slimEta j y - S.slimEta j j)| < θ) ∧
    ∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * S.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j)
            x u - S.slimRow j i (mvfderiv 𝓘(ℝ, E3) (S.slimEta j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((S.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (S.rho_pos j)) 2) S.completion.metric).inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.slim.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.slimRow j i =
      Classical.choose (S.ba_spec.2.2 j hj' i hmeet) • ContinuousLinearMap.id ℝ ℝ :=
    dite_eq_left ⟨hj', hmeet⟩
  have heta : S.slimEta j = (S.family.forgetZeroSublevelTypes.slim.centre j hj').coord :=
    dite_eq_left (show j ∈ S.family.slim.centres from hj)
  have hspec := Classical.choose_spec (S.ba_spec.2.2 j hj' i hmeet)
  exact hrow.symm ▸ heta.symm ▸ hspec.2

end BoundarySupply

section Binding

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {st : Fin 3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}

theorem BoundaryStageReferences.model_eq_augmented
    (R : BoundaryStageReferences Φ st E eta row) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres st) :
    R.planes.model a = augmentedModel (augIntProjCLM ∘ R.planes.model a)
      (S.boundaryList st a)
      (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) := by
  funext z
  refine PiLp.ext fun t => ?_
  rcases t with t | i
  · rfl
  · rw [augmentedModel_apply_inr]
    by_cases hi : i ∈ S.boundaryList st a
    · rw [R.model_listed a ha i hi z, augmentedBlocks_of_mem _ hi]
      rfl
    · rw [R.model_unlisted a ha i hi z, augmentedBlocks_of_notMem _ hi, Pi.zero_apply,
        map_zero]

theorem BoundaryStageReferences.model_slot_eq
    (R : BoundaryStageReferences Φ st E eta row) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres st) (i : Fin S.boundaryCollar.cusp.count) :
    (fun z => R.planes.model a z (Sum.inr i)) = fun z => planeBlockEmbed
      (augmentedBlocks (S.boundaryList st a)
        (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) i z) := by
  funext z
  rw [R.model_eq_augmented ha]
  rfl

theorem norm_planeBlockEmbed_comp_le (Tb : E →L[ℝ] ℝ × ℝ) :
    ‖planeBlockEmbed.comp Tb‖ ≤ 2 * ‖Tb‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (norm_planeBlockEmbed_le (Tb w)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Tb.le_opNorm w) zero_le_two

theorem BoundaryStageReferences.norm_fderiv_model_slot_le
    (R : BoundaryStageReferences Φ st E eta row) {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) (hrow : ∀ a i, ‖row a i‖ ≤ 1)
    {a : W.pieceInterior ⊤} (ha : a ∈ S.stageCentres st) (i : Fin S.boundaryCollar.cusp.count)
    (z : E) : ‖fderiv ℝ (fun z => R.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P := by
  rw [R.model_slot_eq ha i]
  have hP0 := nonneg_of_boundaryBlock_bound hP
  by_cases hi : i ∈ S.boundaryList st a
  · simp only [augmentedBlocks_of_mem _ hi]
    have hd := (hasFDerivAt_boundaryModel (S.boundaryCollar.height i a) (S.rho_pos a).ne' (row a i)
      (eta a a) z).differentiableAt
    have hcs : ContinuousSMul ℝ (WithLp 2 (ℝ² × ℝ)) := IsBoundedSMul.continuousSMul
    rw [show (fun z => planeBlockEmbed (bmBlocks (fun i => S.boundaryCollar.height i a)
        (S.rho a) (row a) (eta a a) i z)) = planeBlockEmbed ∘
        boundaryModel (S.boundaryCollar.height i a) (S.rho a) (row a i) (eta a a) from rfl,
      (planeBlockEmbed.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    refine (norm_planeBlockEmbed_comp_le _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_fderiv_boundaryModel_le hP _
      (S.rho_pos a).ne' (hrow a i) _ _) zero_le_two
  · simp only [augmentedBlocks_of_notMem _ hi, Pi.zero_apply, map_zero, fderiv_const_apply,
      norm_zero]
    positivity

end Binding

namespace BoundaryAugmentedData

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}

theorem norm_fderiv_model_slot_le (D : BoundaryAugmentedData S Φ) {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) (i : Fin S.boundaryCollar.cusp.count) :
    (∀ a ∈ S.stageCentres 0, ∀ z : ℝ²,
      ‖fderiv ℝ (fun z => D.circle.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P) ∧
    (∀ a ∈ S.stageCentres 1, ∀ z : ℝ,
      ‖fderiv ℝ (fun z => D.edge.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P) ∧
    ∀ a ∈ S.stageCentres 2, ∀ z : ℝ,
      ‖fderiv ℝ (fun z => D.slim.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P :=
  ⟨fun _ ha z => D.circle.norm_fderiv_model_slot_le hP S.norm_circleRow_le_one ha i z,
    fun _ ha z => D.edge.norm_fderiv_model_slot_le hP S.norm_edgeRow_le_one ha i z,
    fun _ ha z => D.slim.norm_fderiv_model_slot_le hP S.norm_slimRow_le_one ha i z⟩

end BoundaryAugmentedData

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreFlowW
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Kernel

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ}

namespace BoundaryCollar

variable {P : BoundaryCollar W g K A w₀ ε} {b : Fin P.cusp.count}

theorem marker_eq_one_on_front {u v : Fin P.cusp.count → W.Carrier → ℝ} {εd : ℝ}
    (hεd : εd < 1 / 1000000)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1) {x : W.Carrier}
    (hx : x ∈ P.cuspFront b u v) : v b x = 1 :=
  (P.front_localization hεd hBI hBFM hx).2.2.1

theorem front_height_bounds {u v : Fin P.cusp.count → W.Carrier → ℝ} {εd : ℝ}
    (hεd : εd < 1 / 1000000)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1) {x : W.Carrier}
    (hx : x ∈ P.cuspFront b u v) :
    x ∈ P.safeBand b ∧ 3999 / 100 < P.height b x ∧ P.height b x < 4001 / 100 := by
  obtain ⟨hsafe, hloc, -, -⟩ := P.front_localization hεd hBI hBFM hx
  have h := abs_lt.mp hloc
  exact ⟨hsafe, by linarith [h.1], by linarith [h.2]⟩

theorem mfderiv_u_sub_forty_ne_zero (hε : ε ≤ 1 / 1000)
    {u v : Fin P.cusp.count → W.Carrier → ℝ} (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u b))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃ : 0 ≤ c₃) (hR : 80 * εd + 102 / 100 * c₃ < 1)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1)
    (hBD : ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u b y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w))
    {x : W.Carrier} (hx : x ∈ P.cuspFront b u v) :
    mfderiv W.model 𝓘(ℝ, ℝ) (fun y => u b y - 40) x ≠ 0 := by
  have hdd := P.defining_differential_ne_zero hε hu hεd hc₃ hR hBI hBFM hBD hx
  have heq : (fun y => u b y - 40) =ᶠ[𝓝 x] fun y => u b y - 40 * v b y := by
    filter_upwards [P.marker_eq_one_near_front hεd hBI hBFM hx] with y hy
    rw [hy, mul_one]
  rw [heq.mfderiv_eq]
  exact hdd

theorem cuspCore_inter_boundary {u v : Fin P.cusp.count → W.Carrier → ℝ} {εd : ℝ}
    (hεd : εd < 1 / 1000000)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1) :
    P.cuspCore b u v ∩ {y | W.model.IsBoundaryPoint y} = P.cusp.component b := by
  rw [P.cuspCore_eq hεd hBI hBFM]
  ext y
  constructor
  · rintro ⟨hy, hb⟩
    exact P.mem_component_of_isBoundaryPoint hεd hBI hBFM hb hy
  · intro hy
    refine ⟨?_, ?_⟩
    · change P.coreLevel b (u b) y ≤ 40
      rw [P.coreLevel_eq_levelBase b (u b) hy]
      linarith [P.levelBase_lt_thirtyNine b]
    · exact (W.model.isInteriorPoint_or_isBoundaryPoint y).resolve_left
        (not_isInteriorPoint_of_mem_component P b hy)

variable (P) in
structure BoundaryCuspCoreComponent (u v : Fin P.cusp.count → W.Carrier → ℝ)
    (b : Fin P.cusp.count) : Prop where
  compact_core : IsCompact (P.cuspCore b u v)
  whole_inner_collar :
    ∃ (K' : Set W.Carrier) (Φ : ℝ → Diffeomorph W.model W.model W.Carrier W.Carrier ∞),
      IsCompact K' ∧
      (∀ x ∈ K', x ∈ P.collarBand b ∧ 38 < P.height b x ∧ P.height b x < 42) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod W.model) W.model ∞ (fun q : ℝ × W.Carrier => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
      (∀ y, ¬ W.model.IsInteriorPoint y → ∀ᶠ z in 𝓝 y, ∀ t, Φ t z = z) ∧
      (∀ t x, P.coreLevelT b (u b) (Real.smoothTransition t) (Φ t x) = P.level b x) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        ∀ x, P.coreLevelT b (u b) τ (Φ t x) = P.level b x) ∧
      (∀ c : ℝ, Φ 1 '' {x | P.level b x ≤ c} = {x | P.coreLevel b (u b) x ≤ c}) ∧
      Φ 1 '' {x | P.level b x ≤ 40} = P.cuspCore b u v ∧
      Φ 1 '' {x | P.level b x = 40} = P.cuspFront b u v
  labelled_smooth_product :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (P.cuspCore b u v),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (P.cuspCore b u v) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : P.cuspCore b u v => (y : W.Carrier)) ∧
      (∀ y : P.cuspCore b u v, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ P.cusp.component b ∨ (y : W.Carrier) ∈ P.cuspFront b u v)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc (0 : ℝ) 1)
          (P.cuspCore b u v) ∞,
        (∀ p, (D p : W.Carrier) ∈ P.cusp.component b ↔ (p.2 : ℝ) = 0) ∧
        ∀ p, (D p : W.Carrier) ∈ P.cuspFront b u v ↔ (p.2 : ℝ) = 1
  boundary_label :
    P.cuspCore b u v ∩ {y | W.model.IsBoundaryPoint y} = P.cusp.component b
  boundary_front_disjoint : Disjoint (P.cusp.component b) (P.cuspFront b u v)
  relative_frontier_eq : frontier (P.cuspCore b u v) = P.cuspFront b u v
  front_localization : ∀ x ∈ P.cuspFront b u v,
    x ∈ P.safeBand b ∧ 3999 / 100 < P.height b x ∧ P.height b x < 4001 / 100
  marker_on_front : ∀ x ∈ P.cuspFront b u v, v b x = 1 ∧ ∀ᶠ y in 𝓝 x, v b y = 1
  u_differential_ne_zero : ∀ x ∈ P.cuspFront b u v,
    mfderiv W.model 𝓘(ℝ, ℝ) (fun y => u b y - 40) x ≠ 0
  defining_differential_ne_zero : ∀ x ∈ P.cuspFront b u v,
    mfderiv W.model 𝓘(ℝ, ℝ) (fun y => u b y - 40 * v b y) x ≠ 0
  core_subset_collar :
    P.cuspCore b u v ⊆ (P.cusp.collar b).toFun '' {q : CuspHalfSpace | q.2.val 0 < 42}
  strict_marker_equivalence :
    P.cuspCore b u v =
        P.cuspNeighborhood b ∪ {x | (9 / 10 : ℝ) < v b x ∧ u b x ≤ 40 * v b x} ∧
      P.cuspFront b u v = {x | (9 / 10 : ℝ) < v b x ∧ u b x = 40 * v b x}

theorem boundaryCuspCoreComponent (hε : ε ≤ 1 / 1000)
    {u v : Fin P.cusp.count → W.Carrier → ℝ} (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u b))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1)
    (hBD : ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u b y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w)) :
    P.BoundaryCuspCoreComponent u v b := by
  have hR := register_R hεd hc₃
  refine ⟨?_, cuspCore_relative_flow hε hu hεd hc₃0 hR hBI hBFM hBD,
    P.cuspCore_labelled_product hε hu hεd hc₃0 hR hBI hBFM hBD,
    cuspCore_inter_boundary hεd hBI hBFM, ?_,
    P.frontier_cuspCore hε hu hεd hc₃0 hR hBI hBFM hBD,
    fun x hx => front_height_bounds hεd hBI hBFM hx,
    fun x hx => ⟨marker_eq_one_on_front hεd hBI hBFM hx,
      P.marker_eq_one_near_front hεd hBI hBFM hx⟩,
    fun x hx => mfderiv_u_sub_forty_ne_zero hε hu hεd hc₃0 hR hBI hBFM hBD hx,
    fun x hx => P.defining_differential_ne_zero hε hu hεd hc₃0 hR hBI hBFM hBD hx,
    P.cuspCore_subset_collar hεd hBI,
    ⟨P.cuspCore_eq_strict hεd hBI hBFM, P.cuspFront_eq_strict hεd hBI hBFM⟩⟩
  · rw [P.cuspCore_eq hεd hBI hBFM]
    exact (isClosed_le (P.contMDiff_coreLevel b hu).continuous
      continuous_const).isCompact
  · rw [Set.disjoint_left]
    intro x hX hH
    have h40 : P.coreLevel b (u b) x = 40 := by
      rw [P.cuspFront_eq hεd hBI hBFM] at hH
      exact hH
    rw [P.coreLevel_eq_levelBase b (u b) hX] at h40
    linarith [P.levelBase_lt_thirtyNine b]

variable (P) in
theorem cuspCore_row (hε : ε ≤ 1 / 1000) {u v : Fin P.cusp.count → W.Carrier → ℝ}
    (hu : ∀ b, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u b))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ b x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ b, ∀ x ∈ P.safeBand b, v b x = 1)
    (hBD : ∀ b, ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u b y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w))
    {ζ : Type*} (Zb : ζ → Set W.Carrier)
    (halt : (∃ (i j : Fin P.cusp.count), i ≠ j ∧
        ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
          (∀ p, D p ∈ P.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
            ∀ p, D p ∈ P.cusp.component j ↔ (p.2 : ℝ) = 1) ∨
      ((∀ i j : Fin P.cusp.count, i ≠ j →
        Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
          ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
        ∀ j (i : Fin P.cusp.count),
          Disjoint (Zb j) ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))) :
    (∀ b, P.BoundaryCuspCoreComponent u v b) ∧ P.BoundaryGeometricOutput u v Zb :=
  ⟨fun b => boundaryCuspCoreComponent hε (hu b) hεd hc₃0 hc₃ (hBI b) (hBFM b) (hBD b),
    P.boundaryGeometricOutput hε hu hεd hc₃0 hc₃ hBI hBFM hBD Zb halt⟩

end BoundaryCollar

end Kernel

section Components

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem row_of_separatedZeroBall
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz oM)
    (hgeometry :
      letI := inducedMetricSpace M.metric
      letI := M.complete
      letI := F.instMetricN
      letI := F.instChartedN
      letI := F.instMetricC
      LabelledWholeProduct P ∨
        ((∀ i j : Fin P.cusp.count, i ≠ j →
          Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
            ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
          Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
          ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
            ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
        (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
          Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
            ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
        Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
            riemannianBallOf g z.val (F.zero.zero z hz).radius)
          (⋃ i, tsupport (P.toBoundaryCollar.block i))))
    {u v : Fin P.cusp.count → W.Carrier → ℝ}
    (hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u i))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ i x, |u i x - (P.block i x).1| < εd ∧ |v i x - (P.block i x).2| < εd)
    (hBFM : ∀ i, ∀ x ∈ P.safeBand i, v i x = 1)
    (hBD : ∀ i, ∀ x ∈ P.collarBand i, 38 ≤ P.height i x →
      P.height i x ≤ 42 →
      ∀ y : TangentSpace W.model x, |mvfderiv W.model (fun z => u i z - P.height i z) x y| ≤
        c₃ * Real.sqrt (g.inner x y y)) :
    (∀ i, P.toBoundaryCollar.BoundaryCuspCoreComponent u v i) ∧
      BoundaryCollar.BoundaryGeometricOutput P.toBoundaryCollar u v
        (zeroBall (M := M) (Bscale := Bscale) (F := F)) :=
  P.toBoundaryCollar.cuspCore_row (cuspTolerance_le_thousandth _ _ _) hu
    hεd hc₃0 hc₃ hBI hBFM hBD zeroBall (geometric_alternative P M Bscale F hgeometry)

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem row_supply {u v : Fin S.boundaryCollar.cusp.count → W.Carrier → ℝ}
    (hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u i))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ i x, |u i x - (S.boundaryCollar.block i x).1| < εd ∧ |v i x - (S.boundaryCollar.block i x).2| < εd)
    (hBFM : ∀ i, ∀ x ∈ S.boundaryCollar.safeBand i, v i x = 1)
    (hBD : ∀ i, ∀ x ∈ S.boundaryCollar.collarBand i, 38 ≤ S.boundaryCollar.height i x →
      S.boundaryCollar.height i x ≤ 42 →
      ∀ y : TangentSpace W.model x, |mvfderiv W.model (fun z => u i z - S.boundaryCollar.height i z) x y| ≤
        c₃ * Real.sqrt (g.inner x y y)) :
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent u v i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar u v
        S.zeroBall :=
  Collapse.row_of_separatedZeroBall S.collar S.boundaryCompletion S.scale S.charts
    S.geometricCases hu hεd hc₃0 hc₃ hBI hBFM hBD

end BoundarySupplyCore

end Components

end DifferentialGeometry.Geometry.Collapse

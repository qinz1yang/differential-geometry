module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.SmoothLayer2

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

/-! ### Numerical steps of the chain estimates -/

private theorem stage_tube_lt_of_error_V2_BAUGD {d cc sg rho radius : ℝ}
    (herror : d < cc * rho) (hbudget : cc ≤ 3 * sg / 10) (hrho : 0 ≤ rho)
    (hradius : 3 / 5 * (sg * rho) ≤ radius) (hscale : 0 ≤ sg * rho) : d < radius := by
  have h3 : (3 * sg / 10) * rho = 3 / 10 * (sg * rho) := by ring
  have h4 : (3 / 10 : ℝ) * (sg * rho) ≤ 3 / 5 * (sg * rho) :=
    mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) / 10 ≤ 3 / 5) hscale
  have h1 : cc * rho ≤ 3 / 5 * (sg * rho) :=
    le_trans (mul_le_mul_of_nonneg_right hbudget hrho) (le_trans (le_of_eq h3) h4)
  exact lt_of_lt_of_le herror (le_trans h1 hradius)

private theorem stage_value_error_lt_V2_BAUGD
    {xi sg cc boundNext rho inc prev projected : ℝ}
    (hxi : 0 ≤ xi) (hcc : 0 ≤ cc) (hrho : 0 < rho)
    (hbudget : cc + (5 / 3 * xi * sg + (1 + xi) * cc) < boundNext)
    (hinc : inc ≤ xi * (5 / 3 * (sg * rho)) + projected)
    (hprojected : projected ≤ prev) (hprev : prev < cc * rho) :
    inc + prev < boundNext * rho := by
  have hcross : 0 ≤ xi * cc := mul_nonneg hxi hcc
  have hexp1 : (1 + xi) * cc = cc + xi * cc := by ring
  have h2cc : 2 * cc ≤ cc + (1 + xi) * cc := by
    rw [hexp1, two_mul, ← add_assoc]
    exact le_add_of_nonneg_right hcross
  have hbudget' : 5 / 3 * xi * sg + 2 * cc < boundNext := by
    have h1 : 5 / 3 * xi * sg + 2 * cc ≤ 5 / 3 * xi * sg + (cc + (1 + xi) * cc) :=
      add_le_add (le_refl (5 / 3 * xi * sg)) h2cc
    have h1' : 5 / 3 * xi * sg + (cc + (1 + xi) * cc) =
        cc + (5 / 3 * xi * sg + (1 + xi) * cc) := by ring
    exact lt_of_le_of_lt (h1.trans h1'.le) hbudget
  have hgap : 0 < boundNext - 5 / 3 * xi * sg - 2 * cc := by
    rw [sub_sub]
    exact sub_pos.mpr hbudget'
  have hprod := mul_pos hgap hrho
  have hexp : (boundNext - 5 / 3 * xi * sg - 2 * cc) * rho =
      boundNext * rho - xi * (5 / 3 * (sg * rho)) - 2 * (cc * rho) := by ring
  linarith only [hinc, hprojected, hprev, hprod, hexp]

private theorem contributor_cancel_radius_BAUGD (R x : ℝ) (hR : 0 < R)
    (hx : R * x ≤ R / 50) : x ≤ 1 / 50 := by
  have hx' : R * x ≤ R * (1 / 50) := by
    simpa only [div_eq_mul_inv, one_mul] using hx
  exact le_of_mul_le_mul_left hx' hR

private theorem contributor_norm_bound_BAUGD {H : Type} [NormedAddCommGroup H] (a b : H)
    (hab : ‖a - b‖ ≤ (1 / 50 : ℝ)) (hb : ‖b‖ ≤ (13 / 2 : ℝ)) : ‖a‖ ≤ (8 : ℝ) := by
  have htri := norm_le_insert' a b
  linarith only [htri, hab, hb]

private theorem contributor_scale_bound_BAUGD (a b R d di dq L : ℝ) (hL : 0 ≤ L)
    (hR : 3 / 4 * R ≤ b) (hab : |a - b| ≤ L * d) (htri : d ≤ di + dq)
    (hdi : di ≤ 10 * R) (hdq : dq ≤ 10 * R) : |a - b| ≤ 80 / 3 * L * b := by
  have hscale : L * (20 * R) ≤ 80 / 3 * L * b := by
    calc
      _ = (80 / 3) * (L * (3 / 4 * R)) := by ring
      _ ≤ (80 / 3) * (L * b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hL) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ L * d := hab
    _ ≤ L * (di + dq) := mul_le_mul_of_nonneg_left htri hL
    _ ≤ L * (10 * R + 10 * R) := mul_le_mul_of_nonneg_left (add_le_add hdi hdq) hL
    _ = L * (20 * R) := by ring
    _ ≤ _ := hscale

/-! ### Points in the support of a stage cutoff -/

section CutoffSupport

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

namespace BoundaryStageChain

theorem interior_of_cutoff_zero (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) {p : W.Carrier}
    (hp : boundaryOriginalMap P M Bscale F p ∈ tsupport (Φ.cutoff 0)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ Φ.stageCore 0 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  rw [← hmap] at hp
  obtain ⟨q, hq, j, hj, hd, hη⟩ := C.cutoff_bindings.1.2.2.2.1 p hp
  exact ⟨q, hq, hcore 0 (mem_actualSlots_stageCore_circle (P := P) hj hd
    (hη.trans (by norm_num)))⟩

theorem interior_of_cutoff_one (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) {p : W.Carrier}
    (hp : C.g₁ p ∈ tsupport (Φ.cutoff 1)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ Φ.stageCore 1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hp' : Φ.adjust 0 (C.slot 0).map (Φ.stageMap p) ∈ tsupport (Φ.cutoff 1) := by
    rw [hmap]
    exact hp
  obtain ⟨q, hq, j, hj, hd, hη, ht⟩ := C.cutoff_bindings.2.1.2.2.2.1 p hp'
  exact ⟨q, hq, hcore 1 (mem_actualSlots_stageCore_edge (P := P) hj hd hη.le ht.le)⟩

theorem interior_of_cutoff_two (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) {p : W.Carrier}
    (hp : C.g₂ p ∈ tsupport (Φ.cutoff 2)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ Φ.stageCore 2 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hp' : Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) ∈
      tsupport (Φ.cutoff 2) := by
    rw [hmap]
    exact hp
  obtain ⟨q, hq, j, hj, hd, hη⟩ := C.cutoff_bindings.2.2.2.2.2.1 p hp'
  have hη' : |slimEta M Bscale F j q| ≤ 7 * (100000 * Δ) := by
    rw [show (100000 : ℝ) = 10 ^ 5 by norm_num]
    exact hη.le
  exact ⟨q, hq, hcore 2 (mem_actualSlots_stageCore_slim (P := P) hj hd hη')⟩

theorem loc (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (st : Fin 3) (p : W.Carrier)
    (hp : C.stage st.castSucc p ∈ tsupport (Φ.cutoff st)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ Φ.stageCore st := by
  fin_cases st
  · exact interior_of_cutoff_zero C hmap hcore hp
  · exact interior_of_cutoff_one C hmap hcore hp
  · exact interior_of_cutoff_two C hmap hcore hp

theorem stagePre_two (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : C.g₂ p ∈ tsupport (Φ.cutoff 2))
    (hg : C.g₂ p = Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p))) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj 2 (Φ.stageMap p) ∈ Φ.stageCloud 2 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have h' := h
  rw [hg] at h'
  obtain ⟨q, hq, -⟩ := C.cutoff_bindings.2.2.2.2.2.1 p h'
  exact ⟨q, hq, stageCloud_two_of_tsupport C hcore p h hg⟩

theorem scale_eq_blend (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2) :
    C.scale = (fun z => scaleMarker M Bscale F P z + Φ.cutoff 0 z *
      (scaleMarker M Bscale F P ((C.slot 0).map z) - scaleMarker M Bscale F P z)) ∘
        boundaryOriginalMap P M Bscale F := by
  funext p
  rw [Function.comp_apply, scale_eq_g₁ C h1 h2, g₁_apply_of_augmentedPlane,
    scaleMarker_adjust_zero h0]

end BoundaryStageChain

end CutoffSupport

/-! ### Error bounds along the chain -/

section ChainErrors

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

theorem g₁_error_lt_of_augmentedPlane (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (p : W.Carrier) :
    ‖C.g₁ p - boundaryOriginalMap P M Bscale F p‖ < c 0 * Bscale.rho p := by
  have hN := C.numbers
  have hΞ := (hN.1 0).1
  have hsg := (hN.1 0).2.1
  have hv : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hρ := Bscale.rho_pos p
  have hB := C.cutoff_bindings
  rw [g₁_apply_of_augmentedPlane]
  by_cases hz : boundaryOriginalMap P M Bscale F p ∈ tsupport (Φ.cutoff 0)
  · obtain ⟨q, rfl, hq⟩ := interior_of_cutoff_zero C hmap hcore hz
    have hx : Φ.stageProj 0 (Φ.stageMap q.val) ∈ Φ.stageCloud 0 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP hsg.le hq
    have h := adjust_sub_le_stageProj_V2_BAUGD (C.slot 0) hx
      (lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 3 / 5)
        (mul_pos hsg (Bscale.rho_pos q.val))) hr.1)
      (hB.1.2.1 _)
    have h2 : Ξ 0 * DP.stageRadius 0 (Sg 0) (Φ.stageProj 0 (Φ.stageMap q.val)) ≤
        Ξ 0 * (5 / 3 * (Sg 0 * Bscale.rho q)) :=
      mul_le_mul_of_nonneg_left hr.2 hΞ.le
    rw [← hmap]
    calc _ ≤ Ξ 0 * (5 / 3 * (Sg 0 * Bscale.rho q)) := h.trans h2
      _ = (5 / 3 * Ξ 0 * Sg 0) * Bscale.rho q := by ring
      _ < c 0 * Bscale.rho q := mul_lt_mul_of_pos_right hv hρ
  · rw [norm_adjust_sub_self_V2_BAUGD (C.slot 0) hz]
    exact mul_pos (lt_trans (mul_pos (mul_pos (by norm_num) hΞ) hsg) hv) hρ

theorem g₂_error_lt_of_augmentedPlane (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (p : W.Carrier) :
    ‖C.g₂ p - boundaryOriginalMap P M Bscale F p‖ < c 1 * Bscale.rho p := by
  have hN := C.numbers
  have hΞ1 := (hN.1 1).1
  have hsg1 := (hN.1 1).2.1
  have hv0 : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hc0s : c 0 ≤ 3 * Sg 1 / 10 := hN.2.2.2.2.2.1
  have hv1 : c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) < c 1 := hN.2.2.2.2.2.2.1
  have hρ := Bscale.rho_pos p
  have hc0 : 0 < c 0 := lt_trans (mul_pos (mul_pos (by norm_num) (hN.1 0).1) (hN.1 0).2.1) hv0
  have he1 := g₁_error_lt_of_augmentedPlane C hmap hcore p
  have hB := C.cutoff_bindings
  rw [← hmap] at he1 ⊢
  have hsplit : C.g₂ p - Φ.stageMap p =
      (Φ.adjust 1 (C.slot 1).map (C.g₁ p) - C.g₁ p) + (C.g₁ p - Φ.stageMap p) := by
    rw [g₂_apply_of_augmentedPlane]; abel
  rw [hsplit]
  by_cases hz : C.g₁ p ∈ tsupport (Φ.cutoff 1)
  · obtain ⟨q, rfl, hq⟩ := interior_of_cutoff_one C hmap hcore hz
    have hx : Φ.stageProj 1 (Φ.stageMap q.val) ∈ Φ.stageCloud 1 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP hsg1.le hq
    have hwx := norm_stageProj_sub_le (Φ := Φ) 1 (C.g₁ q.val) (Φ.stageMap q.val)
    have hz' : ‖Φ.stageProj 1 (C.g₁ q.val) - Φ.stageProj 1 (Φ.stageMap q.val)‖ <
        DP.stageRadius 1 (Sg 1) (Φ.stageProj 1 (Φ.stageMap q.val)) :=
      stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he1) hc0s hρ.le hr.1 (mul_pos hsg1 hρ).le
    have h := adjust_sub_le (C.slot 1) hx rfl hz' (hB.2.1.2.1 _)
    have h2 : Ξ 1 * DP.stageRadius 1 (Sg 1) (Φ.stageProj 1 (Φ.stageMap q.val)) ≤
        Ξ 1 * (5 / 3 * (Sg 1 * Bscale.rho q)) :=
      mul_le_mul_of_nonneg_left hr.2 hΞ1.le
    have hstep : ‖Φ.adjust 1 (C.slot 1).map (C.g₁ q.val) - C.g₁ q.val‖ ≤
        Ξ 1 * (5 / 3 * (Sg 1 * Bscale.rho q)) +
          ‖Φ.stageProj 1 (C.g₁ q.val) - Φ.stageProj 1 (Φ.stageMap q.val)‖ :=
      h.trans (add_le_add h2 le_rfl)
    calc _ ≤ ‖Φ.adjust 1 (C.slot 1).map (C.g₁ q.val) - C.g₁ q.val‖ +
          ‖C.g₁ q.val - Φ.stageMap q.val‖ := norm_add_le _ _
      _ < c 1 * Bscale.rho q := stage_value_error_lt_V2_BAUGD hΞ1.le hc0.le hρ hv1
        hstep hwx he1
  · rw [norm_adjust_sub_self_add_V2_BAUGD (C.slot 1) hz]
    have hle : c 0 ≤ c 1 :=
      (le_add_of_nonneg_right (add_nonneg
        (le_of_lt (mul_pos (mul_pos (by norm_num) hΞ1) hsg1))
        (mul_nonneg (add_nonneg zero_le_one hΞ1.le) hc0.le))).trans hv1.le
    exact he1.trans_le (mul_le_mul_of_nonneg_right hle hρ.le)

theorem E_error_lt (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (p : W.Carrier) :
    ‖C.E p - boundaryOriginalMap P M Bscale F p‖ < c 2 * Bscale.rho p := by
  have hN := C.numbers
  have hΞ2 := (hN.1 2).1
  have hsg2 := (hN.1 2).2.1
  have hv0 : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hv1 : c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) < c 1 := hN.2.2.2.2.2.2.1
  have hc1s : c 1 ≤ 3 * Sg 2 / 10 := hN.2.2.2.2.2.2.2.2.2.2.1
  have hv2 : c 1 + (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) < c 2 :=
    hN.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ := Bscale.rho_pos p
  have hc0 : 0 < c 0 := lt_trans (mul_pos (mul_pos (by norm_num) (hN.1 0).1) (hN.1 0).2.1) hv0
  have hc1 : 0 < c 1 :=
    (add_pos_of_pos_of_nonneg hc0 (le_of_lt (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (by norm_num) (hN.1 1).1) (hN.1 1).2.1)
      (mul_nonneg (add_nonneg zero_le_one (hN.1 1).1.le) hc0.le)))).trans hv1
  have he2 := g₂_error_lt_of_augmentedPlane C hmap hcore p
  have hB := C.cutoff_bindings
  rw [← hmap] at he2 ⊢
  have hsplit : C.E p - Φ.stageMap p =
      (Φ.adjust 2 (C.slot 2).map (C.g₂ p) - C.g₂ p) + (C.g₂ p - Φ.stageMap p) := by
    rw [e_apply_of_augmented_plane_model]; abel
  rw [hsplit]
  by_cases hz : C.g₂ p ∈ tsupport (Φ.cutoff 2)
  · obtain ⟨q, rfl, hq⟩ := interior_of_cutoff_two C hmap hcore hz
    have hx : Φ.stageProj 2 (Φ.stageMap q.val) ∈ Φ.stageCloud 2 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP hsg2.le hq
    have hwx := norm_stageProj_sub_le (Φ := Φ) 2 (C.g₂ q.val) (Φ.stageMap q.val)
    have hz' : ‖Φ.stageProj 2 (C.g₂ q.val) - Φ.stageProj 2 (Φ.stageMap q.val)‖ <
        DP.stageRadius 2 (Sg 2) (Φ.stageProj 2 (Φ.stageMap q.val)) :=
      stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he2) hc1s hρ.le hr.1 (mul_pos hsg2 hρ).le
    have h := adjust_sub_le (C.slot 2) hx rfl hz' (hB.2.2.2.1 _)
    have h2 : Ξ 2 * DP.stageRadius 2 (Sg 2) (Φ.stageProj 2 (Φ.stageMap q.val)) ≤
        Ξ 2 * (5 / 3 * (Sg 2 * Bscale.rho q)) :=
      mul_le_mul_of_nonneg_left hr.2 hΞ2.le
    have hstep : ‖Φ.adjust 2 (C.slot 2).map (C.g₂ q.val) - C.g₂ q.val‖ ≤
        Ξ 2 * (5 / 3 * (Sg 2 * Bscale.rho q)) +
          ‖Φ.stageProj 2 (C.g₂ q.val) - Φ.stageProj 2 (Φ.stageMap q.val)‖ :=
      h.trans (add_le_add h2 le_rfl)
    calc _ ≤ ‖Φ.adjust 2 (C.slot 2).map (C.g₂ q.val) - C.g₂ q.val‖ +
          ‖C.g₂ q.val - Φ.stageMap q.val‖ := norm_add_le _ _
      _ < c 2 * Bscale.rho q := stage_value_error_lt_V2_BAUGD hΞ2.le hc1.le hρ hv2
        hstep hwx he2
  · rw [norm_adjust_sub_self_add_V2_BAUGD (C.slot 2) hz]
    have hle : c 1 ≤ c 2 :=
      (le_add_of_nonneg_right (add_nonneg
        (le_of_lt (mul_pos (mul_pos (by norm_num) hΞ2) hsg2))
        (mul_nonneg (add_nonneg zero_le_one hΞ2.le) hc1.le))).trans hv2.le
    exact he2.trans_le (mul_le_mul_of_nonneg_right hle hρ.le)

theorem stage_adjust_0_contDiffAt_V2_BAUGD
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (p : W.Carrier) :
    ContDiffAt ℝ ∞ (Φ.adjust 0 (C.slot 0).map) (boundaryOriginalMap P M Bscale F p) := by
  have hN := C.numbers
  have hB := C.cutoff_bindings
  by_cases hz : boundaryOriginalMap P M Bscale F p ∈ tsupport (Φ.cutoff 0)
  · obtain ⟨q, rfl, hq⟩ := interior_of_cutoff_zero C hmap hcore hz
    have hx : Φ.stageProj 0 (Φ.stageMap q.val) ∈ Φ.stageCloud 0 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP (hN.1 0).2.1.le hq
    rw [← hmap]
    exact adjust_contDiffAt_of_stageProj_V2_BAUGD (C.slot 0) hx
      (lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 3 / 5)
        (mul_pos (hN.1 0).2.1 (Bscale.rho_pos q.val))) hr.1)
      hB.1.1.contDiffAt
  · exact adjust_contDiffAt_of_notMem 0 _ hz

theorem stage_adjust_1_contDiffAt_V2_BAUGD
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (p : W.Carrier) :
    ContDiffAt ℝ ∞ (Φ.adjust 1 (C.slot 1).map) (C.g₁ p) := by
  by_cases hz : C.g₁ p ∈ tsupport (Φ.cutoff 1)
  · obtain ⟨q, rfl, hq⟩ := interior_of_cutoff_one C hmap hcore hz
    have hN := C.numbers
    have hB := C.cutoff_bindings
    have hx : Φ.stageProj 1 (Φ.stageMap q.val) ∈ Φ.stageCloud 1 := ⟨q, hq, rfl⟩
    have hz' : ‖Φ.stageProj 1 (C.g₁ q.val) - Φ.stageProj 1 (Φ.stageMap q.val)‖ <
        DP.stageRadius 1 (Sg 1) (Φ.stageProj 1 (Φ.stageMap q.val)) := by
      have hsg1 := (hN.1 1).2.1
      have hr := stageRadius_bounds DP hsg1.le hq
      have hρ := Bscale.rho_pos q.val
      have hc0s : c 0 ≤ 3 * Sg 1 / 10 := hN.2.2.2.2.2.1
      have he1 := g₁_error_lt_of_augmentedPlane C hmap hcore q.val
      rw [← hmap] at he1
      have hwx := norm_stageProj_sub_le (Φ := Φ) 1 (C.g₁ q.val) (Φ.stageMap q.val)
      exact stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he1) hc0s hρ.le hr.1
        (mul_pos hsg1 hρ).le
    have hg₁ : C.g₁ q.val = Φ.adjust 0 (C.slot 0).map (Φ.stageMap q.val) := by
      rw [hmap]
      exact g₁_apply_of_augmentedPlane C q.val
    rw [hg₁] at hz' ⊢
    have hscale := (hB.2.1.2.2.2.2 q.val 1 ⟨zero_le_one, le_rfl⟩).1
    rw [sub_self, zero_smul, zero_add, one_smul] at hscale
    have hopen : IsOpen {z : BA | 0 < scaleMarker M Bscale F P z} :=
      isOpen_lt continuous_const (scaleMarker M Bscale F P).continuous
    exact adjust_contDiffAt (C.slot 1) hx rfl hz'
      (((hopen.contDiffOn_iff).mp (C.cutoff_bindings.2.1.1)) hscale)
  · exact adjust_contDiffAt_of_notMem 1 _ hz

theorem stage_adjust_2_contDiffAt_V2_BAUGD
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (p : W.Carrier) :
    ContDiffAt ℝ ∞ (Φ.adjust 2 (C.slot 2).map) (C.g₂ p) := by
  have hN := C.numbers
  have hB := C.cutoff_bindings
  by_cases hz : C.g₂ p ∈ tsupport (Φ.cutoff 2)
  · obtain ⟨q, rfl, hq⟩ := interior_of_cutoff_two C hmap hcore hz
    have hx : Φ.stageProj 2 (Φ.stageMap q.val) ∈ Φ.stageCloud 2 := ⟨q, hq, rfl⟩
    have hsg2 := (hN.1 2).2.1
    have hr := stageRadius_bounds DP hsg2.le hq
    have hρ := Bscale.rho_pos q.val
    have hc1s : c 1 ≤ 3 * Sg 2 / 10 := hN.2.2.2.2.2.2.2.2.2.2.1
    have he2 := g₂_error_lt_of_augmentedPlane C hmap hcore q.val
    rw [← hmap] at he2
    have hwx := norm_stageProj_sub_le (Φ := Φ) 2 (C.g₂ q.val) (Φ.stageMap q.val)
    have hz' : ‖Φ.stageProj 2 (C.g₂ q.val) - Φ.stageProj 2 (Φ.stageMap q.val)‖ <
        DP.stageRadius 2 (Sg 2) (Φ.stageProj 2 (Φ.stageMap q.val)) :=
      stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he2) hc1s hρ.le hr.1 (mul_pos hsg2 hρ).le
    exact adjust_contDiffAt (C.slot 2) hx rfl hz' hB.2.2.1.contDiffAt
  · exact adjust_contDiffAt_of_notMem 2 _ hz

theorem scale_pos (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2) (p : W.Carrier) :
    |C.scale p - Bscale.rho p| < c 0 * Bscale.rho p ∧ 0 < C.scale p := by
  have hN := C.numbers
  have hc512 : c 0 ≤ 1 / 512 := hN.2.2.1
  have he1 := g₁_error_lt_of_augmentedPlane C hmap hcore p
  have hρ := Bscale.rho_pos p
  have hd : C.scale p - Bscale.rho p =
      scaleMarker M Bscale F P (C.g₁ p - boundaryOriginalMap P M Bscale F p) := by
    rw [scale_eq_g₁ C h1 h2, map_sub, scaleMarker_boundaryOriginalMap]
  have habs : |C.scale p - Bscale.rho p| ≤ ‖C.g₁ p - boundaryOriginalMap P M Bscale F p‖ := by
    rw [hd]
    exact abs_blockMarkerCLM_le (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) _ _
  have h3 := habs.trans_lt he1
  refine ⟨h3, ?_⟩
  have h4 := (abs_lt.mp h3).1
  have h5 : c 0 * Bscale.rho p ≤ 1 / 512 * Bscale.rho p := mul_le_mul_of_nonneg_right hc512 hρ.le
  linarith only [h4, h5, hρ]

theorem input_error (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (st : Fin 3) (p : W.Carrier) :
    ‖C.stage st.castSucc p - boundaryOriginalMap P M Bscale F p‖ ≤
        ![0, c 0, c 1] st * Bscale.rho p ∧
      ![0, c 0, c 1] st ≤ 3 * Sg st / 10 := by
  have hN := C.numbers
  fin_cases st
  · refine ⟨?_, ?_⟩
    · change ‖boundaryOriginalMap P M Bscale F p - boundaryOriginalMap P M Bscale F p‖ ≤
        0 * Bscale.rho p
      simp
    · change (0 : ℝ) ≤ 3 * Sg 0 / 10
      have := (hN.1 0).2.1
      positivity
  · exact ⟨(g₁_error_lt_of_augmentedPlane C hmap hcore p).le, hN.2.2.2.2.2.1⟩
  · exact ⟨(g₂_error_lt_of_augmentedPlane C hmap hcore p).le, hN.2.2.2.2.2.2.2.2.2.2.1⟩

end BoundaryStageChain

end ChainErrors

/-! ### The scale of a chain with bounds -/

section WithBoundsScale

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

theorem scale_pos (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2) :
    ∀ p : W.Carrier, C.toChain.scale p = scaleMarker M Bscale F P (C.toChain.g₁ p) ∧
      |C.toChain.scale p - Bscale.rho p| < c 0 * Bscale.rho p ∧ 0 < C.toChain.scale p :=
  fun p => ⟨BoundaryStageChain.scale_eq_g₁ C.toChain h1 h2 p,
    BoundaryStageChain.scale_pos C.toChain hmap hcore h1 h2 p⟩

end BoundaryStageChainWithBounds

end WithBoundsScale

/-! ### Derivative of one stage -/

theorem deriv_step {Γ Sg eg : Fin 3 → ℝ} (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg)
    {st : Fin 3} {Kj : ℕ} {Ξs cws : ℝ}
    (σ : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 ≤ Ξs) (hsg : 0 < Sg st)
    (hψI : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1)
    (y : W.Carrier → BA) (p : W.Carrier)
    (hy : MDifferentiableAt W.model 𝓘(ℝ, BA) y p)
    (hloc : y p ∈ tsupport (Φ.cutoff st) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ Φ.stageCore st)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 3 * Sg st / 10)
    (hyv : ‖y p - Φ.stageMap p‖ ≤ E * Bscale.rho p)
    (hψd : DifferentiableAt ℝ (Φ.cutoff st) (y p)) {bcut : ℝ}
    (hbcut : 0 ≤ bcut)
    (hcut : ‖fderiv ℝ (Φ.cutoff st) (y p)‖ ≤ bcut / Bscale.rho p)
    {L : ℝ} (hL : 0 ≤ L)
    (hfirst : ∀ v : TangentSpace W.model p,
      ‖mvfderiv W.model Φ.stageMap p v‖ ≤ L * Real.sqrt (g.inner p v v))
    {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (hprior : ∀ v : TangentSpace W.model p,
      ‖mvfderiv W.model y p v - mvfderiv W.model Φ.stageMap p v‖ ≤
        H₀ * Real.sqrt (g.inner p v v))
    (heg : 0 ≤ eg st) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (Φ.adjust st σ.map ∘ y) p v -
        mvfderiv W.model Φ.stageMap p v‖ ≤
      ((5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * bcut * (L + H₀) + Ξs * (L + H₀) + eg st +
        2 * H₀) * Real.sqrt (g.inner p v v) := by
  by_cases hz : y p ∈ tsupport (Φ.cutoff st)
  · obtain ⟨q, hq, hcore⟩ := hloc hz
    subst hq
    exact deriv_step_core DP σ hΞ hsg hψI y q hcore hy hE0 hE hyv hψd hbcut hcut hL hfirst
      hH₀ hprior v
  · have hev : Φ.adjust st σ.map =ᶠ[𝓝 (y p)] id :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)
        fun z hz' => adjust_eq_of_notMem st _ hz'
    have hΨd : DifferentiableAt ℝ (Φ.adjust st σ.map) (y p) :=
      differentiableAt_id.congr_of_eventuallyEq hev
    have hf : fderiv ℝ (Φ.adjust st σ.map) (y p) = ContinuousLinearMap.id ℝ _ := by
      rw [hev.fderiv_eq, fderiv_id]
    have hc := mvfderiv_comp_apply_of_differentiableAt hy hΨd v
    have hc2 : fderiv ℝ (Φ.adjust st σ.map) (y p) (mvfderiv W.model y p v) =
        mvfderiv W.model y p v := by
      rw [hf]; rfl
    have ha : 0 ≤ 5 / 3 * Ξs * Sg st + (1 + Ξs) * E := by positivity
    have hbig : H₀ ≤ (5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * bcut * (L + H₀) + Ξs * (L + H₀) +
        eg st + 2 * H₀ := by
      have h1 := mul_nonneg (mul_nonneg ha hbcut) (add_nonneg hL hH₀)
      have h2 := mul_nonneg hΞ (add_nonneg hL hH₀)
      linarith only [h1, h2, heg, hH₀]
    have hstep : mvfderiv W.model (Φ.adjust st σ.map ∘ y) p v = mvfderiv W.model y p v :=
      hc.trans hc2
    have hnorm :
        ‖mvfderiv W.model (Φ.adjust st σ.map ∘ y) p v - mvfderiv W.model Φ.stageMap p v‖ =
        ‖mvfderiv W.model y p v - mvfderiv W.model Φ.stageMap p v‖ :=
      congrArg (fun u : BA => ‖u - mvfderiv W.model Φ.stageMap p v‖) hstep
    exact hnorm.trans_le
      ((hprior v).trans (mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg _)))

/-! ### The circle contributor of the scale marker -/

theorem circle_contributor_scale (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    {Γ Sg eg : Fin 3 → ℝ} (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (hΛ : 0 ≤ Λ)
    (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) (htr : boundaryTransportBall M Bscale β Δ V b)
    {Ξ₀ : ℝ} (hΞ : 0 < Ξ₀) (hsg : 0 < Sg 0) (hsgΞ : Sg 0 ≤ Ξ₀ / 10000)
    (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) (q : W.pieceInterior ⊤)
    (hqd : letI := inducedMetricSpace M.metric; dist q j.1 < 200 * Bscale.rho j.1)
    (hqη : ‖circleEta M Bscale F j.1 q‖ ≤ 13 / 2)
    {i : BA} (hi : i ∈ Φ.stageCloud 0)
    (hwin : (closedBall i (80 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0) i) ∩
      ball (Φ.stageProj 0 (Φ.stageMap q.val))
        (8 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0) (Φ.stageProj 0 (Φ.stageMap q.val)))).Nonempty) :
    |scaleMarker M Bscale F P i - Bscale.rho q.val| ≤ 80 / 3 * Λ * Bscale.rho q.val := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hΔ : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hq7 : q ∈ markerCore7 M Bscale F (.inl j) := ⟨hqd, hqη.trans (by norm_num)⟩
  have hjc : j.1 ∈ stageCentres M Bscale F 0 := (Set.Finite.mem_toFinset _).mp j.2
  have hqcore : q ∈ Φ.stageCore 0 :=
    hcore 0 (mem_actualSlots_stageCore_circle (P := P) hjc hqd (hqη.trans (by norm_num)))
  obtain ⟨qi, hqicore, hqi₀⟩ := hi
  have hqi : Φ.stageProj 0 (Φ.stageMap qi.val) = i := hqi₀
  have hζi := circle_cutoff_one_of_window hmap h0 DP hΞ hsg.le hsgΞ j q hq7
    ⟨qi, hqicore, hqi₀⟩ hwin qi hqi
  have hζq : BoundarySupplyCore.circleCutoffW j q.val = 1 :=
    BoundarySupplyCore.markerCutoffW_eq_one_of_core7 hΔ (.inl j) hq7
  have hζipos : 0 < BoundarySupplyCore.circleCutoffW j qi.val := by
    rw [hζi]
    exact zero_lt_one
  have hqid : dist qi j.1 < 200 * Bscale.rho j.1 :=
    BoundarySupplyCore.circle_dist_lt_of_cutoff_pos j qi hζipos
  have hci := BoundarySupplyCore.circle_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb htr j qi.val hζipos
  have hcq := BoundarySupplyCore.circle_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb htr j q.val
    (by rw [hζq]; norm_num)
  have hri := (stageRadius_bounds DP hsg.le hqicore).2
  rw [hqi] at hri
  have hrx := (stageRadius_bounds DP hsg.le hqcore).2
  have hd := dist_le_of_window hwin
  have hw := window_arith hΞ hsg.le hsgΞ hri hrx hci.2 hcq.2 (Bscale.rho_pos _).le
    (Bscale.rho_pos _).le
  have hd2 := hd.trans hw
  rw [← hqi, Slots.stageProj_zero h0, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, dist_eq_norm, hmap] at hd2
  have hclose := BoundarySupplyCore.circle_coord_close (P := P) j hζi hζq
  have hρj := Bscale.rho_pos j.1.val
  have hη : ‖BoundarySupplyCore.circleCoordW j qi.val -
      BoundarySupplyCore.circleCoordW j q.val‖ ≤ 1 / 50 :=
    contributor_cancel_radius_BAUGD _ _ hρj (hclose.trans hd2)
  have hηq : ‖BoundarySupplyCore.circleCoordW j q.val‖ ≤ 13 / 2 := by
    rw [← BoundarySupplyCore.circleEta_eq_circleCoordW]
    exact hqη
  have hηi : ‖BoundarySupplyCore.circleCoordW j qi.val‖ ≤ 8 :=
    contributor_norm_bound_BAUGD _ _ hη hηq
  have hdi := BoundarySupplyCore.circle_dist_lt_ten j qi hqid hηi
  have hdq := BoundarySupplyCore.circle_dist_lt_ten j q hqd (hηq.trans (by norm_num))
  have hρdiff := contributor_rho_pair_bound_BAUGD hΛ hΔ hV hβ1 hb j
    (fun x hx => (htr x hx).2) qi q hqid hqd
  have htri : dist qi q ≤ dist qi j.1 + dist q j.1 := by
    have ht := dist_triangle qi j.1 q
    rwa [dist_comm j.1 q] at ht
  have hℓ : scaleMarker M Bscale F P i = Bscale.rho qi.val := by
    rw [← hqi, Slots.stageProj_zero h0, ContinuousLinearMap.id_apply, hmap,
      scaleMarker_boundaryOriginalMap]
  rw [hℓ]
  exact contributor_scale_bound_BAUGD _ _ _ _ _ _ _ hΛ hcq.1 hρdiff htri hdi.le hdq.le

theorem scale_smv_zero (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    {Γ Sg eg : Fin 3 → ℝ} (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (hΛ : 0 ≤ Λ)
    (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) (htr : boundaryTransportBall M Bscale β Δ V b) {Kj : ℕ} {Ξ₀ cw₀ : ℝ}
    (σ : StageSlot DP.toAugmentedData 0 Kj Ξ₀ (Sg 0) cw₀) (hΞ : 0 < Ξ₀)
    (hsg : 0 < Sg 0) (hsgΞ : Sg 0 ≤ Ξ₀ / 10000) (hcw : 0 ≤ cw₀)
    (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) (q : W.pieceInterior ⊤)
    (hqd : letI := inducedMetricSpace M.metric; dist q j.1 < 200 * Bscale.rho j.1)
    (hqη : ‖circleEta M Bscale F j.1 q‖ ≤ 13 / 2) :
    DifferentiableAt ℝ σ.map (Φ.stageMap q.val) ∧
      |scaleMarker M Bscale F P (σ.map (Φ.stageMap q.val)) - Bscale.rho q.val| ≤
        80 / 3 * Λ * Bscale.rho q.val ∧
      ‖(scaleMarker M Bscale F P).comp (fderiv ℝ σ.map (Φ.stageMap q.val))‖ ≤
        800 / 9 * (cw₀ / Sg 0) * Λ := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hjc : j.1 ∈ stageCentres M Bscale F 0 := (Set.Finite.mem_toFinset _).mp j.2
  have hqcore : q ∈ Φ.stageCore 0 :=
    hcore 0 (mem_actualSlots_stageCore_circle (P := P) hjc hqd (hqη.trans (by norm_num)))
  have hx : Φ.stageProj 0 (Φ.stageMap q.val) ∈ Φ.stageCloud 0 := ⟨q, hqcore, rfl⟩
  have hr := (stageRadius_bounds DP hsg.le hqcore).1
  have hρ := Bscale.rho_pos q.val
  have hrpos : 0 < DP.stageRadius 0 (Sg 0) (Φ.stageProj 0 (Φ.stageMap q.val)) := by
    have : 0 < 3 / 5 * (Sg 0 * Bscale.rho q.val) := by positivity
    linarith
  have hball := mem_ball_self (x := Φ.stageProj 0 (Φ.stageMap q.val)) hrpos
  have hdiff := (σ.map_contDiffAt hx hball).differentiableAt (by simp)
  have e : Φ.stageProj 0 (Φ.stageMap q.val) = Φ.stageMap q.val := by
    rw [Slots.stageProj_zero h0, ContinuousLinearMap.id_apply]
  rw [e] at hdiff
  refine ⟨hdiff, ?_⟩
  cases σ with
  | inactive hc _ =>
    exfalso
    rw [hc] at hqcore
    exact hqcore
  | active O =>
    have hz : Φ.stageMap q.val ∈ ball (Φ.stageProj 0 (Φ.stageMap q.val))
        (DP.stageRadius 0 (Sg 0) (Φ.stageProj 0 (Φ.stageMap q.val))) := by
      rw [mem_ball]
      simpa only [e, dist_self] using hrpos
    have hsmv := O.scalar_mean_value_estimate_of_cloud hx (scaleMarker M Bscale F P)
      (fun i hi _ => DP.circle_spec.scale_zero rfl i hi) (Bscale.rho q.val)
      (80 / 3 * Λ * Bscale.rho q.val)
      (fun i hi hw => circle_contributor_scale hmap h0 hcore DP hΛ hΔ1 hΛΔ hV hβ1 hb htr hΞ
        hsg hsgΞ j q hqd hqη hi hw) _ hz
    exact ⟨hsmv.1, hsmv.2.trans (smv_const_le hcw hsg hΛ hρ hr)⟩

/-! ### Boundary markers along one adjustment step -/

section SlotMarkers

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}

namespace BoundaryStageSlot

theorem adjustment_marker_eq_one (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hθ : θ < 1 / 100) {st : Fin 3} {Ξs cws : ℝ}
    (sl : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 < Ξs) (hsg : 0 < Sg st) (hSgΞ : Sg st ≤ Ξs / 10000)
    (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) {i : Fin P.cusp.count}
    {p : W.Carrier} (hp : p ∈ P.toBoundaryCollar.safeBand i) (z : BA)
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - Φ.stageMap p‖ < 3 / 5 * (Sg st * Bscale.rho p))
    (hz1 : boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i z = 1) :
    boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i (Φ.adjust st sl.map z) = 1 := by
  cases sl with
  | inactive hcore henl =>
    have hid : Φ.adjust st (StageSlot.map (.inactive hcore henl :
        StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)) = id :=
      Φ.adjust_id st
    rw [hid]
    exact hz1
  | active O =>
    have hmap' : Φ.adjust st (StageSlot.map (.active O :
        StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)) =
        adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (O.ambient y))
          (Φ.cutoff st) := rfl
    rw [hmap']
    have hπ := Φ.starProjection_stageQ st
    have hloc' : z ∈ tsupport (Φ.cutoff st) →
        Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st := fun h => by
      obtain ⟨-, -, hx⟩ := hloc h
      exact hx
    have hrx : z ∈ tsupport (Φ.cutoff st) →
        3 / 5 * (Sg st * Bscale.rho p) ≤
            DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ∧
          DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ≤
            5 / 3 * (Sg st * Bscale.rho p) := fun h => by
      obtain ⟨q, hq, hx⟩ := hloc h
      have hc := BoundaryAugmentedPlaneModel.stageRadius_cmp (DP := DP) st hsg.le hx (q := q)
        (by rw [hq])
      rw [hq] at hc
      exact hc
    have hne : P.toBoundaryCollar.block i p ≠ 0 := fun h0 => by
      have h1 := P.toBoundaryCollar.block_eq_of_mem_safeBand i hp
      rw [h0] at h1
      exact zero_ne_one (congrArg Prod.snd h1)
    have hρp : Bscale.rho p < rd := BoundarySupplyCore.rho_lt_of_mem_tsupport_block hrd hprem
      hcusp (i := i) (subset_tsupport (P.toBoundaryCollar.block i)
        (Function.mem_support.mpr hne))
    have h := CloudManifold.adjustmentMap_step_estimates_of_radius_comparison
      (H := BA) O (Φ.stageQ st)
      (Φ.stageProj st) (fun v => DFunLike.congr_fun hπ v) (Φ.cutoff st) hψ
      (boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i)
      (Φ.orthogonal_stageQ_le_ker_marker st i)
      (Φ.stageMap p) z 1 hloc' hrx hz
      (fun h0 y hyI hwin => by
        obtain ⟨q, hq, hx⟩ := hloc h0
        have hpq : q.val ∈ P.toBoundaryCollar.safeBand i := by
          rw [hq]
          exact hp
        have hρq : Bscale.rho q < rd := by
          have e : Bscale.rho q = Bscale.rho p := by rw [hq]
          rw [e]
          exact hρp
        exact BoundaryAugmentedPlaneModel.contributor_marker_window (DP := DP) hmap hcusp
          hcircle hedge hslim hrow0 hrow1 hrow2 hΞ st hsg hSgΞ hθ hrd hrd4 hprem hΛ hΔ hΛΔ hpq
          hρq hx (by rw [hq]) (O.I_subset hyI) hwin)
    exact h.2 hz1

end BoundaryStageSlot

end SlotMarkers

/-! ### The kernel of the chain: errors and boundary isolation -/

section ChainKernel

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

theorem chain_error_and_isolation (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (i : Fin P.cusp.count) (p : W.Carrier) :
    ‖C.g₁ p - boundaryOriginalMap P M Bscale F p‖ < c 0 * Bscale.rho p ∧
      ‖C.g₂ p - boundaryOriginalMap P M Bscale F p‖ < c 1 * Bscale.rho p ∧
      ‖C.E p - boundaryOriginalMap P M Bscale F p‖ < c 2 * Bscale.rho p ∧
      (20 * rd < Bscale.rho p →
        boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i (C.g₁ p) = 0 ∧
        boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i (C.g₂ p) = 0 ∧
        boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i (C.E p) = 0) := by
  obtain ⟨hj, h0, -, -, -, hc01, h1, -, -, -, hc12, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -, -, hSΞ0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -, -, hSΞ1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -, -, hSΞ2, -⟩ := hj 2
  have hc0 := (c_pos_mono C).1
  have hψ0 := C.cutoff_bindings.1.2.1
  have hψ1 := C.cutoff_bindings.2.1.2.1
  have hψ2 := C.cutoff_bindings.2.2.2.1
  have hρ := Bscale.rho_pos p
  have hg1 : Φ.adjust 0 (C.slot 0).map (Φ.stageMap p) = C.g₁ p := by
    rw [hmap]
    rfl
  have hg2 : Φ.adjust 1 (C.slot 1).map (C.g₁ p) = C.g₂ p := rfl
  have hg3 : Φ.adjust 2 (C.slot 2).map (C.g₂ p) = C.E p := rfl
  have hg12 : C.g₂ p = Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) := by
    rw [hg1]
    rfl
  have hJ0' : 20 * rd < Bscale.rho p →
      boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i (Φ.stageMap p) = 0 := fun h => by
    rw [hmap]
    exact boundaryBlock_original_eq_zero hcusp hrd hprem i (p := p) (by linarith only [h, hrd])
  rw [← hmap]
  have hz0 : ‖Φ.stageMap p - Φ.stageMap p‖ < 3 / 5 * (Sg 0 * Bscale.rho p) := by
    rw [sub_self, norm_zero]; positivity
  have st0 := BoundaryStageSlot.adjustment_step (DP := DP) hmap hcusp (C.slot 0) hΞ0 hS0 hSΞ0
    hψ0 hrd hprem hΛ hΔ hΛΔ i p (Φ.stageMap p) (stagePre_zero C hcore p) hz0
  rw [hg1, sub_self, norm_zero, zero_add] at st0
  have he0 : ‖C.g₁ p - Φ.stageMap p‖ < c 0 * Bscale.rho p := by
    have h3 : 5 / 3 * Ξ 0 * Sg 0 * Bscale.rho p < c 0 * Bscale.rho p :=
      mul_lt_mul_of_pos_right h0 hρ
    have h4 : Ξ 0 * (5 / 3 * (Sg 0 * Bscale.rho p)) = 5 / 3 * Ξ 0 * Sg 0 * Bscale.rho p := by
      ring
    have st01 := st0.1
    linarith only [st01, h3, h4]
  have hz1 : ‖C.g₁ p - Φ.stageMap p‖ < 3 / 5 * (Sg 1 * Bscale.rho p) := by
    have h3 : c 0 * Bscale.rho p ≤ 3 * Sg 1 / 10 * Bscale.rho p :=
      mul_le_mul_of_nonneg_right hc01 hρ.le
    have h4 : 0 < Sg 1 * Bscale.rho p := mul_pos hS1 hρ
    linarith only [he0, h3, h4]
  have st1 := BoundaryStageSlot.adjustment_step (DP := DP) hmap hcusp (C.slot 1) hΞ1 hS1 hSΞ1
    hψ1 hrd hprem hΛ hΔ hΛΔ i p (C.g₁ p) (fun h => stagePre_one C hcore p h hg1.symm) hz1
  rw [hg2] at st1
  have he1 : ‖C.g₂ p - Φ.stageMap p‖ < c 1 * Bscale.rho p := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (C.g₂ p) (C.g₁ p) (Φ.stageMap p)
    have hΞc0 : 0 ≤ Ξ 1 * c 0 := mul_nonneg hΞ1.le hc0.le
    have hb : (2 * c 0 + 5 / 3 * Ξ 1 * Sg 1) * Bscale.rho p < c 1 * Bscale.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [h1, hΞc0]) hρ
    have h4 : Ξ 1 * (5 / 3 * (Sg 1 * Bscale.rho p)) = 5 / 3 * Ξ 1 * Sg 1 * Bscale.rho p := by
      ring
    have st11 := st1.1
    linarith only [htri, st11, he0, hb, h4]
  have hc1 : 0 < c 1 := lt_of_lt_of_le hc0 (c_pos_mono C).2.1
  have hz2 : ‖C.g₂ p - Φ.stageMap p‖ < 3 / 5 * (Sg 2 * Bscale.rho p) := by
    have h3 : c 1 * Bscale.rho p ≤ 3 * Sg 2 / 10 * Bscale.rho p :=
      mul_le_mul_of_nonneg_right hc12 hρ.le
    have h4 : 0 < Sg 2 * Bscale.rho p := mul_pos hS2 hρ
    linarith only [he1, h3, h4]
  have st2 := BoundaryStageSlot.adjustment_step (DP := DP) hmap hcusp (C.slot 2) hΞ2 hS2 hSΞ2
    hψ2 hrd hprem hΛ hΔ hΛΔ i p (C.g₂ p) (fun h => stagePre_two C hcore p h hg12) hz2
  rw [hg3] at st2
  have he2 : ‖C.E p - Φ.stageMap p‖ < c 2 * Bscale.rho p := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (C.E p) (C.g₂ p) (Φ.stageMap p)
    have hΞc1 : 0 ≤ Ξ 2 * c 1 := mul_nonneg hΞ2.le hc1.le
    have hb : (2 * c 1 + 5 / 3 * Ξ 2 * Sg 2) * Bscale.rho p < c 2 * Bscale.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [h2, hΞc1]) hρ
    have h4 : Ξ 2 * (5 / 3 * (Sg 2 * Bscale.rho p)) = 5 / 3 * Ξ 2 * Sg 2 * Bscale.rho p := by
      ring
    have st21 := st2.1
    linarith only [htri, st21, he1, hb, h4]
  refine ⟨he0, he1, he2, fun hρ20 => ?_⟩
  have hJ1 := st0.2 hρ20 (hJ0' hρ20)
  have hJ2 := st1.2 hρ20 hJ1
  exact ⟨hJ1, hJ2, st2.2 hρ20 hJ2⟩

theorem kernel (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    (∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier), 20 * rd < Bscale.rho p →
      augmentedBoundaryCoord i (C.stage k p) = (0, 0) ∧
        P.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.stage k p)).1 - (P.toBoundaryCollar.block i p).1| <
          20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i (C.stage k p)).2 - (P.toBoundaryCollar.block i p).2| <
          20 * c 2 * rd) ∧
    ∀ (i : Fin P.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (boundaryOriginalMap P M Bscale F p) (C.E p),
      |(augmentedBoundaryCoord i z).1 - (P.toBoundaryCollar.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i z).2 - (P.toBoundaryCollar.block i p).2| < 20 * c 2 * rd := by
  obtain ⟨hc0, hc01, hc12⟩ := c_pos_mono C
  have hc2 : 0 < c 2 := (hc0.trans_le hc01).trans_le hc12
  have hsteps := fun i p =>
    chain_error_and_isolation C hmap hcusp hcore hrd hprem hΛ hΔ hΛΔ i p
  have hblock : ∀ (i : Fin P.cusp.count) (p : W.Carrier),
      P.toBoundaryCollar.block i p =
        augmentedBoundaryCoord i (boundaryOriginalMap P M Bscale F p) := fun i p =>
    (BoundarySupplyCore.augmentedBoundaryCoord_boundaryOriginalMap p i).symm
  have cl1 : ∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier), 20 * rd < Bscale.rho p →
      augmentedBoundaryCoord i (C.stage k p) = (0, 0) ∧
        P.toBoundaryCollar.block i p = (0, 0) := by
    intro k i p hρ
    have hρ' : rd ≤ Bscale.rho p := by linarith only [hρ, hrd]
    have hb := BoundarySupplyCore.block_eq_zero_of_le_rho hcusp hrd hprem i hρ'
    have hJ0 := boundaryBlock_original_eq_zero (M := M) (F := F) hcusp hrd hprem i hρ'
    obtain ⟨hJ1, hJ2, hJ3⟩ := (hsteps i p).2.2.2 hρ
    refine ⟨?_, hb⟩
    fin_cases k
    · exact augmentedBoundaryCoord_eq_zero hJ0
    · exact augmentedBoundaryCoord_eq_zero hJ1
    · exact augmentedBoundaryCoord_eq_zero hJ2
    · exact augmentedBoundaryCoord_eq_zero hJ3
  have hdist : ∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier), Bscale.rho p ≤ 20 * rd →
      ‖C.stage k p - boundaryOriginalMap P M Bscale F p‖ < 20 * c 2 * rd := by
    intro k i p hρ
    have hρp := Bscale.rho_pos p
    have hm : c 2 * Bscale.rho p ≤ c 2 * (20 * rd) := mul_le_mul_of_nonneg_left hρ hc2.le
    obtain ⟨he0, he1, he2, -⟩ := hsteps i p
    have hm0 : c 0 * Bscale.rho p ≤ c 2 * Bscale.rho p :=
      mul_le_mul_of_nonneg_right (hc01.trans hc12) hρp.le
    have hm1 : c 1 * Bscale.rho p ≤ c 2 * Bscale.rho p := mul_le_mul_of_nonneg_right hc12 hρp.le
    have hpos : 0 < 20 * c 2 * rd := by positivity
    fin_cases k
    · change ‖boundaryOriginalMap P M Bscale F p - boundaryOriginalMap P M Bscale F p‖ <
        20 * c 2 * rd
      rw [sub_self, norm_zero]
      exact hpos
    · change ‖C.g₁ p - boundaryOriginalMap P M Bscale F p‖ < 20 * c 2 * rd
      linarith only [he0, hm0, hm]
    · change ‖C.g₂ p - boundaryOriginalMap P M Bscale F p‖ < 20 * c 2 * rd
      linarith only [he1, hm1, hm]
    · change ‖C.E p - boundaryOriginalMap P M Bscale F p‖ < 20 * c 2 * rd
      linarith only [he2, hm]
  have cl2 : ∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.stage k p)).1 - (P.toBoundaryCollar.block i p).1| <
          20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i (C.stage k p)).2 - (P.toBoundaryCollar.block i p).2| <
          20 * c 2 * rd := by
    intro k i p
    have hpos : 0 < 20 * c 2 * rd := by positivity
    by_cases hρ : 20 * rd < Bscale.rho p
    · obtain ⟨h1', h2'⟩ := cl1 k i p hρ
      rw [h1', h2']
      simp only [sub_self, abs_zero]
      exact ⟨hpos, hpos⟩
    · have hd := hdist k i p (not_lt.mp hρ)
      rw [hblock]
      exact ⟨(abs_augmentedBoundaryCoord_fst_sub_le _ _ i).trans_lt hd,
        (abs_augmentedBoundaryCoord_snd_sub_le _ _ i).trans_lt hd⟩
  refine ⟨cl1, cl2, fun i p z hz => ?_⟩
  obtain ⟨a, bb, ha, hbb, hab, rfl⟩ := hz
  have h3 := cl2 3 i p
  change |(augmentedBoundaryCoord i (C.E p)).1 - (P.toBoundaryCollar.block i p).1| <
      20 * c 2 * rd ∧
    |(augmentedBoundaryCoord i (C.E p)).2 - (P.toBoundaryCollar.block i p).2| <
      20 * c 2 * rd at h3
  rw [hblock] at h3 ⊢
  have key : ∀ L : BA →L[ℝ] ℝ,
      L (a • boundaryOriginalMap P M Bscale F p + bb • C.E p) -
          L (boundaryOriginalMap P M Bscale F p) =
        bb * (L (C.E p) - L (boundaryOriginalMap P M Bscale F p)) := by
    intro L
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show a = 1 - bb by linarith only [hab]]
    ring
  have hU := key (chainBoundaryUContinuousLinearMap i)
  have hV := key (blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i))
  have hb1 : bb ≤ 1 := by linarith only [ha, hab]
  refine ⟨?_, ?_⟩
  · change |chainBoundaryUContinuousLinearMap i
        (a • boundaryOriginalMap P M Bscale F p + bb • C.E p) -
      chainBoundaryUContinuousLinearMap i (boundaryOriginalMap P M Bscale F p)| < 20 * c 2 * rd
    rw [hU, abs_mul, abs_of_nonneg hbb]
    have h31 : |chainBoundaryUContinuousLinearMap i (C.E p) -
        chainBoundaryUContinuousLinearMap i (boundaryOriginalMap P M Bscale F p)| <
          20 * c 2 * rd := h3.1
    calc bb * |chainBoundaryUContinuousLinearMap i (C.E p) -
          chainBoundaryUContinuousLinearMap i (boundaryOriginalMap P M Bscale F p)| ≤
          1 * |chainBoundaryUContinuousLinearMap i (C.E p) -
            chainBoundaryUContinuousLinearMap i (boundaryOriginalMap P M Bscale F p)| :=
          mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
      _ < 20 * c 2 * rd := by rw [one_mul]; exact h31
  · change |blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i)
        (a • boundaryOriginalMap P M Bscale F p + bb • C.E p) -
      blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i)
        (boundaryOriginalMap P M Bscale F p)| < 20 * c 2 * rd
    rw [hV, abs_mul, abs_of_nonneg hbb]
    have h32 : |blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i) (C.E p) -
        blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i)
          (boundaryOriginalMap P M Bscale F p)| < 20 * c 2 * rd := h3.2
    calc bb * |blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i) (C.E p) -
          blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i)
            (boundaryOriginalMap P M Bscale F p)| ≤
          1 * |blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i) (C.E p) -
            blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i)
              (boundaryOriginalMap P M Bscale F p)| :=
          mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
      _ < 20 * c 2 * rd := by rw [one_mul]; exact h32

theorem augmentedBoundaryCoord_stage_snd_eq_one_on_safeBand
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (hθ : θ < 1 / 100) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ (k : Fin 4) (i : Fin P.cusp.count),
      ∀ p ∈ P.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.stage k p)).2 = 1 := by
  intro k i p hp
  obtain ⟨hj, -, -, -, -, hc01, -, -, -, -, hc12, -, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -, -, hSΞ0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -, -, hSΞ1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -, -, hSΞ2, -⟩ := hj 2
  have hψ0 := C.cutoff_bindings.1.2.1
  have hψ1 := C.cutoff_bindings.2.1.2.1
  have hψ2 := C.cutoff_bindings.2.2.2.1
  have hρ := Bscale.rho_pos p
  obtain ⟨he0, he1, -, -⟩ := chain_error_and_isolation C hmap hcusp hcore hrd hprem hΛ hΔ hΛΔ i p
  rw [← hmap] at he0 he1
  have hg1 : Φ.adjust 0 (C.slot 0).map (Φ.stageMap p) = C.g₁ p := by
    rw [hmap]
    rfl
  have hg12 : C.g₂ p = Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) := by
    rw [hg1]
    rfl
  have hz0 : ‖Φ.stageMap p - Φ.stageMap p‖ < 3 / 5 * (Sg 0 * Bscale.rho p) := by
    rw [sub_self, norm_zero]; positivity
  have hz1 : ‖C.g₁ p - Φ.stageMap p‖ < 3 / 5 * (Sg 1 * Bscale.rho p) := by
    have h3 : c 0 * Bscale.rho p ≤ 3 * Sg 1 / 10 * Bscale.rho p :=
      mul_le_mul_of_nonneg_right hc01 hρ.le
    have h4 : 0 < Sg 1 * Bscale.rho p := mul_pos hS1 hρ
    linarith only [he0, h3, h4]
  have hz2 : ‖C.g₂ p - Φ.stageMap p‖ < 3 / 5 * (Sg 2 * Bscale.rho p) := by
    have h3 : c 1 * Bscale.rho p ≤ 3 * Sg 2 / 10 * Bscale.rho p :=
      mul_le_mul_of_nonneg_right hc12 hρ.le
    have h4 : 0 < Sg 2 * Bscale.rho p := mul_pos hS2 hρ
    linarith only [he1, h3, h4]
  have hv0' : boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i
      (boundaryOriginalMap P M Bscale F p) = 1 := by
    change (boundaryOriginalMap P M Bscale F p (Sum.inr i)).snd = 1
    rw [boundaryOriginalMap_boundary_block, planeBlockEmbed_snd,
      P.toBoundaryCollar.block_eq_of_mem_safeBand i hp]
  have hv0 : boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i (Φ.stageMap p) = 1 := by
    rw [hmap]
    exact hv0'
  have hv1 : boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i (C.g₁ p) = 1 := by
    have h := BoundaryStageSlot.adjustment_marker_eq_one (DP := DP) hmap hcusp hcircle hedge
      hslim hrow0 hrow1 hrow2 hθ (C.slot 0) hΞ0 hS0 hSΞ0 hψ0 hrd hrd4 hprem hΛ hΔ hΛΔ hp
      (Φ.stageMap p) (stagePre_zero C hcore p) hz0 hv0
    rwa [hg1] at h
  have hv2 : boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i (C.g₂ p) = 1 :=
    BoundaryStageSlot.adjustment_marker_eq_one (DP := DP) hmap hcusp hcircle hedge
      hslim hrow0 hrow1 hrow2 hθ (C.slot 1) hΞ1 hS1 hSΞ1 hψ1 hrd hrd4 hprem hΛ hΔ hΛΔ hp
      (C.g₁ p) (fun h => stagePre_one C hcore p h hg1.symm) hz1 hv1
  have hv3 : boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i (C.E p) = 1 :=
    BoundaryStageSlot.adjustment_marker_eq_one (DP := DP) hmap hcusp hcircle hedge
      hslim hrow0 hrow1 hrow2 hθ (C.slot 2) hΞ2 hS2 hSΞ2 hψ2 hrd hrd4 hprem hΛ hΔ hΛΔ hp
      (C.g₂ p) (fun h => stagePre_two C hcore p h hg12) hz2 hv2
  fin_cases k
  · exact hv0'
  · exact hv1
  · exact hv2
  · exact hv3

end BoundaryStageChain

end ChainKernel

/-! ### Zero blocks along the chain -/

section ChainZeroBlocks

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

theorem chain_values (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (p : W.Carrier) :
    ‖C.g₁ p - boundaryOriginalMap P M Bscale F p‖ < c 0 * Bscale.rho p ∧
      ‖C.g₂ p - boundaryOriginalMap P M Bscale F p‖ < c 1 * Bscale.rho p ∧
      ‖C.E p - boundaryOriginalMap P M Bscale F p‖ < c 2 * Bscale.rho p ∧
      ‖C.g₁ p - boundaryOriginalMap P M Bscale F p‖ < 3 / 5 * (Sg 1 * Bscale.rho p) ∧
      ‖C.g₂ p - boundaryOriginalMap P M Bscale F p‖ < 3 / 5 * (Sg 2 * Bscale.rho p) := by
  obtain ⟨hj, h0, -, -, -, hc01, h1, -, -, -, hc12, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -⟩ := hj 2
  have hc0 := (c_pos_mono C).1
  have hψ0 := C.cutoff_bindings.1.2.1
  have hψ1 := C.cutoff_bindings.2.1.2.1
  have hψ2 := C.cutoff_bindings.2.2.2.1
  have hρ := Bscale.rho_pos p
  have hg1 : Φ.adjust 0 (C.slot 0).map (Φ.stageMap p) = C.g₁ p := by
    rw [hmap]
    rfl
  have hg2 : Φ.adjust 1 (C.slot 1).map (C.g₁ p) = C.g₂ p := rfl
  have hg3 : Φ.adjust 2 (C.slot 2).map (C.g₂ p) = C.E p := rfl
  have hg12 : C.g₂ p = Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) := by
    rw [hg1]
    rfl
  rw [← hmap]
  have hz0 : ‖Φ.stageMap p - Φ.stageMap p‖ < 3 / 5 * (Sg 0 * Bscale.rho p) := by
    rw [sub_self, norm_zero]; positivity
  have st0 := BoundaryStageSlot.stage_value (DP := DP) (C.slot 0) hΞ0 hS0 hψ0 p (Φ.stageMap p)
    (stagePre_zero C hcore p) hz0
  rw [hg1, sub_self, norm_zero, zero_add] at st0
  have he0 : ‖C.g₁ p - Φ.stageMap p‖ < c 0 * Bscale.rho p := by
    have h3 : 5 / 3 * Ξ 0 * Sg 0 * Bscale.rho p < c 0 * Bscale.rho p :=
      mul_lt_mul_of_pos_right h0 hρ
    have h4 : Ξ 0 * (5 / 3 * (Sg 0 * Bscale.rho p)) = 5 / 3 * Ξ 0 * Sg 0 * Bscale.rho p := by
      ring
    linarith only [st0, h3, h4]
  have hz1 : ‖C.g₁ p - Φ.stageMap p‖ < 3 / 5 * (Sg 1 * Bscale.rho p) := by
    have h3 : c 0 * Bscale.rho p ≤ 3 * Sg 1 / 10 * Bscale.rho p :=
      mul_le_mul_of_nonneg_right hc01 hρ.le
    have h4 : 0 < Sg 1 * Bscale.rho p := mul_pos hS1 hρ
    linarith only [he0, h3, h4]
  have st1 := BoundaryStageSlot.stage_value (DP := DP) (C.slot 1) hΞ1 hS1 hψ1 p (C.g₁ p)
    (fun h => stagePre_one C hcore p h hg1.symm) hz1
  rw [hg2] at st1
  have he1 : ‖C.g₂ p - Φ.stageMap p‖ < c 1 * Bscale.rho p := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (C.g₂ p) (C.g₁ p) (Φ.stageMap p)
    have hΞc0 : 0 ≤ Ξ 1 * c 0 := mul_nonneg hΞ1.le hc0.le
    have hb : (2 * c 0 + 5 / 3 * Ξ 1 * Sg 1) * Bscale.rho p < c 1 * Bscale.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [h1, hΞc0]) hρ
    have h4 : Ξ 1 * (5 / 3 * (Sg 1 * Bscale.rho p)) = 5 / 3 * Ξ 1 * Sg 1 * Bscale.rho p := by
      ring
    linarith only [htri, st1, he0, hb, h4]
  have hc1 : 0 < c 1 := lt_of_lt_of_le hc0 (c_pos_mono C).2.1
  have hz2 : ‖C.g₂ p - Φ.stageMap p‖ < 3 / 5 * (Sg 2 * Bscale.rho p) := by
    have h3 : c 1 * Bscale.rho p ≤ 3 * Sg 2 / 10 * Bscale.rho p :=
      mul_le_mul_of_nonneg_right hc12 hρ.le
    have h4 : 0 < Sg 2 * Bscale.rho p := mul_pos hS2 hρ
    linarith only [he1, h3, h4]
  have st2 := BoundaryStageSlot.stage_value (DP := DP) (C.slot 2) hΞ2 hS2 hψ2 p (C.g₂ p)
    (fun h => stagePre_two C hcore p h hg12) hz2
  rw [hg3] at st2
  have he2 : ‖C.E p - Φ.stageMap p‖ < c 2 * Bscale.rho p := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (C.E p) (C.g₂ p) (Φ.stageMap p)
    have hΞc1 : 0 ≤ Ξ 2 * c 1 := mul_nonneg hΞ2.le hc1.le
    have hb : (2 * c 1 + 5 / 3 * Ξ 2 * Sg 2) * Bscale.rho p < c 2 * Bscale.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [h2, hΞc1]) hρ
    have h4 : Ξ 2 * (5 / 3 * (Sg 2 * Bscale.rho p)) = 5 / 3 * Ξ 2 * Sg 2 * Bscale.rho p := by
      ring
    linarith only [htri, st2, he1, hb, h4]
  exact ⟨he0, he1, he2, hz1, hz2⟩

theorem zeroBlock_eq_zero_on_chain (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (hT : 0 < T) (he : e < 1 / 40)
    {p : W.Carrier} (hρ : 200 * zeroRadius M Bscale F k / T < Bscale.rho p) :
    zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
        (boundaryOriginalMap P M Bscale F p) = 0 ∧
      zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.g₁ p) = 0 ∧
      zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.g₂ p) = 0 ∧
      zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.E p) = 0 := by
  obtain ⟨hj, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -, -, hSΞ0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -, -, hSΞ1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -, -, hSΞ2, -⟩ := hj 2
  have hψ0 := C.cutoff_bindings.1.2.1
  have hψ1 := C.cutoff_bindings.2.1.2.1
  have hψ2 := C.cutoff_bindings.2.2.2.1
  have hR : 0 < zeroRadius M Bscale F k := by
    let _ := inducedMetricSpace M.metric
    let _ := M.complete
    let _ := F.instMetricN
    let _ := F.instChartedN
    let _ := F.instMetricC
    exact (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have h20 : 20 * zeroRadius M Bscale F k / T < Bscale.rho p := by
    have : 20 * zeroRadius M Bscale F k / T ≤ 200 * zeroRadius M Bscale F k / T :=
      div_le_div_of_nonneg_right (by linarith only [hR]) hT.le
    linarith only [this, hρ]
  have h0 := BoundarySupply.zeroBlock_original_eq_zero (P := P) hT he k h20
  have hg1 : Φ.adjust 0 (C.slot 0).map (Φ.stageMap p) = C.g₁ p := by
    rw [hmap]
    rfl
  have hg12 : C.g₂ p = Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) := by
    rw [hg1]
    rfl
  obtain ⟨-, -, -, hz1, hz2⟩ := chain_values C hmap hcore p
  rw [← hmap] at hz1 hz2
  have h0' : zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (Φ.stageMap p) = 0 := by
    rw [hmap]
    exact h0
  have hz0 : ‖Φ.stageMap p - Φ.stageMap p‖ < 3 / 5 * (Sg 0 * Bscale.rho p) := by
    rw [sub_self, norm_zero]
    have := Bscale.rho_pos p
    positivity
  have h1 : zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.g₁ p) = 0 := by
    have h := BoundaryStageSlot.stage_zero_step (DP := DP) (C.slot 0) hΞ0 hS0 hSΞ0 hψ0 k (hzt 0)
      p (Φ.stageMap p) (stagePre_zero C hcore p) hz0 hρ h0'
    rwa [hg1] at h
  have h2 : zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.g₂ p) = 0 :=
    BoundaryStageSlot.stage_zero_step (DP := DP) (C.slot 1) hΞ1 hS1 hSΞ1 hψ1 k (hzt 1) p (C.g₁ p)
      (fun h => stagePre_one C hcore p h hg1.symm) hz1 hρ h1
  have h3 : zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.E p) = 0 :=
    BoundaryStageSlot.stage_zero_step (DP := DP) (C.slot 2) hΞ2 hS2 hSΞ2 hψ2 k (hzt 2) p (C.g₂ p)
      (fun h => stagePre_two C hcore p h hg12) hz2 hρ h2
  exact ⟨h0, h1, h2, h3⟩

theorem zeroBlock_error_lt_on_chain (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (hT : 0 < T) (he : e < 1 / 40) (p : W.Carrier) :
    (∀ j : Fin 4, ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
        (C.stage j p - boundaryOriginalMap P M Bscale F p)‖ <
      200 * c 2 / T * zeroRadius M Bscale F k) ∧
    ∀ z ∈ segment ℝ (boundaryOriginalMap P M Bscale F p) (C.E p),
      ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
          (z - boundaryOriginalMap P M Bscale F p)‖ <
        200 * c 2 / T * zeroRadius M Bscale F k := by
  obtain ⟨hc0, hc01, hc12⟩ := c_pos_mono C
  have hc2 : 0 < c 2 := by linarith only [hc0, hc01, hc12]
  have hR : 0 < zeroRadius M Bscale F k := by
    let _ := inducedMetricSpace M.metric
    let _ := M.complete
    let _ := F.instMetricN
    let _ := F.instChartedN
    let _ := F.instMetricC
    exact (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hδ : 0 < 200 * c 2 / T * zeroRadius M Bscale F k := by positivity
  have hρp := Bscale.rho_pos p
  have hstage : ∀ j : Fin 4, ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
      (C.stage j p - boundaryOriginalMap P M Bscale F p)‖ <
      200 * c 2 / T * zeroRadius M Bscale F k := by
    intro j
    by_cases hρ : 200 * zeroRadius M Bscale F k / T < Bscale.rho p
    · obtain ⟨h0, h1, h2, h3⟩ := zeroBlock_eq_zero_on_chain C hmap hcore k hzt hT he hρ
      have hk : zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.stage j p) = 0 := by
        fin_cases j
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      rw [map_sub, hk, h0, sub_zero, norm_zero]
      exact hδ
    · have hle : Bscale.rho p ≤ 200 * zeroRadius M Bscale F k / T := not_lt.mp hρ
      have hm : c 2 * Bscale.rho p ≤ 200 * c 2 / T * zeroRadius M Bscale F k := by
        have := mul_le_mul_of_nonneg_left hle hc2.le
        have e1 : c 2 * (200 * zeroRadius M Bscale F k / T) =
            200 * c 2 / T * zeroRadius M Bscale F k := by
          ring
        linarith only [this, e1]
      obtain ⟨he0, he1, he2, -, -⟩ := chain_values C hmap hcore p
      have hm0 : c 0 * Bscale.rho p ≤ c 2 * Bscale.rho p :=
        mul_le_mul_of_nonneg_right (hc01.trans hc12) hρp.le
      have hm1 : c 1 * Bscale.rho p ≤ c 2 * Bscale.rho p :=
        mul_le_mul_of_nonneg_right hc12 hρp.le
      have hd : ‖C.stage j p - boundaryOriginalMap P M Bscale F p‖ <
          200 * c 2 / T * zeroRadius M Bscale F k := by
        fin_cases j
        · change ‖boundaryOriginalMap P M Bscale F p - boundaryOriginalMap P M Bscale F p‖ <
            200 * c 2 / T * zeroRadius M Bscale F k
          rw [sub_self, norm_zero]
          exact hδ
        · change ‖C.g₁ p - boundaryOriginalMap P M Bscale F p‖ <
            200 * c 2 / T * zeroRadius M Bscale F k
          linarith only [he0, hm0, hm]
        · change ‖C.g₂ p - boundaryOriginalMap P M Bscale F p‖ <
            200 * c 2 / T * zeroRadius M Bscale F k
          linarith only [he1, hm1, hm]
        · change ‖C.E p - boundaryOriginalMap P M Bscale F p‖ <
            200 * c 2 / T * zeroRadius M Bscale F k
          linarith only [he2, hm]
      have hn := PiLp.norm_apply_le (C.stage j p - boundaryOriginalMap P M Bscale F p)
        (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))
      exact lt_of_le_of_lt hn hd
  refine ⟨hstage, fun z hz => ?_⟩
  obtain ⟨a, bb, ha, hbb, hab, rfl⟩ := hz
  have h3 := hstage 3
  change ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
      (C.E p - boundaryOriginalMap P M Bscale F p)‖ <
    200 * c 2 / T * zeroRadius M Bscale F k at h3
  have hseg : a • boundaryOriginalMap P M Bscale F p + bb • C.E p -
      boundaryOriginalMap P M Bscale F p =
      bb • (C.E p - boundaryOriginalMap P M Bscale F p) := by
    rw [show a = 1 - bb by linarith, sub_smul, one_smul, smul_sub]
    abel
  rw [hseg, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hbb]
  have hb1 : bb ≤ 1 := by linarith
  calc bb * ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
        (C.E p - boundaryOriginalMap P M Bscale F p)‖ ≤
        1 * ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
          (C.E p - boundaryOriginalMap P M Bscale F p)‖ :=
        mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
    _ < 200 * c 2 / T * zeroRadius M Bscale F k := by rw [one_mul]; exact h3

end BoundaryStageChain

end ChainZeroBlocks

/-! ### Chains over the actual slots -/

theorem BoundaryStageChain.actualSlots {Γ Sg eg : Fin 3 → ℝ}
    {DP : AugmentedPlaneModel P M Bscale F (BoundaryStage.actualSlots P M Bscale F) Γ Sg eg}
    {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r) {rd : ℝ}
    (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    (∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier), 20 * rd < Bscale.rho p →
      augmentedBoundaryCoord i (C.stage k p) = (0, 0) ∧
        P.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.stage k p)).1 - (P.toBoundaryCollar.block i p).1| <
          20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i (C.stage k p)).2 - (P.toBoundaryCollar.block i p).2| <
          20 * c 2 * rd) ∧
    ∀ (i : Fin P.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (boundaryOriginalMap P M Bscale F p) (C.E p),
      |(augmentedBoundaryCoord i z).1 - (P.toBoundaryCollar.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i z).2 - (P.toBoundaryCollar.block i p).2| < 20 * c 2 * rd :=
  BoundaryStageChain.kernel C rfl hcusp (fun _ _ hx => hx) hrd hprem hΛ hΔ hΛΔ

theorem BoundaryStageChain.boundary_marker_eq_one {Γ Sg eg : Fin 3 → ℝ}
    {DP : AugmentedPlaneModel P M Bscale F (BoundaryStage.actualSlots P M Bscale F) Γ Sg eg}
    {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ (k : Fin 4) (i : Fin P.cusp.count),
      ∀ p ∈ P.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.stage k p)).2 = 1 :=
  BoundaryStageChain.augmentedBoundaryCoord_stage_snd_eq_one_on_safeBand C rfl hcusp hcircle
    hedge hslim hrow0 hrow1 hrow2 (fun _ _ hx => hx) hθ hrd hrd4 hprem hΛ hΔ hΛΔ

/-! ### Rows of a buffered decomposition from its exits -/

theorem boundary_rows_of_decomposition74b_of_exits {D : AugmentedData P M Bscale F Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) (dec : BoundaryDecompositionSourceBufferedFive C)
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec)
    (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    ∃ Et : BoundaryTori W P.cusp.count,
      (∀ i, range (Et.torusMap i) = P.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C dec Et Rw :=
  boundary_rows_of_decomposition74b_of_assembler
    (fun _ Ag Dc H => rows_of_smooth_stage_geometry74 Ag Dc H) C dec geom X

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

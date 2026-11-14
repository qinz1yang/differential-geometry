module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedModelTable
public import DifferentialGeometry.Geometry.Fibration.StageTargets

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem norm_starProjection_adjust_sub_le (Q Q' : Submodule ℝ H) (a : H → H) {x w : H}
    (hw : w ∈ Q) {E : ℝ} (ha : ‖a w - (x + Q'.starProjection (w - x))‖ ≤ E) :
    ‖Q.starProjection (a w) - w‖ ≤ E + ‖w - x‖ := by
  have h1 : Q.starProjection (a w) - w = Q.starProjection (a w - w) := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hw]
  have h2 : ‖x + Q'.starProjection (w - x) - w‖ ≤ ‖w - x‖ := by
    have hs := Q'.starProjection_add_starProjection_orthogonal (w - x)
    have h3 : x + Q'.starProjection (w - x) - w = -(Q'ᗮ.starProjection (w - x)) := by
      rw [eq_neg_iff_add_eq_zero]
      calc x + Q'.starProjection (w - x) - w + Q'ᗮ.starProjection (w - x)
          = x - w + (Q'.starProjection (w - x) + Q'ᗮ.starProjection (w - x)) := by abel
        _ = 0 := by rw [hs]; abel
    rw [h3, norm_neg]
    exact Q'ᗮ.norm_starProjection_apply_le _
  calc ‖Q.starProjection (a w) - w‖ = ‖Q.starProjection (a w - w)‖ := by rw [h1]
    _ ≤ ‖a w - w‖ := Q.norm_starProjection_apply_le _
    _ = ‖(a w - (x + Q'.starProjection (w - x))) +
          (x + Q'.starProjection (w - x) - w)‖ := by congr 1; abel
    _ ≤ E + ‖w - x‖ := (norm_add_le _ _).trans (add_le_add ha h2)

theorem norm_adjustmentMap_sub_le_of_affine (Q P' : Submodule ℝ H) (a : H → H) (ψ : H → ℝ)
    {x z w : H} (hw : Q.starProjection z = w) (hψ : ψ z ∈ Icc (0 : ℝ) 1) {E : ℝ}
    (ha : ‖a w - (x + P'.starProjection (w - x))‖ ≤ E) :
    ‖adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z - z‖ ≤ E + ‖w - x‖ := by
  subst hw
  exact (norm_adjustmentMap_sub_le Q a ψ z hψ).trans
    (norm_starProjection_adjust_sub_le Q P' a (Q.starProjection_apply_mem z) ha)

end Generic

theorem stageQ_starProjection (st : Fin 3) :
    (Φ.stageQ st).starProjection = Φ.stageProj st :=
  blockRestrict_eq_starProjection _

theorem norm_stageProj_sub_le (st : Fin 3)
    (z z' : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)) :
    ‖Φ.stageProj st z - Φ.stageProj st z'‖ ≤ ‖z - z'‖ := by
  rw [← map_sub, ← stageQ_starProjection]
  exact Submodule.norm_starProjection_apply_le _ _

theorem stageSel_spec (D : AugmentedData P M Bscale F Φ) (st : Fin 3) :
    ∀ x ∈ Φ.stageCloudEnlarged st,
      Φ.stageProj st (Φ.stageMap (D.stageSel st x).val) = x := by
  fin_cases st
  · exact D.circle.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 0 (Φ.stageMap q.val))
      fun x => D.circle.rpre_spec x
  · exact D.edge.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 1 (Φ.stageMap q.val))
      fun x => D.edge.rpre_spec x
  · exact D.slim.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 2 (Φ.stageMap q.val))
      fun x => D.slim.rpre_spec x

variable {Γ Sg eg : Fin 3 → ℝ}

theorem stageRadius_bounds (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) {st : Fin 3} {sg : ℝ}
    (hsg : 0 ≤ sg) {q : W.pieceInterior ⊤} (hq : q ∈ Φ.stageCore st) :
    3 / 5 * (sg * Bscale.rho q) ≤
        DP.stageRadius st sg (Φ.stageProj st (Φ.stageMap q.val)) ∧
      DP.stageRadius st sg (Φ.stageProj st (Φ.stageMap q.val)) ≤
        5 / 3 * (sg * Bscale.rho q) := by
  have hx : Φ.stageProj st (Φ.stageMap q.val) ∈ Φ.stageCloudEnlarged st :=
    ⟨q, DP.cloud_subset st hq, rfl⟩
  have hsel := stageSel_spec DP.toAugmentedData st _ hx
  have h1 := DP.preimage_comparable st _ hx q _ rfl hsel
  have h2 := DP.preimage_comparable st _ hx _ q hsel rfl
  change 3 / 5 * (sg * Bscale.rho q) ≤ sg * Bscale.rho (DP.stageSel st _) ∧
    sg * Bscale.rho (DP.stageSel st _) ≤ 5 / 3 * (sg * Bscale.rho q)
  constructor
  · calc 3 / 5 * (sg * Bscale.rho q) = (3 / 5 * sg) * Bscale.rho q := by ring
      _ ≤ (3 / 5 * sg) * (5 / 3 * Bscale.rho (DP.stageSel st _)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hsg)
      _ = sg * Bscale.rho (DP.stageSel st _) := by ring
  · calc sg * Bscale.rho (DP.stageSel st _) ≤ sg * (5 / 3 * Bscale.rho q) :=
        mul_le_mul_of_nonneg_left h2 hsg
      _ = 5 / 3 * (sg * Bscale.rho q) := by ring

namespace StageSlot

variable {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}

theorem map_value (σ : StageSlot D st Kj Ξ sg cw) {x : _}
    (hx : x ∈ Φ.stageCloud st) {z : _} (hz : z ∈ ball x (D.stageRadius st sg x)) :
    ‖σ.map z - (x + (D.stagePlane st x).starProjection (z - x))‖ ≤
      Ξ * D.stageRadius st sg x := by
  cases σ with
  | active O => exact (O.ambient_value_deriv hx hz).1
  | inactive hc he =>
    rw [(StageSlot.stageCloud_eq_empty_of_inactive hc he).1] at hx
    exact absurd hx (Set.notMem_empty x)

theorem map_contDiffAt (σ : StageSlot D st Kj Ξ sg cw) {x : _}
    (hx : x ∈ Φ.stageCloud st) {z : _} (hz : z ∈ ball x (D.stageRadius st sg x)) :
    ContDiffAt ℝ ∞ σ.map z := by
  cases σ with
  | active O => exact O.ambient_contDiffAt (mem_cloudDomain_of_mem hx hz)
  | inactive _ _ => exact contDiffAt_id

end StageSlot

theorem adjust_sub_le {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}
    (σ : StageSlot D st Kj Ξ sg cw) {x z : BoundaryAmbient
      (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)}
    (hx : x ∈ Φ.stageCloud st) {r : ℝ}
    (hr : D.stageRadius st sg x = r) (hz : ‖Φ.stageProj st z - x‖ < r)
    (hψ : Φ.cutoff st z ∈ Icc (0 : ℝ) 1) :
    ‖Φ.adjust st σ.map z - z‖ ≤ Ξ * r + ‖Φ.stageProj st z - x‖ := by
  have hw : (Φ.stageQ st).starProjection z = Φ.stageProj st z := by
    rw [stageQ_starProjection]
  have hball : Φ.stageProj st z ∈ ball x (D.stageRadius st sg x) := by
    rw [hr, mem_ball, dist_eq_norm]; exact hz
  have hval := σ.map_value hx hball
  have hadjust : Φ.adjust st σ.map =
      adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (σ.map y))
        (Φ.cutoff st) := rfl
  rw [hadjust]
  calc ‖adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (σ.map y))
          (Φ.cutoff st) z - z‖
      ≤ Ξ * D.stageRadius st sg x + ‖Φ.stageProj st z - x‖ := by
        with_reducible
          exact norm_adjustmentMap_sub_le_of_affine
            (H := BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
              (Fin P.cusp.count)) (Φ.stageQ st) (D.stagePlane st x) σ.map (Φ.cutoff st) hw hψ hval
    _ = Ξ * r + ‖Φ.stageProj st z - x‖ := by rw [hr]

theorem adjust_eq_of_notMem (st : Fin 3)
    (a : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count))
    {z : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)} (hz : z ∉ tsupport (Φ.cutoff st)) : Φ.adjust st a z = z :=
  adjustmentMap_eq_of_notMem_tsupport _ _ _ hz

theorem stepErrorRaw
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {Φ : Slots P M F} (Kj : ℕ) {Ξs cws : ℝ} {Γ Sg eg : Fin 3 → ℝ}
    {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {st : Fin 3}
    (σ : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 ≤ Ξs) (hsg : 0 < Sg st)
    (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1)
    (y : W.Carrier → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count))
    (hloc : ∀ p : W.Carrier, y p ∈ tsupport (Φ.cutoff st) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ Φ.stageCore st)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 3 * Sg st / 10)
    (hy : ∀ p : W.Carrier,
      ‖y p - Φ.stageMap p‖ ≤ e * Bscale.rho p) (p : W.Carrier) :
    ‖Φ.adjust st σ.map (y p) - Φ.stageMap p‖ ≤
      (5 / 3 * Ξs * Sg st + 2 * e) * Bscale.rho p := by
  have hρ := Bscale.rho_pos p
  have hyp := hy p
  by_cases hz : y p ∈ tsupport (Φ.cutoff st)
  · obtain ⟨q, hq, hcore⟩ := hloc p hz
    have hx : Φ.stageProj st (Φ.stageMap q.val) ∈ Φ.stageCloud st :=
      ⟨q, hcore, rfl⟩
    have hr := stageRadius_bounds DP hsg.le hcore
    have hρq : Bscale.rho q.val = Bscale.rho p := by rw [hq]
    have hFq : Φ.stageMap q.val = Φ.stageMap p := by
      rw [hq]
    have hwx : ‖Φ.stageProj st (y p) -
        Φ.stageProj st (Φ.stageMap q.val)‖ ≤ e * Bscale.rho p := by
      refine (norm_stageProj_sub_le st _ _).trans ?_
      rw [hFq]
      exact hyp
    have hr1 : 3 / 5 * (Sg st * Bscale.rho p) ≤ DP.stageRadius st (Sg st)
        (Φ.stageProj st (Φ.stageMap q.val)) := by
      rw [← hρq]; exact hr.1
    have hr2 : DP.stageRadius st (Sg st)
        (Φ.stageProj st (Φ.stageMap q.val)) ≤
          5 / 3 * (Sg st * Bscale.rho p) := by
      rw [← hρq]; exact hr.2
    have hpos : 0 < Sg st * Bscale.rho p := mul_pos hsg hρ
    have hz' : ‖Φ.stageProj st (y p) -
        Φ.stageProj st (Φ.stageMap q.val)‖ <
        DP.stageRadius st (Sg st)
          (Φ.stageProj st (Φ.stageMap q.val)) := by
      have h3 := mul_le_mul_of_nonneg_right he hρ.le
      have h4 : 3 * Sg st / 10 * Bscale.rho p = 3 / 10 * (Sg st * Bscale.rho p) := by ring
      linarith only [hwx, hr1, h3, h4, hpos]
    have h := adjust_sub_le σ hx rfl hz' (hψ _)
    have h2 : Ξs * DP.stageRadius st (Sg st)
        (Φ.stageProj st (Φ.stageMap q.val)) ≤
        Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := mul_le_mul_of_nonneg_left hr2 hΞ
    have hexp : (5 / 3 * Ξs * Sg st + 2 * e) * Bscale.rho p =
        Ξs * (5 / 3 * (Sg st * Bscale.rho p)) + 2 * (e * Bscale.rho p) := by ring
    calc _ = ‖(Φ.adjust st σ.map (y p) - y p) +
          (y p - Φ.stageMap p)‖ := by abel_nf
      _ ≤ ‖Φ.adjust st σ.map (y p) - y p‖ +
          ‖y p - Φ.stageMap p‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [h, h2, hwx, hyp, hexp]
  · rw [adjust_eq_of_notMem st _ hz]
    have : e * Bscale.rho p ≤ (5 / 3 * Ξs * Sg st + 2 * e) * Bscale.rho p := by
      apply mul_le_mul_of_nonneg_right _ hρ.le
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3) hΞ) hsg.le
      linarith only [this, he0]
    exact hyp.trans this

def chainOfSlots
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {Φ : Slots P M F} (Λ' Δ' V' b'0 : ℝ) {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder : ℝ}
    {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
    (_hΛ : 0 ≤ Λ') (_hΔ1 : 1 ≤ Δ') (_hΛΔ : 1000000 * Δ' * Λ' < 1 / 100000)
    (_hV : 0 ≤ V') (_hβ1 : 0 < β 1) (_hb : 0 < b'0)
    (_hb0 : cutoffZeroConst ≤ bcut) (_hb1 : cutoffOneConst ≤ bcut)
    (_hb2 : cutoffTwoConst ≤ bcut)
    (hN : (∀ j, 0 < Ξ j ∧ 0 < Sg j ∧ 128 * (Ξ j)⁻¹ * Sg j ≤ 1 / 5 ∧ 0 ≤ eg j ∧
        Sg j ≤ Ξ j / 10000 ∧ 0 ≤ cw j) ∧
      5 / 3 * Ξ 0 * Sg 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
      (5 / 3 * Ξ 0 * Sg 0 * bcut * bder + Ξ 0 * bder + eg 0) < c 0 ∧
      c 0 ≤ 4 * cutoffKappa / 5 ∧ c 0 ≤ 3 * Sg 1 / 10 ∧
      (c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
      ((5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) +
          Ξ 1 * (bder + c 0) + eg 1 + 2 * c 0) < c 1 ∧
      c 1 ≤ 4 * cutoffKappa / 5 ∧ c 1 ≤ 3 * Sg 2 / 10 ∧
      (c 1 + (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
      ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) +
          Ξ 2 * (bder + c 1) + eg 2 + 2 * c 1) < c 2)
    (σ : ∀ st, StageSlot DP.toAugmentedData st Kj (Ξ st) (Sg st) (cw st))
    (hcb : StageCutoffBindings P M Bscale F Φ bcut DP.toAugmentedData (fun st => σ st)) :
    Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder cutoffKappa where
  numbers := hN
  slot := σ
  cutoff_bindings := hcb

theorem stageTable_of_empty
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {Φ : Slots P M F} (st : Fin 3) (hc : Φ.stageCore st = ∅) (he : Φ.stageEnlargement st = ∅)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin P.cusp.count → E →L[ℝ] ℝ) (Γ sg eg : ℝ) :
    ∃ R : References P M Bscale F Φ st E eta row,
      BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg := by
  have hE : ∀ x, x ∉ Φ.stageCloud st := fun x ⟨p, hp, _⟩ => by
    rw [hc] at hp; exact Set.notMem_empty p hp
  have hE' : ∀ x, x ∉ Φ.stageCloudEnlarged st := fun x ⟨p, hp, _⟩ => by
    rw [he] at hp; exact Set.notMem_empty p hp
  have hspec (R : References P M Bscale F Φ st E eta row)
      (hprune : ∀ a v (i : Fin P.cusp.count),
        R.planes.prune a v (Sum.inr i) = v (Sum.inr i)) :
      BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg :=
    { prune_slot := hprune
      cloud_subset := by rw [hc]; exact Set.empty_subset _
      radius_mcb := fun _ _ _ _ _ x hx => (hE' x hx).elim
      preimage_comparable := fun x hx => (hE' x hx).elim
      dimension := fun x hx => (hE x hx).elim
      cloudy := fun _ _ x hx => (hE x hx).elim
      normal := fun x hx => (hE x hx).elim
      small_pp := fun x hx => (hE x hx).elim
      scale_zero := fun _ x hx => (hE x hx).elim
      small_block := fun x hx => (hE x hx).elim
      full_marker := fun _ _ _ _ _ _ _ _ _ _ y hy => (hE y hy).elim
      zero_block := fun _ _ _ _ _ _ _ hx => (hE _ hx).elim }
  let R₀ : References P M Bscale F Φ st E eta row :=
    { planes :=
        { rpre := fun x => (hE' x.1 x.2).elim
          pre := fun x => (hE x.1 x.2).elim
          ref := fun x => (hE x.1 x.2).elim
          model := fun a => augmentedModel 0 (boundaryList P Bscale (Δ := Δ) st a)
            (bmBlocks (fun i => P.height i a) (Bscale.rho a) (row a) (eta a a))
          prune := fun _ => ContinuousLinearMap.id ℝ _
          coord := eta }
      ref_mem := fun x => (hE x.1 x.2).elim
      coord_eq := fun _ _ => rfl
      rpre_spec := fun x => (hE' x.1 x.2).elim
      pre_spec := fun x => (hE x.1 x.2).elim
      model_listed := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr, augmentedBlocks_of_mem _ hi]
        rfl
      model_unlisted := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr, augmentedBlocks_of_notMem _ hi,
          Pi.zero_apply, map_zero]
      prune_boundary := fun _ _ _ => rfl }
  exact ⟨R₀, hspec R₀ (fun _ _ _ => rfl)⟩

theorem augmentedPlaneModel_of_emptyStageCentres
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (hsep : BoundarySeparatedCollar P M F)
    (_hempty : ∀ st, stageCentres M Bscale F st = ∅) (Γ Sg eg : Fin 3 → ℝ) :
    Nonempty (AugmentedPlaneModel P M Bscale F
      { stageTags := stageTags M Bscale F
        stageCore := fun _ => ∅
        stageEnlargement := fun _ => ∅
        cutoff := fun _ _ => 0
        stageMap := boundaryOriginalMap P M Bscale F } Γ Sg eg) := by
  let Φ : Slots P M F :=
    { stageTags := stageTags M Bscale F
      stageCore := fun _ => ∅
      stageEnlargement := fun _ => ∅
      cutoff := fun _ _ => 0
      stageMap := boundaryOriginalMap P M Bscale F }
  have h0 : Φ.stageCore 0 = ∅ := rfl
  have h1 : Φ.stageCore 1 = ∅ := rfl
  have h2 : Φ.stageCore 2 = ∅ := rfl
  have h0e : Φ.stageEnlargement 0 = ∅ := rfl
  have h1e : Φ.stageEnlargement 1 = ∅ := rfl
  have h2e : Φ.stageEnlargement 2 = ∅ := rfl
  obtain ⟨Rc, hRc⟩ := stageTable_of_empty P M Bscale F (Φ := Φ) 0 h0 h0e
    (circleEta M Bscale F) (fun _ _ => 0) (Γ 0) (Sg 0) (eg 0)
  obtain ⟨Re, hRe⟩ := stageTable_of_empty P M Bscale F (Φ := Φ) 1 h1 h1e
    (edgeEta M Bscale F) (fun _ _ => 0) (Γ 1) (Sg 1) (eg 1)
  obtain ⟨Rs, hRs⟩ := stageTable_of_empty P M Bscale F (Φ := Φ) 2 h2 h2e
    (slimEta M Bscale F) (fun _ _ => 0) (Γ 2) (Sg 2) (eg 2)
  exact ⟨{ separated := hsep
           circleRow := fun _ _ => 0
           edgeRow := fun _ _ => 0
           slimRow := fun _ _ => 0
           circle := Rc
           edge := Re
           slim := Rs
           circle_spec := hRc
           edge_spec := hRe
           slim_spec := hRs }⟩

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

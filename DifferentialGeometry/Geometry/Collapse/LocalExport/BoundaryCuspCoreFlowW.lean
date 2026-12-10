module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreMove
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelInvariance
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelTransport
public import DifferentialGeometry.Analysis.Calculus.SmoothTransition.FlatteningProfile

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ}

section Extension

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable (W) in
open Classical in
def extendInterior (f : W.pieceInterior ⊤ → W.pieceInterior ⊤) (y : W.Carrier) :
    W.Carrier :=
  if h : y ∈ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) then
    (f ⟨y, h⟩ : W.Carrier) else y

theorem extendInterior_apply_val (f : W.pieceInterior ⊤ → W.pieceInterior ⊤)
    (x : W.pieceInterior ⊤) : extendInterior W f x = f x := by
  unfold extendInterior
  split_ifs with h
  · rfl
  · exact absurd x.2 h

theorem extendInterior_of_notMem (f : W.pieceInterior ⊤ → W.pieceInterior ⊤)
    {y : W.Carrier}
    (hy : y ∉ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)) :
    extendInterior W f y = y := by
  simp [extendInterior, hy]

theorem extendInterior_eq_self {f : W.pieceInterior ⊤ → W.pieceInterior ⊤}
    {K' : Set (W.pieceInterior ⊤)} (hid : ∀ x, x ∉ K' → f x = x) {y : W.Carrier}
    (hy : y ∉ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) '' K') :
    extendInterior W f y = y := by
  by_cases hW : y ∈ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)
  · rw [show y = ((⟨y, hW⟩ : W.pieceInterior ⊤) : W.Carrier) from rfl,
      extendInterior_apply_val, hid ⟨y, hW⟩ fun h => hy ⟨_, h, rfl⟩]
  · exact extendInterior_of_notMem f hW

theorem contMDiff_extendInterior {f : W.pieceInterior ⊤ → W.pieceInterior ⊤}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) {K' : Set (W.pieceInterior ⊤)} (hK' : IsCompact K')
    (hid : ∀ x, x ∉ K' → f x = x) :
    ContMDiff W.model W.model ∞ (extendInterior W f) := by
  intro y
  by_cases hy : y ∈ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) '' K'
  · obtain ⟨x, -, rfl⟩ := hy
    apply contMDiffAt_subtype_iff.mp
    have hfun : (fun z : W.pieceInterior ⊤ => extendInterior W f z) =
        (Subtype.val : W.pieceInterior ⊤ → W.Carrier) ∘ f ∘ id := by
      funext z
      exact extendInterior_apply_val f z
    rw [hfun]
    exact (((contMDiff_val_interior W).comp hf).comp (DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas W.model ∞ (M := W.pieceInterior ⊤))) x
  · have hcl : IsClosed ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) '' K') :=
      (hK'.image continuous_subtype_val).isClosed
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
    exact extendInterior_eq_self hid hz

def extendDiffeomorph (Φ : Diffeomorph (𝓡 3) (𝓡 3) (W.pieceInterior ⊤) (W.pieceInterior ⊤) ∞)
    {K' : Set (W.pieceInterior ⊤)} (hK' : IsCompact K') (hid : ∀ x, x ∉ K' → Φ x = x) :
    Diffeomorph W.model W.model W.Carrier W.Carrier ∞ where
  toFun := extendInterior W Φ
  invFun := extendInterior W Φ.symm
  left_inv y := by
    by_cases hy : y ∈ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)
    · have h1 : extendInterior W Φ y = Φ ⟨y, hy⟩ := extendInterior_apply_val Φ ⟨y, hy⟩
      rw [h1, extendInterior_apply_val, Diffeomorph.symm_apply_apply]
    · rw [extendInterior_of_notMem _ hy, extendInterior_of_notMem _ hy]
  right_inv y := by
    by_cases hy : y ∈ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)
    · have h1 : extendInterior W Φ.symm y = Φ.symm ⟨y, hy⟩ :=
        extendInterior_apply_val Φ.symm ⟨y, hy⟩
      rw [h1, extendInterior_apply_val, Diffeomorph.apply_symm_apply]
    · rw [extendInterior_of_notMem _ hy, extendInterior_of_notMem _ hy]
  contMDiff_toFun := contMDiff_extendInterior Φ.contMDiff hK' hid
  contMDiff_invFun := contMDiff_extendInterior Φ.symm.contMDiff hK' fun x hx => by
    calc Φ.symm x = Φ.symm (Φ x) := by rw [hid x hx]
      _ = x := Φ.symm_apply_apply x

theorem extendDiffeomorph_apply
    (Φ : Diffeomorph (𝓡 3) (𝓡 3) (W.pieceInterior ⊤) (W.pieceInterior ⊤) ∞)
    {K' : Set (W.pieceInterior ⊤)} (hK' : IsCompact K') (hid : ∀ x, x ∉ K' → Φ x = x)
    (y : W.Carrier) : extendDiffeomorph Φ hK' hid y = extendInterior W Φ y :=
  rfl

theorem contMDiff_extendInterior_family {f : ℝ → W.pieceInterior ⊤ → W.pieceInterior ⊤}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × W.pieceInterior ⊤ => f q.1 q.2))
    {K' : Set (W.pieceInterior ⊤)} (hK' : IsCompact K') (hid : ∀ t x, x ∉ K' → f t x = x) :
    ContMDiff (𝓘(ℝ, ℝ).prod W.model) W.model ∞
      (fun q : ℝ × W.Carrier => extendInterior W (f q.1) q.2) := by
  intro q
  by_cases hy : q.2 ∈ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) '' K'
  · have hWo : IsOpen (univ ×ˢ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) :
        Set W.Carrier)) := (isOpen_univ (X := ℝ)).prod (W.pieceInterior ⊤).isOpen
    set U : TopologicalSpace.Opens (ℝ × W.Carrier) := ⟨_, hWo⟩ with hU
    obtain ⟨x, -, hx⟩ := hy
    have hqU : q ∈ U := ⟨mem_univ _, by rw [← hx]; exact x.2⟩
    apply (contMDiffAt_subtype_iff (U := U) (x := ⟨q, hqU⟩)).mp
    set k : U → W.pieceInterior ⊤ := fun z => ⟨z.1.2, z.2.2⟩ with hk
    have hk' : ContMDiff (𝓘(ℝ, ℝ).prod W.model) W.model ∞ k := by
      rw [← ContMDiff.subtypeVal_comp_iff]
      exact contMDiff_snd.comp contMDiff_subtype_val
    have hh : ContMDiff (𝓘(ℝ, ℝ).prod W.model) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun z : U => ((z.1.1, k z) : ℝ × W.pieceInterior ⊤)) :=
      (contMDiff_fst.comp contMDiff_subtype_val).prodMk
        ((DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas W.model ∞ (M := W.pieceInterior ⊤)).comp hk')
    have hfun : (fun z : U => extendInterior W (f z.1.1) z.1.2) =
        (Subtype.val : W.pieceInterior ⊤ → W.Carrier) ∘
          (fun p : ℝ × W.pieceInterior ⊤ => f p.1 p.2) ∘
            (fun z : U => ((z.1.1, k z) : ℝ × W.pieceInterior ⊤)) := by
      funext z
      exact extendInterior_apply_val (f z.1.1) (k z)
    rw [hfun]
    exact (((contMDiff_val_interior W).comp hf).comp hh) _
  · have hcl : IsClosed ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) '' K') :=
      (hK'.image continuous_subtype_val).isClosed
    apply contMDiffAt_snd.congr_of_eventuallyEq
    have hT : (Prod.snd : ℝ × W.Carrier → W.Carrier) ⁻¹'
        ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) '' K')ᶜ ∈ 𝓝 q :=
      continuous_snd.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hy)
    filter_upwards [hT] with z hz
    exact extendInterior_eq_self (hid z.1) hz

end Extension

namespace BoundaryCollar

variable (P : BoundaryCollar W g K A w₀ ε) {b : Fin P.cusp.count}

theorem mfderiv_coreLevelT_ne_zero_of_mem_closedStrip (hε : ε ≤ 1 / 1000)
    {u : W.Carrier → ℝ} (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u) {εd c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (hR : 80 * εd + 102 / 100 * c₃ < 1)
    (hBIu : ∀ x ∈ P.safeBand b, |u x - (P.block b x).1| < εd)
    (hBD : ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {x : W.Carrier}
    (hx : x ∈ (P.cusp.collar b).toFun '' {p : CuspHalfSpace | 75 / 2 ≤ p.2.val 0 ∧
        p.2.val 0 ≤ 85 / 2} ∩ {y | 77 / 2 ≤ P.height b y ∧ P.height b y ≤ 83 / 2}) :
    mfderiv W.model 𝓘(ℝ, ℝ) (P.coreLevelT b u τ) x ≠ 0 := by
  obtain ⟨hxK, h1, h2⟩ := hx
  have hxS : x ∈ P.coreStrip b := P.closedStrip_subset_coreStrip b hxK
  have hband := P.coreStrip_subset_band b hxS
  have hsafe : x ∈ P.safeBand b := ⟨hband, by linarith, by linarith⟩
  have hux := hBIu x hsafe
  rw [P.block_eq_of_mem_safeBand b hsafe] at hux
  have hux' : |u x - P.height b x| < εd := hux
  have heq : P.coreLevelT b u τ =ᶠ[𝓝 x] fun y =>
      P.height b y + τ * (coreCutoff (P.height b y) * (u y - P.height b y)) := by
    filter_upwards [(P.isOpen_coreStrip b).mem_nhds hxS] with y hy
    exact P.coreLevelT_eq_on_strip b u τ hy
  obtain ⟨w, hw1, hw2⟩ := P.exists_heightUnit b hε hband
  apply mfderiv_ne_zero_of_mvfderiv (w := w)
  rw [DifferentialGeometry.Analysis.mvfderiv_congr heq]
  have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (P.height b) x :=
    ((P.contMDiff_height b) x).mdifferentiableAt (by simp)
  have hud : MDifferentiableAt W.model 𝓘(ℝ, ℝ) u x := (hu x).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun y => u y - P.height b y) x := hud.sub hηd
  have hκd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun y => coreCutoff (P.height b y)) x :=
    ((contDiff_coreCutoff.contMDiff.comp (P.contMDiff_height b)) x).mdifferentiableAt
      (by simp)
  have hτd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun _ : W.Carrier => τ) x :=
    mdifferentiableAt_const
  have hκdiff : DifferentiableAt ℝ coreCutoff (P.height b x) :=
    (contDiff_coreCutoff.differentiable (by simp)) _
  change mvfderiv W.model (P.height b + (fun _ => τ) * ((fun y => coreCutoff (P.height b y)) *
    (fun y => u y - P.height b y))) x w ≠ 0
  rw [mvfderiv_add hηd (hτd.mul (hκd.mul hhd)), add_apply, mvfderiv_mul hτd (hκd.mul hhd),
    mvfderiv_const, add_apply, smul_apply, smul_apply, zero_apply, smul_zero, add_zero,
    smul_eq_mul, mvfderiv_mul hκd hhd, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, DifferentialGeometry.Topology.Ehresmann.mvfderiv_comp_real hηd hκdiff w, hw1]
  have hd := abs_le.mp (abs_deriv_coreCutoff_le (P.height b x))
  have hκ0 := coreCutoff_nonneg (P.height b x)
  have hκ1 := coreCutoff_le_one (P.height b x)
  have hA : |mvfderiv W.model (fun y => u y - P.height b y) x w| ≤ c₃ * (101 / 100) :=
    (hBD x hband (by linarith) (by linarith) w).trans (mul_le_mul_of_nonneg_left hw2 hc₃)
  have hA' := abs_le.mp hA
  have hu2 := abs_lt.mp hux'
  have hεd0 : 0 < εd := (abs_nonneg _).trans_lt hux'
  have e1 : -(101 / 100 * c₃) ≤ coreCutoff (P.height b x) *
      mvfderiv W.model (fun y => u y - P.height b y) x w := by
    have hbound : |coreCutoff (P.height b x) *
        mvfderiv W.model (fun y => u y - P.height b y) x w| ≤ 101 / 100 * c₃ := by
      rw [abs_mul, abs_of_nonneg hκ0]
      calc
        _ ≤ 1 * (c₃ * (101 / 100)) :=
          mul_le_mul hκ1 hA (abs_nonneg _) (by norm_num)
        _ = 101 / 100 * c₃ := by ring
    exact (abs_le.mp hbound).1
  have e2 : -(80 * εd) ≤ (u x - P.height b x) * (deriv coreCutoff (P.height b x) * 1) := by
    have hbound : |(u x - P.height b x) *
        (deriv coreCutoff (P.height b x) * 1)| ≤ 80 * εd := by
      rw [mul_one, abs_mul]
      calc
        _ ≤ εd * 80 := mul_le_mul (le_of_lt hux')
          (abs_deriv_coreCutoff_le (P.height b x)) (abs_nonneg _) hεd0.le
        _ = 80 * εd := mul_comm _ _
    exact (abs_le.mp hbound).1
  have e3 : -(101 / 100 * c₃ + 80 * εd) ≤ τ * (coreCutoff (P.height b x) *
      mvfderiv W.model (fun y => u y - P.height b y) x w +
        (u x - P.height b x) * (deriv coreCutoff (P.height b x) * 1)) := by
    have h3 : -(101 / 100 * c₃ + 80 * εd) ≤ coreCutoff (P.height b x) *
        mvfderiv W.model (fun y => u y - P.height b y) x w +
          (u x - P.height b x) * (deriv coreCutoff (P.height b x) * 1) := by
      linarith only [e1, e2]
    have h4 : 0 ≤ 101 / 100 * c₃ + 80 * εd := by positivity
    calc
      _ = 1 * (-(101 / 100 * c₃ + 80 * εd)) := (one_mul _).symm
      _ ≤ τ * (-(101 / 100 * c₃ + 80 * εd)) :=
        mul_le_mul_of_nonpos_right hτ1 (neg_nonpos.mpr h4)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hτ0
  apply ne_of_gt
  linarith only [e3, hR, hc₃]

end BoundaryCollar

section Interior

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

namespace BoundaryCollar

variable {P : BoundaryCollar W g K A w₀ ε} {b : Fin P.cusp.count}

theorem exists_coreLevel_flow_interior (hε : ε ≤ 1 / 1000) {u : W.Carrier → ℝ}
    (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u) {εd c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (hR : 80 * εd + 102 / 100 * c₃ < 1)
    (hBIu : ∀ x ∈ P.safeBand b, |u x - (P.block b x).1| < εd)
    (hBD : ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w)) :
    ∃ (K' : Set (W.pieceInterior ⊤))
      (Φ : ℝ → Diffeomorph (𝓡 3) (𝓡 3) (W.pieceInterior ⊤) (W.pieceInterior ⊤) ∞),
      IsCompact K' ∧
      (∀ x ∈ K', (x : W.Carrier) ∈ P.collarBand b ∧ 38 < P.height b x ∧
        P.height b x < 42) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × W.pieceInterior ⊤ => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
      ∀ t x, P.coreLevelT b u (Real.smoothTransition t) (Φ t x : W.Carrier) =
        P.level b x := by
  let Ψ : ℝ × W.pieceInterior ⊤ → ℝ :=
    fun q => P.coreLevelT b u (Real.smoothTransition q.1) q.2
  have hval : ContMDiff (𝓡 3) W.model ∞
      (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := contMDiff_val_interior W
  have hQ : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (P.coreCorrection b u) :=
    P.contMDiff_coreCorrection b hu
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ Ψ := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × W.pieceInterior ⊤ => P.level b q.2) :=
      ((P.contMDiff_level b).comp hval).comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × W.pieceInterior ⊤ => Real.smoothTransition q.1) :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × W.pieceInterior ⊤ => P.coreCorrection b u q.2) :=
      (hQ.comp hval).comp contMDiff_snd
    exact h1.add (h2.mul h3)
  let S0 : Set W.Carrier :=
    (P.cusp.collar b).toFun '' {p : CuspHalfSpace | 75 / 2 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 85 / 2} ∩
      {y | 77 / 2 ≤ P.height b y ∧ P.height b y ≤ 83 / 2}
  have hS0c : IsCompact S0 :=
    ((P.cusp.collar b).isCompact_image_band (by norm_num [cuspDepth])).inter_right
      ((isClosed_le continuous_const (P.contMDiff_height b).continuous).inter
        (isClosed_le (P.contMDiff_height b).continuous continuous_const))
  have hS0r : S0 ⊆ range (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := by
    rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    have hpd : p ∈ cuspDomain :=
      cusp_mem_cuspDomain_of_le (b := 85 / 2) (by norm_num [cuspDepth]) hp.2
    exact ⟨⟨_, mem_pieceInterior_of_isInteriorPoint
      (isInteriorPoint_of_height_pos (P.cusp.collar b) hpd
        (lt_of_lt_of_le (by norm_num) hp.1))⟩, rfl⟩
  have hS : IsCompact ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' S0) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hS0c hS0r
  let N0 : Set W.Carrier :=
    P.collarBand b ∩ {y | 38 < P.height b y ∧ P.height b y < 42}
  have hN : IsOpen ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' N0) :=
    continuous_subtype_val.isOpen_preimage _ ((P.isOpen_collarBand b).inter
      ((isOpen_lt continuous_const (P.contMDiff_height b).continuous).inter
        (isOpen_lt (P.contMDiff_height b).continuous continuous_const)))
  have hSN : (Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' S0 ⊆
      (Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' N0 := by
    rintro x ⟨hxK, h1, h2⟩
    exact ⟨P.coreStrip_subset_band b (P.closedStrip_subset_coreStrip b hxK),
      lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩
  have htrans : ∀ q : ℝ × W.pieceInterior ⊤,
      q.2 ∈ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' S0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Ψ (q.1, y)) q.2) := by
    intro q hq
    have hGs : ContMDiff W.model 𝓘(ℝ, ℝ) ∞
        (P.coreLevelT b u (Real.smoothTransition q.1)) :=
      (P.contMDiff_level b).add (contMDiff_const.mul hQ)
    exact surjective_scalar_of_ne_zero (mfderiv_comp_val_ne_zero hGs q.2
      (P.mfderiv_coreLevelT_ne_zero_of_mem_closedStrip hε hu hc₃ hR hBIu hBD
        (Real.smoothTransition.nonneg q.1) (Real.smoothTransition.le_one q.1) hq))
  have hfree : ∀ q : ℝ × W.pieceInterior ⊤,
      q.2 ∉ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' S0 →
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) Ψ q ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) =
        0 := by
    intro q hq
    have hnt : (q.2 : W.Carrier) ∉ tsupport (P.coreCorrection b u) :=
      fun h => hq (P.tsupport_coreCorrection_subset b u h)
    have hQ0 : P.coreCorrection b u =ᶠ[𝓝 (q.2 : W.Carrier)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnt
    have hT : Tendsto (fun q' : ℝ × W.pieceInterior ⊤ => (q'.2 : W.Carrier)) (𝓝 q)
        (𝓝 (q.2 : W.Carrier)) := (continuous_subtype_val.comp continuous_snd).continuousAt
    have heq : Ψ =ᶠ[𝓝 q] fun q' : ℝ × W.pieceInterior ⊤ => P.level b q'.2 := by
      filter_upwards [hT.eventually hQ0] with q' hq'
      simp only [Ψ, coreLevelT, hq', Pi.zero_apply, mul_zero, add_zero]
    have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : W.pieceInterior ⊤ => P.level b y) :=
      (P.contMDiff_level b).comp hval
    rw [heq.mfderiv_eq]
    have hcomp : (fun q' : ℝ × W.pieceInterior ⊤ => P.level b q'.2) =
        (fun y : W.pieceInterior ⊤ => P.level b y) ∘ Prod.snd := rfl
    rw [hcomp, mfderiv_comp q ((hf q.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd,
      mfderiv_snd]
    change (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : W.pieceInterior ⊤ => P.level b y) q.2)
      (0 : EuclideanSpace ℝ (Fin 3)) = 0
    exact map_zero _
  obtain ⟨V, K', hV, hK', hK'N, hsupp, htr⟩ :=
    exists_allLevels_timeLift hΨ hS hN hSN htrans hfree
  let Φ : ℝ → Diffeomorph (𝓡 3) (𝓡 3) (W.pieceInterior ⊤) (W.pieceInterior ⊤) ∞ :=
    fun t => DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.finiteOrderFlowDiffeomorphENat le_top V hV hK'
      hsupp 0 t
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × W.pieceInterior ⊤ => Φ q.1 q.2) :=
    (DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.contMDiff_finiteOrderFlowDiffeomorphENat le_top V hV
      hK' hsupp).comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨K', Φ, hK', fun x hx => ?_, hΦ, fun x => ?_, fun t x hx => ?_, fun t x => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hK'N hx
    exact ⟨h1, h2, h3⟩
  · change DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.finiteOrderFlowDiffeomorphENat le_top V hV hK' hsupp
      0 0 x = x
    rw [DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.finiteOrderFlowDiffeomorphENat_self]
    rfl
  · exact DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.finiteOrderFlowDiffeomorphENat_eq_self_of_not_mem
      le_top V hV hK' hsupp 0 t hx
  · have h := flow_preserves_of_timeLift V hV hK' hsupp hΨ htr 0 t x
    simp only [Ψ, Real.smoothTransition.zero, coreLevelT_zero] at h
    exact h

end BoundaryCollar

end Interior

section WholeFlow

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

namespace BoundaryCollar

variable {P : BoundaryCollar W g K A w₀ ε} {b : Fin P.cusp.count}

variable (P b) in
theorem mem_interior_of_mem_collarBand {x : W.Carrier} (hx : x ∈ P.collarBand b) :
    x ∈ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hpd : p ∈ cuspDomain :=
    cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hp.2.le
  exact mem_pieceInterior_of_isInteriorPoint
    (isInteriorPoint_of_height_pos (P.cusp.collar b) hpd (by linarith [hp.1]))

theorem cuspCore_relative_flow (hε : ε ≤ 1 / 1000)
    {u v : Fin P.cusp.count → W.Carrier → ℝ} (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u b))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃ : 0 ≤ c₃) (hR : 80 * εd + 102 / 100 * c₃ < 1)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1)
    (hBD : ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u b y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w)) :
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
      Φ 1 '' {x | P.level b x = 40} = P.cuspFront b u v := by
  obtain ⟨K₀, Φ₀, hK₀, hK₀N, hjoint, h0, hid, hlev⟩ :=
    exists_coreLevel_flow_interior hε hu hc₃ hR (fun x _ => (hBI x).1) hBD
  set Φ : ℝ → Diffeomorph W.model W.model W.Carrier W.Carrier ∞ :=
    fun t => extendDiffeomorph (Φ₀ t) hK₀ (hid t) with hΦ
  have hΦapp : ∀ t y, Φ t y = extendInterior W (Φ₀ t) y := fun t y => rfl
  set K' : Set W.Carrier := (Subtype.val : W.pieceInterior ⊤ → W.Carrier) '' K₀ with hK'
  have hK'c : IsCompact K' := hK₀.image continuous_subtype_val
  have hoff : ∀ t x, x ∉ K' → Φ t x = x := fun t x hx => by
    rw [hΦapp]
    exact extendInterior_eq_self (hid t) hx
  have hlevW : ∀ t x, P.coreLevelT b (u b) (Real.smoothTransition t) (Φ t x) =
      P.level b x := by
    intro t x
    by_cases hx : x ∈ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)
    · rw [hΦapp, show x = ((⟨x, hx⟩ : W.pieceInterior ⊤) : W.Carrier) from rfl,
        extendInterior_apply_val]
      exact hlev t ⟨x, hx⟩
    · rw [hΦapp, extendInterior_of_notMem _ hx, coreLevelT, coreCorrection,
        indicator_of_notMem (fun h => hx (P.mem_interior_of_mem_collarBand b h)), mul_zero,
        add_zero]
  have hset : ∀ r : ℝ → Prop, Φ 1 '' {x | r (P.level b x)} =
      {x | r (P.coreLevel b (u b) x)} := by
    intro r
    have h1 : ∀ x, P.coreLevel b (u b) (Φ 1 x) = P.level b x := by
      intro x
      have h := hlevW 1 x
      rw [Real.smoothTransition.one, coreLevelT_one] at h
      exact h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change r (P.coreLevel b (u b) (Φ 1 x))
      rw [h1]
      exact hx
    · intro hy
      refine ⟨(Φ 1).symm y, ?_, (Φ 1).apply_symm_apply y⟩
      change r (P.level b ((Φ 1).symm y))
      rw [← h1, (Φ 1).apply_symm_apply]
      exact hy
  refine ⟨K', Φ, hK'c, ?_, contMDiff_extendInterior_family hjoint hK₀ hid, fun x => ?_,
    hoff, fun y hy => ?_, hlevW, fun τ hτ => ?_, fun c => hset (· ≤ c), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hK₀N x hx
  · rw [hΦapp]
    by_cases hx : x ∈ ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)
    · rw [show x = ((⟨x, hx⟩ : W.pieceInterior ⊤) : W.Carrier) from rfl,
        extendInterior_apply_val, h0]
    · exact extendInterior_of_notMem _ hx
  · have hyK : y ∉ K' := by
      rintro ⟨x, -, rfl⟩
      exact hy (isInteriorPoint_of_mem_interior x)
    filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds hyK] with z hz t
    exact hoff t z hz
  · obtain ⟨t, ht, hst⟩ := exists_smoothTransition_eq hτ
    refine ⟨t, ht, fun x => ?_⟩
    rw [← hst]
    exact hlevW t x
  · rw [P.cuspCore_eq hεd hBI hBFM]
    exact hset (· ≤ 40)
  · rw [P.cuspFront_eq hεd hBI hBFM]
    exact hset (· = 40)

end BoundaryCollar

end WholeFlow

end DifferentialGeometry.Geometry.Collapse

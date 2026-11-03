module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SmallBoundaryCollars
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSpec

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ}

namespace BoundaryCollar

variable (P : BoundaryCollar W g K A w₀ ε)

def originalBoundaryU (b : Fin P.cusp.count) (x : W.Carrier) : ℝ := (P.block b x).1

def originalBoundaryV (b : Fin P.cusp.count) (x : W.Carrier) : ℝ := (P.block b x).2

theorem contMDiff_originalBoundaryU (b : Fin P.cusp.count) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (P.originalBoundaryU b) :=
  contDiff_fst.contMDiff.comp (P.contMDiff_block b)

theorem originalBoundaryU_V_abs_sub_block_lt {εd : ℝ} (hεd : 0 < εd) (b : Fin P.cusp.count) (x : W.Carrier) :
    |P.originalBoundaryU b x - (P.block b x).1| < εd ∧
      |P.originalBoundaryV b x - (P.block b x).2| < εd := by
  simp only [originalBoundaryU, originalBoundaryV, sub_self, abs_zero]
  exact ⟨hεd, hεd⟩

theorem originalBoundaryV_eq_one_of_mem_safeBand (b : Fin P.cusp.count) :
    ∀ x ∈ P.safeBand b, P.originalBoundaryV b x = 1 :=
  fun _ hx => P.cutoff_eq_one_of_mem_safeBand b hx

theorem original {c₃ : ℝ} (hc₃ : 0 ≤ c₃) (b : Fin P.cusp.count) :
    ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x,
        |mvfderiv W.model (fun y => P.originalBoundaryU b y - P.height b y) x w| ≤
          c₃ * Real.sqrt (g.inner x w w) := by
  intro x hx h38 h42 w
  have hO : IsOpen (P.collarBand b ∩ {y | 32 < P.height b y ∧ P.height b y < 78}) :=
    (P.isOpen_collarBand b).inter ((isOpen_lt continuous_const
      (P.contMDiff_height b).continuous).inter (isOpen_lt (P.contMDiff_height b).continuous
        continuous_const))
  have heq : (fun y => P.originalBoundaryU b y - P.height b y) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) := by
    filter_upwards [hO.mem_nhds ⟨hx, by linarith, by linarith⟩] with y hy
    rw [originalBoundaryU, P.block_eq_of_mem_safeBand b ⟨hy.1, hy.2.1.le, hy.2.2.le⟩,
      sub_self]
  rw [mvfderiv_congr heq, mvfderiv_const]
  simp only [zero_apply, abs_zero]
  exact mul_nonneg hc₃ (Real.sqrt_nonneg _)

theorem chainBoundary_original_eq {ι : Type*}
    (Fint : W.Carrier → BlockSpace (fun _ : ι => ℝ²)) :
    chainBoundaryU (boundaryOriginalMap P Fint) = P.originalBoundaryU ∧
      chainBoundaryV (boundaryOriginalMap P Fint) = P.originalBoundaryV := by
  constructor <;> funext b x <;>
    simp only [chainBoundaryU, chainBoundaryV, originalBoundaryU,
      originalBoundaryV, boundaryOriginalMap,
      augmentedBoundaryCoord_boundaryAugmentedMap]

theorem original_cuspCore_labelled_product (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3)
        (P.cuspCore b P.originalBoundaryU P.originalBoundaryV),
      letI := cs
      IsManifold (𝓡∂ 3) ∞
          (P.cuspCore b P.originalBoundaryU P.originalBoundaryV) ∧
      ContMDiff (𝓡∂ 3) W.model ∞
        (fun y : P.cuspCore b P.originalBoundaryU P.originalBoundaryV =>
          (y : W.Carrier)) ∧
      (∀ y : P.cuspCore b P.originalBoundaryU P.originalBoundaryV,
        (𝓡∂ 3).IsBoundaryPoint y ↔ ((y : W.Carrier) ∈ P.cusp.component b ∨
          (y : W.Carrier) ∈
            P.cuspFront b P.originalBoundaryU P.originalBoundaryV)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc (0 : ℝ) 1)
          (P.cuspCore b P.originalBoundaryU P.originalBoundaryV) ∞,
        (∀ p, (D p : W.Carrier) ∈ P.cusp.component b ↔ (p.2 : ℝ) = 0) ∧
        ∀ p, (D p : W.Carrier) ∈
            P.cuspFront b P.originalBoundaryU P.originalBoundaryV ↔
          (p.2 : ℝ) = 1 :=
  P.cuspCore_labelled_product hε (P.contMDiff_originalBoundaryU b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b) (P.originalBoundaryV_eq_one_of_mem_safeBand b)
    (P.original (by norm_num) b)

theorem original_frontier_cuspCore (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    frontier (P.cuspCore b P.originalBoundaryU P.originalBoundaryV) =
      P.cuspFront b P.originalBoundaryU P.originalBoundaryV :=
  P.frontier_cuspCore hε (P.contMDiff_originalBoundaryU b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b) (P.originalBoundaryV_eq_one_of_mem_safeBand b)
    (P.original (by norm_num) b)

theorem exists_band_root_not_front (b : Fin P.cusp.count) :
    ∃ x ∈ P.collarBand b, P.originalBoundaryU b x = 40 ∧
      x ∉ P.cuspFront b P.originalBoundaryU P.originalBoundaryV := by
  obtain ⟨θ₀⟩ := (inferInstance : Nonempty Topology.Torus)
  have hε1 := P.tolerance_le_one
  have hz : ∀ s : ℝ, 0 ≤ s → ((θ₀, halfSpaceOneLift s) : CuspHalfSpace).2.val 0 = s := by
    intro s hs
    change (halfSpaceOneLift s).1 0 = s
    rw [halfSpaceOneLift_val_zero, max_eq_left hs]
  have hband : ∀ s : ℝ, 3 ≤ s → s ≤ 97 →
      (P.cusp.collar b).toFun (θ₀, halfSpaceOneLift s) ∈ P.collarBand b ∧
        |P.height b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift s)) - s| < 1 := by
    intro s h3 h97
    have hzs := hz s (by linarith)
    have hd : ((θ₀, halfSpaceOneLift s) : CuspHalfSpace) ∈ cuspDomain :=
      cusp_mem_cuspDomain_of_le (b := 97) (by norm_num [cuspDepth]) (by rw [hzs]; exact h97)
    have hc := (P.height_contract b _ hd (by rw [hzs]; linarith) (by rw [hzs]; linarith)).1
    rw [hzs] at hc
    exact ⟨⟨_, ⟨by rw [hzs]; linarith, by rw [hzs]; linarith⟩, rfl⟩, hc.trans_le hε1⟩
  obtain ⟨hb79, hc79⟩ := hband 79 (by norm_num) (by norm_num)
  obtain ⟨hb92, hc92⟩ := hband 92 (by norm_num) (by norm_num)
  have h79 := abs_lt.mp hc79
  have h92 := abs_lt.mp hc92
  have hval : ∀ x ∈ P.collarBand b,
      P.originalBoundaryU b x = P.height b x * boundaryProfile (P.height b x) := by
    intro x hx
    rw [originalBoundaryU, P.block_eq_of_mem_collarBand b hx, boundaryBlock_fst]
  have hu79 : P.originalBoundaryU b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 79)) =
      P.height b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 79)) := by
    rw [hval _ hb79, boundaryProfile_eq_one ⟨by linarith, by linarith⟩, mul_one]
  have hu92 : P.originalBoundaryU b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 92)) =
      0 := by
    rw [hval _ hb92, boundaryProfile_eq_zero_of_ge (by linarith), mul_zero]
  have hc1 : ContinuousOn (fun s : ℝ => ((θ₀, halfSpaceOneLift s) : CuspHalfSpace))
      (Icc 79 92) :=
    contMDiffOn_cuspVertical.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => ⟨mem_univ _, show (0 : ℝ) ≤ s by linarith [hs.1]⟩
  have hc2 : ContinuousOn (fun s : ℝ => (P.cusp.collar b).toFun (θ₀, halfSpaceOneLift s))
      (Icc 79 92) :=
    (P.cusp.collar b).contMDiffOn.continuousOn.comp hc1 fun s hs => by
      change ((θ₀, halfSpaceOneLift s) : CuspHalfSpace).2.val 0 < cuspDepth
      rw [hz s (by linarith [hs.1]), cuspDepth]
      linarith [hs.2]
  have hc3 : ContinuousOn (fun s : ℝ =>
      P.originalBoundaryU b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift s)))
      (Icc 79 92) :=
    (P.contMDiff_originalBoundaryU b).continuous.comp_continuousOn hc2
  have h40 : (40 : ℝ) ∈ Icc
      (P.originalBoundaryU b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 92)))
      (P.originalBoundaryU b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 79))) :=
    ⟨by rw [hu92]; norm_num, by rw [hu79]; linarith⟩
  obtain ⟨s, hs, hs40⟩ := intermediate_value_Icc' (by norm_num : (79 : ℝ) ≤ 92) hc3 h40
  obtain ⟨hbs, hcs⟩ := hband s (by linarith [hs.1]) (by linarith [hs.2])
  refine ⟨_, hbs, hs40, fun hH => ?_⟩
  obtain ⟨-, hloc⟩ := P.front_height b (εd := 1 / 10000000) (by norm_num)
    (P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b _).1 (P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b _).2 hH
  have h1 := abs_lt.mp hloc
  have h2 := abs_lt.mp hcs
  linarith [hs.1]

end BoundaryCollar

local instance connectedSpace_annulusCircleCarrier :
    ConnectedSpace annulusCircleCarrier.{u}.Carrier :=
  connectedSpace_productSet (Or.inl rfl)

theorem doubleCusp_boundaryGeometricOutput (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryCollarWithProductOrSeparation annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K A
          (1 / 6408) (1 / 1000),
        P.cusp.count = 2 ∧
        (∀ b, frontier (P.cuspCore b P.originalBoundaryU
            P.originalBoundaryV) =
          P.cuspFront b P.originalBoundaryU P.originalBoundaryV) ∧
        BoundaryCollar.BoundaryGeometricOutput P.toBoundaryCollar
          P.originalBoundaryU P.originalBoundaryV (Empty.elim : Empty → Set _) := by
  obtain ⟨a, ha, A, hA, P, hc⟩ := exists_doubleCuspBoundaryExport.{u} K hK (1 / 6408) (1 / 1000)
    (by norm_num) le_rfl (by norm_num) le_rfl
  refine ⟨a, ha, A, hA, P, hc, fun b => P.original_frontier_cuspCore le_rfl b, ?_⟩
  refine P.boundaryGeometricOutput le_rfl (fun b => P.contMDiff_originalBoundaryU b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (fun b => P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b) (fun b => P.originalBoundaryV_eq_one_of_mem_safeBand b)
    (fun b => P.original (by norm_num) b) _ ?_
  rcases P.alternative with hprod | hsep
  · exact Or.inl hprod
  · exact Or.inr ⟨fun i j hij => (hsep i j hij).1, fun j => j.elim⟩

end DifferentialGeometry.Geometry.Collapse

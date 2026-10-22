import DifferentialGeometry.Geometry.Collapse.Inhabitants.SmallBoundaryPackets
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSpec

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

namespace BoundaryCollarPacket

variable (P : BoundaryCollarPacket W g K A w₀ ε)

def originalBoundaryU_BCG6K (b : Fin P.cusp.count) (x : W.Carrier) : ℝ := (P.block b x).1

def originalBoundaryV_BCG6K (b : Fin P.cusp.count) (x : W.Carrier) : ℝ := (P.block b x).2

theorem contMDiff_originalBoundaryU_BCG6K (b : Fin P.cusp.count) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (P.originalBoundaryU_BCG6K b) :=
  contDiff_fst.contMDiff.comp (P.contMDiff_block b)

theorem original_BI_BCG6K {εd : ℝ} (hεd : 0 < εd) (b : Fin P.cusp.count) (x : W.Carrier) :
    |P.originalBoundaryU_BCG6K b x - (P.block b x).1| < εd ∧
      |P.originalBoundaryV_BCG6K b x - (P.block b x).2| < εd := by
  simp only [originalBoundaryU_BCG6K, originalBoundaryV_BCG6K, sub_self, abs_zero]
  exact ⟨hεd, hεd⟩

theorem original_BFM_BCG6K (b : Fin P.cusp.count) :
    ∀ x ∈ P.safeBand_BAUGA b, P.originalBoundaryV_BCG6K b x = 1 :=
  fun _ hx => P.cutoff_eq_one_of_mem_safeBand_BAUGA b hx

theorem original_BD_BCG6K {c₃ : ℝ} (hc₃ : 0 ≤ c₃) (b : Fin P.cusp.count) :
    ∀ x ∈ P.collarBand_BAUGA b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x,
        |mvfderiv W.model (fun y => P.originalBoundaryU_BCG6K b y - P.height b y) x w| ≤
          c₃ * Real.sqrt (g.inner x w w) := by
  intro x hx h38 h42 w
  have hO : IsOpen (P.collarBand_BAUGA b ∩ {y | 32 < P.height b y ∧ P.height b y < 78}) :=
    (P.isOpen_collarBand_BAUGA b).inter ((isOpen_lt continuous_const
      (P.contMDiff_height b).continuous).inter (isOpen_lt (P.contMDiff_height b).continuous
        continuous_const))
  have heq : (fun y => P.originalBoundaryU_BCG6K b y - P.height b y) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) := by
    filter_upwards [hO.mem_nhds ⟨hx, by linarith, by linarith⟩] with y hy
    rw [originalBoundaryU_BCG6K, P.block_eq_of_mem_safeBand_BAUGA b ⟨hy.1, hy.2.1.le, hy.2.2.le⟩,
      sub_self]
  rw [mvfderiv_congr_BCG6K heq, mvfderiv_const]
  simp only [zero_apply, abs_zero]
  exact mul_nonneg hc₃ (Real.sqrt_nonneg _)

theorem chainBoundary_original_eq_BCG6K {ι : Type*}
    (Fint : W.Carrier → BlockSpace (fun _ : ι => ℝ²)) :
    chainBoundaryU_BCG6K (boundaryOriginalMap_BAUGA P Fint) = P.originalBoundaryU_BCG6K ∧
      chainBoundaryV_BCG6K (boundaryOriginalMap_BAUGA P Fint) = P.originalBoundaryV_BCG6K := by
  constructor <;> funext b x <;>
    simp only [chainBoundaryU_BCG6K, chainBoundaryV_BCG6K, originalBoundaryU_BCG6K,
      originalBoundaryV_BCG6K, boundaryOriginalMap_BAUGA,
      augmentedBoundaryCoord_boundaryAugmentedMap_BC7C]

theorem original_cuspCore_labelled_product_BCG6K (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3)
        (P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K),
      letI := cs
      IsManifold (𝓡∂ 3) ∞
          (P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K) ∧
      ContMDiff (𝓡∂ 3) W.model ∞
        (fun y : P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K =>
          (y : W.Carrier)) ∧
      (∀ y : P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K,
        (𝓡∂ 3).IsBoundaryPoint y ↔ ((y : W.Carrier) ∈ P.cusp.component b ∨
          (y : W.Carrier) ∈
            P.cuspFront_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc (0 : ℝ) 1)
          (P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K) ∞,
        (∀ p, (D p : W.Carrier) ∈ P.cusp.component b ↔ (p.2 : ℝ) = 0) ∧
        ∀ p, (D p : W.Carrier) ∈
            P.cuspFront_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K ↔
          (p.2 : ℝ) = 1 :=
  P.cuspCore_labelled_product_BCG6K hε (P.contMDiff_originalBoundaryU_BCG6K b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (P.original_BI_BCG6K (by norm_num) b) (P.original_BFM_BCG6K b)
    (P.original_BD_BCG6K (by norm_num) b)

theorem original_frontier_cuspCore_BCG6K (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    frontier (P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K) =
      P.cuspFront_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K :=
  P.frontier_cuspCore_BCG6K hε (P.contMDiff_originalBoundaryU_BCG6K b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (P.original_BI_BCG6K (by norm_num) b) (P.original_BFM_BCG6K b)
    (P.original_BD_BCG6K (by norm_num) b)

theorem exists_band_root_not_front_BCG6K (b : Fin P.cusp.count) :
    ∃ x ∈ P.collarBand_BAUGA b, P.originalBoundaryU_BCG6K b x = 40 ∧
      x ∉ P.cuspFront_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K := by
  obtain ⟨θ₀⟩ := (inferInstance : Nonempty Topology.Torus)
  have hε1 := P.tolerance_le_one
  have hz : ∀ s : ℝ, 0 ≤ s → ((θ₀, halfSpaceOneLift s) : CuspHalfSpace).2.val 0 = s := by
    intro s hs
    change (halfSpaceOneLift s).1 0 = s
    rw [halfSpaceOneLift_val_zero, max_eq_left hs]
  have hband : ∀ s : ℝ, 3 ≤ s → s ≤ 97 →
      (P.cusp.collar b).toFun (θ₀, halfSpaceOneLift s) ∈ P.collarBand_BAUGA b ∧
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
  have hval : ∀ x ∈ P.collarBand_BAUGA b,
      P.originalBoundaryU_BCG6K b x = P.height b x * boundaryProfile (P.height b x) := by
    intro x hx
    rw [originalBoundaryU_BCG6K, P.block_eq_of_mem_collarBand_BAUGA b hx, boundaryBlock_fst]
  have hu79 : P.originalBoundaryU_BCG6K b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 79)) =
      P.height b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 79)) := by
    rw [hval _ hb79, boundaryProfile_eq_one ⟨by linarith, by linarith⟩, mul_one]
  have hu92 : P.originalBoundaryU_BCG6K b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 92)) =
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
      P.originalBoundaryU_BCG6K b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift s)))
      (Icc 79 92) :=
    (P.contMDiff_originalBoundaryU_BCG6K b).continuous.comp_continuousOn hc2
  have h40 : (40 : ℝ) ∈ Icc
      (P.originalBoundaryU_BCG6K b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 92)))
      (P.originalBoundaryU_BCG6K b ((P.cusp.collar b).toFun (θ₀, halfSpaceOneLift 79))) :=
    ⟨by rw [hu92]; norm_num, by rw [hu79]; linarith⟩
  obtain ⟨s, hs, hs40⟩ := intermediate_value_Icc' (by norm_num : (79 : ℝ) ≤ 92) hc3 h40
  obtain ⟨hbs, hcs⟩ := hband s (by linarith [hs.1]) (by linarith [hs.2])
  refine ⟨_, hbs, hs40, fun hH => ?_⟩
  obtain ⟨-, hloc⟩ := P.front_height_BCG6K b (εd := 1 / 10000000) (by norm_num)
    (P.original_BI_BCG6K (by norm_num) b _).1 (P.original_BI_BCG6K (by norm_num) b _).2 hH
  have h1 := abs_lt.mp hloc
  have h2 := abs_lt.mp hcs
  linarith [hs.1]

end BoundaryCollarPacket

local instance connectedSpace_annulusCircleCarrier_BCG6K :
    ConnectedSpace annulusCircleCarrier.{u}.Carrier :=
  connectedSpace_productSet (Or.inl rfl)

theorem doubleCusp_boundaryGeometricOutput_BCG6K (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryExportPacket annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K A
          (1 / 6408) (1 / 1000),
        P.cusp.count = 2 ∧
        (∀ b, frontier (P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K
            P.originalBoundaryV_BCG6K) =
          P.cuspFront_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K) ∧
        BoundaryCollarPacket.BoundaryGeometricOutput_BCG6K P.toBoundaryCollarPacket
          P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K (Empty.elim : Empty → Set _) := by
  obtain ⟨a, ha, A, hA, P, hc⟩ := exists_doubleCuspBoundaryExport.{u} K hK (1 / 6408) (1 / 1000)
    (by norm_num) le_rfl (by norm_num) le_rfl
  refine ⟨a, ha, A, hA, P, hc, fun b => P.original_frontier_cuspCore_BCG6K le_rfl b, ?_⟩
  refine P.boundaryGeometricOutput_BCG6K le_rfl (fun b => P.contMDiff_originalBoundaryU_BCG6K b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (fun b => P.original_BI_BCG6K (by norm_num) b) (fun b => P.original_BFM_BCG6K b)
    (fun b => P.original_BD_BCG6K (by norm_num) b) _ ?_
  rcases P.alternative with hprod | hsep
  · exact Or.inl hprod
  · exact Or.inr ⟨fun i j hij => (hsep i j hij).1, fun j => j.elim⟩

end DifferentialGeometry.Geometry.Collapse

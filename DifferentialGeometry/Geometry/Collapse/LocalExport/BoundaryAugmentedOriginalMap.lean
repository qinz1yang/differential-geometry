module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalBlockMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

universe u

section Encoding

def planeBlockEmbed : ℝ × ℝ →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm : (ℝ² × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ)).comp
    (planeAxis.prodMap (ContinuousLinearMap.id ℝ ℝ))

theorem planeBlockEmbed_apply (B : ℝ × ℝ) :
    planeBlockEmbed B = WithLp.toLp 2 (planeAxis B.1, B.2) :=
  rfl

theorem planeBlockEmbed_snd (B : ℝ × ℝ) : (planeBlockEmbed B).snd = B.2 :=
  rfl

theorem planeBlockEmbed_fst (B : ℝ × ℝ) : (planeBlockEmbed B).fst = planeAxis B.1 :=
  rfl

end Encoding

section Augmented

variable {ι κ : Type*} {M : Type*}

def boundaryAugmentedMap (Fint : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (B : κ → M → ℝ × ℝ)
    (p : M) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
  WithLp.toLp 2 (Sum.elim (fun i => Fint p i) (fun b => planeBlockEmbed (B b p)))

def augmentedInteriorProj (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) :=
  WithLp.toLp 2 fun i => x (Sum.inl i)

def augmentedInteriorIncl (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
  WithLp.toLp 2 (Sum.elim (fun i => y i) fun _ => 0)

variable (Fint : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (B : κ → M → ℝ × ℝ)

theorem boundaryAugmentedMap_inl (p : M) (i : ι) :
    boundaryAugmentedMap Fint B p (Sum.inl i) = Fint p i :=
  rfl

theorem boundaryAugmentedMap_boundary_block (p : M) (b : κ) :
    boundaryAugmentedMap Fint B p (Sum.inr b) = planeBlockEmbed (B b p) :=
  rfl

theorem boundaryAugmentedMap_interior_projection (p : M) :
    augmentedInteriorProj (boundaryAugmentedMap Fint B p) = Fint p :=
  rfl

theorem boundaryAugmentedMap_eq_interior_of_block_eq_zero {p : M}
    (hp : ∀ b, B b p = 0) :
    boundaryAugmentedMap Fint B p = augmentedInteriorIncl (Fint p) := by
  refine congrArg (WithLp.toLp 2) (funext fun t => ?_)
  rcases t with i | b
  · rfl
  · change planeBlockEmbed (B b p) = 0
    rw [hp b, map_zero]

theorem boundaryAugmentedMap_eq_interior_off_support [TopologicalSpace M] {p : M}
    (hp : p ∉ ⋃ b, tsupport (B b)) :
    boundaryAugmentedMap Fint B p = augmentedInteriorIncl (Fint p) := by
  refine boundaryAugmentedMap_eq_interior_of_block_eq_zero Fint B fun b => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hp (mem_iUnion.mpr ⟨b, h⟩)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

theorem contMDiff_boundaryAugmentedMap [Fintype ι] [Fintype κ]
    {Fint : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} {B : κ → M → ℝ × ℝ}
    (hF : ContMDiff I 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) ∞ Fint)
    (hB : ∀ b, ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ (B b)) :
    ContMDiff I 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ∞ (boundaryAugmentedMap Fint B) := by
  have hFpi : ContMDiff I 𝓘(ℝ, ∀ _ : ι, WithLp 2 (ℝ² × ℝ)) ∞
      (fun p i => Fint p i) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => WithLp 2 (ℝ² × ℝ) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] ∀ _ : ι, WithLp 2 (ℝ² × ℝ))).contMDiff.comp hF
  have hpi : ContMDiff I 𝓘(ℝ, ∀ _ : ι ⊕ κ, WithLp 2 (ℝ² × ℝ)) ∞
      (fun p => Sum.elim (fun i => Fint p i) (fun b => planeBlockEmbed (B b p))) := by
    refine contMDiff_pi_module_iff.2 fun t => ?_
    rcases t with i | b
    · exact contMDiff_pi_module_iff.1 hFpi i
    · exact planeBlockEmbed.contMDiff.comp (hB b)
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)).symm :
    (∀ _ : ι ⊕ κ, WithLp 2 (ℝ² × ℝ)) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)).contMDiff.comp hpi

end Augmented

section Collar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ}

namespace BoundaryCollar

variable (P : BoundaryCollar W g K A w₀ ε) (b : Fin P.cusp.count)

def collarBand : Set W.Carrier :=
  (P.cusp.collar b).toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}

def safeBand : Set W.Carrier :=
  {x | x ∈ P.collarBand b ∧ 32 ≤ P.height b x ∧ P.height b x ≤ 78}

theorem block_eq_indicator :
    P.block b = (P.collarBand b).indicator (fun x => boundaryBlock (P.height b x)) :=
  rfl

theorem block_eq_of_mem_collarBand {x : W.Carrier} (hx : x ∈ P.collarBand b) :
    P.block b x = boundaryBlock (P.height b x) :=
  indicator_of_mem hx _

theorem block_eq_zero_of_notMem_collarBand {x : W.Carrier}
    (hx : x ∉ P.collarBand b) : P.block b x = 0 :=
  indicator_of_notMem hx _

theorem isOpen_collarBand : IsOpen (P.collarBand b) :=
  (P.cusp.collar b).isOpen_image ((isOpen_lt continuous_const continuous_cusp_height).inter
    (isOpen_lt continuous_cusp_height continuous_const))
    fun p hp => cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hp.2.le

theorem block_eq_of_mem_safeBand {x : W.Carrier} (hx : x ∈ P.safeBand b) :
    P.block b x = (P.height b x, 1) := by
  rw [P.block_eq_of_mem_collarBand b hx.1, boundaryBlock,
    boundaryProfile_eq_one ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩, mul_one]

theorem cutoff_eq_one_of_mem_safeBand {x : W.Carrier} (hx : x ∈ P.safeBand b) :
    P.cutoff b x = 1 := by
  change (P.block b x).2 = 1
  rw [P.block_eq_of_mem_safeBand b hx]

theorem safeBand_subset_collarBand : P.safeBand b ⊆ P.collarBand b :=
  fun _ hx => hx.1

end BoundaryCollar

variable {ι : Type*}

def boundaryOriginalMap (P : BoundaryCollar W g K A w₀ ε)
    (Fint : W.Carrier → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) :
    W.Carrier → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ Fin P.cusp.count => ℝ²) :=
  boundaryAugmentedMap Fint P.block

variable (P : BoundaryCollar W g K A w₀ ε) (Fint : W.Carrier → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))

theorem boundaryOriginalMap_boundary_block (p : W.Carrier) (b : Fin P.cusp.count) :
    boundaryOriginalMap P Fint p (Sum.inr b) = planeBlockEmbed (P.block b p) :=
  rfl

theorem boundaryOriginalMap_safe {p : W.Carrier} {b : Fin P.cusp.count}
    (hp : p ∈ P.safeBand b) :
    boundaryOriginalMap P Fint p (Sum.inr b) =
      WithLp.toLp 2 (planeAxis (P.height b p), (1 : ℝ)) := by
  rw [boundaryOriginalMap_boundary_block, P.block_eq_of_mem_safeBand b hp]
  rfl

theorem boundaryOriginalMap_interior_projection (p : W.Carrier) :
    augmentedInteriorProj (boundaryOriginalMap P Fint p) = Fint p :=
  rfl

theorem boundaryOriginalMap_eq_interior_extension_off_collar_support {p : W.Carrier}
    (hp : p ∉ ⋃ b, tsupport (P.block b)) :
    boundaryOriginalMap P Fint p = augmentedInteriorIncl (Fint p) :=
  boundaryAugmentedMap_eq_interior_off_support Fint P.block hp

theorem boundaryOriginalMap_smooth [Fintype ι]
    (hF : ContMDiff W.model 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) ∞ Fint) :
    ContMDiff W.model 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ Fin P.cusp.count => ℝ²)) ∞
      (boundaryOriginalMap P Fint) :=
  contMDiff_boundaryAugmentedMap hF P.contMDiff_block

end Collar

section Consumer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contMDiff_extend_zero_of_tsupport_subset_distanceToBoundary
    {W : CompactCarrier.{u}} (g : SmoothRiemannianMetric W.model W.Carrier) {c : ℝ} (hc : 0 < c)
    {f : W.pieceInterior ⊤ → V}
    (hsupp : tsupport f ⊆ {x | ENNReal.ofReal c ≤ distanceToBoundary W g x})
    (hf : letI := DifferentialGeometry.Geometry.Boundary.interiorCharted W
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
    ContMDiff W.model 𝓘(ℝ, V) ∞ (Subtype.val.extend f 0) := by
  have hKc : IsClosed {y : W.Carrier | ENNReal.ofReal c ≤ distanceToBoundary W g y} :=
    (upperSemicontinuous_distanceToBoundary W g).isClosed_preimage (ENNReal.ofReal c)
  have hsub : {y : W.Carrier | ENNReal.ofReal c ≤ distanceToBoundary W g y} ⊆
      (W.pieceInterior ⊤ : Set W.Carrier) := by
    intro y hy
    rw [DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top]
    exact mem_interior_of_distanceToBoundary_pos W g
      (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) hy)
  let _ := DifferentialGeometry.Geometry.Boundary.interiorCharted W
  exact Geometrization.contMDiff_extend_zero_pieceInterior W hKc.isCompact
    (W.pieceInterior ⊤).isOpen hsub subset_rfl hsupp hf.contMDiffOn

end Consumer

end DifferentialGeometry.Geometry.Collapse

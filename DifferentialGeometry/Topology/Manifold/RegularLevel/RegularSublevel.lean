module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.Manifold.RegularLevel.RegularSublevelSlice
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold.RegularLevel

section Immersion

variable {d : ℕ} {E' H' M F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P Bd : M → Prop)
  (hP : ∀ x, P x → ∃ p : PartialDiffeomorph I ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) M
        (EuclideanHalfSpace (d + 1) × F) ∞ × ℝ,
      0 ≤ p.2 ∧ x ∈ p.1.source ∧
      (∀ y ∈ p.1.source, P y ↔ ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
      ((p.1 x).1.1 0 = p.2 ↔ Bd x))

theorem sliceChart_mem_maximalAtlas_of_modelWithCorners
    (Φ : PartialDiffeomorph I ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) M
      (EuclideanHalfSpace (d + 1) × F) ∞)
    {c : ℝ} (hc : 0 ≤ c) (hΦ : ∀ y ∈ Φ.source, P y ↔ ((Φ y).2 = 0 ∧ c ≤ (Φ y).1.1 0))
    (x₀ : {x // P x}) :
    letI := sliceChartedSpace P Bd hP
    sliceChart P Φ hc hΦ x₀ ∈ IsManifold.maximalAtlas (𝓡∂ (d + 1)) ∞ {x // P x} := by
  let _ := sliceChartedSpace P Bd hP
  have _ := slice_isManifold P Bd hP
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have hv : ContMDiffOn (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) ∞
        (fun y : {x // P x} => Φ y.1) (Subtype.val ⁻¹' Φ.source) :=
      Φ.contMDiffOn.comp (slice_contMDiff_val P Bd hP).contMDiffOn (fun y hy => hy)
    refine (contMDiffOn_sliceUnshift (d := d) c).comp (contMDiff_fst.comp_contMDiffOn hv) ?_
    intro y hy
    exact ((hΦ y.1 hy).mp y.2).2
  · intro w hw
    have hw' : (sliceShift d c w, (0 : F)) ∈ Φ.target := hw
    rw [slice_contMDiffWithinAt_iff hP le_rfl]
    have hk : ContMDiff (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) ∞
        (fun w => (sliceShift d c w, (0 : F))) :=
      (contMDiff_sliceShift hc).prodMk contMDiff_const
    have h1 : ContMDiffWithinAt (𝓡∂ (d + 1)) I ∞
        (fun w => Φ.symm (sliceShift d c w, (0 : F)))
        ((sliceChart P Φ hc hΦ x₀).target) w :=
      (Φ.symm.contMDiffOn.comp hk.contMDiffOn (fun w hw => hw)) w hw
    refine h1.congr (fun w' hw' => ?_) ?_
    · exact sliceChartInv_val P Φ hc hΦ x₀ hw'
    · exact sliceChartInv_val P Φ hc hΦ x₀ hw'

variable [I.Boundaryless] [IsManifold I ∞ M]

theorem slice_isImmersionAtOfComplement_val_of_modelWithCorners
    (L : (EuclideanSpace ℝ (Fin (d + 1)) × F) ≃L[ℝ] E') (x : {x // P x})
    (Φ : PartialDiffeomorph I ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) M
      (EuclideanHalfSpace (d + 1) × F) ∞)
    {c : ℝ} (hc : 0 ≤ c) (hΦ : ∀ y ∈ Φ.source, P y ↔ ((Φ y).2 = 0 ∧ c ≤ (Φ y).1.1 0))
    (hx : x.1 ∈ Φ.source) (hpos : ∀ y ∈ Φ.source, 0 < (Φ y).1.1 0) :
    letI := sliceChartedSpace P Bd hP
    IsImmersionAtOfComplement F (𝓡∂ (d + 1)) I ∞ (Subtype.val : {x // P x} → M) x := by
  let _ := sliceChartedSpace P Bd hP
  have hint : ∀ v : E', v ∈ interior (range I) := by
    intro v
    rw [I.range_eq_univ, interior_univ]
    exact mem_univ v
  let ψ : PartialDiffeomorph I I M H' ∞ :=
    Φ.trans ((sliceHalfSpaceProd (d := d) F).symm.trans
      ((sliceAffine L (-L (c • EuclideanSpace.single 0 1, 0))).toPartialDiffeomorph.trans
        (DifferentialGeometry.Topology.Manifold.modelInverseInterior I ∞)))
  have hψ : ∀ y ∈ Φ.source,
      ψ y = I.symm (L ((Φ y).1.1 - c • EuclideanSpace.single 0 1, (Φ y).2)) := by
    intro y _
    change I.symm (L ((Φ y).1.1, (Φ y).2) + -L (c • EuclideanSpace.single 0 1, 0)) = _
    rw [← map_neg, ← map_add]
    congr 2
    ext <;> simp [sub_eq_add_neg]
  have hψsource : ψ.source = Φ.source := by
    apply Subset.antisymm
    · intro y hy
      exact hy.1
    · intro y hy
      exact ⟨hy, hpos y hy, mem_univ _, hint _⟩
  refine IsImmersionAtOfComplement.mk_of_charts L (sliceChart P Φ hc hΦ x)
    ψ.toOpenPartialHomeomorph hx (hψsource ▸ hx)
    (sliceChart_mem_maximalAtlas_of_modelWithCorners P Bd hP Φ hc hΦ x) ?_ ?_ ?_
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact ψ.contMDiffOn
    · exact ψ.symm.contMDiffOn
  · intro y hy
    change y.1 ∈ ψ.source
    rw [hψsource]
    exact hy
  · intro y hy
    obtain ⟨hy2, hy1⟩ := hy
    set w : EuclideanHalfSpace (d + 1) := (𝓡∂ (d + 1)).symm y with hwdef
    have hw : (sliceShift d c w, (0 : F)) ∈ Φ.target := hy1
    have hwy : w.1 = y := (𝓡∂ (d + 1)).right_inv (by rwa [← ModelWithCorners.target_eq])
    have hinv : (((sliceChart P Φ hc hΦ x).extend (𝓡∂ (d + 1))).symm y : M) =
        Φ.symm (sliceShift d c w, 0) := by
      rw [OpenPartialHomeomorph.extend_coe_symm]
      exact sliceChartInv_val P Φ hc hΦ x hw
    have key : ψ (Φ.symm (sliceShift d c w, (0 : F))) = I.symm (L (y, 0)) := by
      refine (hψ _ (Φ.map_target hw)).trans ?_
      have hr : Φ (Φ.symm (sliceShift d c w, (0 : F))) = (sliceShift d c w, 0) :=
        Φ.right_inv hw
      erw [hr]
      congr 2
      refine Prod.ext ?_ rfl
      change (sliceShift d c w).1 - c • EuclideanSpace.single 0 1 = y
      rw [sliceShift_val hc w, hwy, add_sub_cancel_right]
    change I (ψ (((sliceChart P Φ hc hΦ x).extend (𝓡∂ (d + 1))).symm y : M)) = L (y, 0)
    rw [hinv, key]
    exact I.right_inv (interior_subset (hint _))

end Immersion

section Sublevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {d : ℕ}

theorem regularSublevel_isImmersionAt_of_chart
    (hdim : Module.finrank ℝ E = d + 1 + Module.finrank ℝ G)
    {Ψ : M → G} (hΨ : ContMDiff I 𝓘(ℝ, G) ∞ Ψ)
    {B : M → ℝ} (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hreg : ∀ x, Ψ x = 0 → 0 ≤ B x → Surjective (mfderiv I 𝓘(ℝ, G) Ψ x))
    (hregb : ∀ x, Ψ x = 0 → B x = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (Ψ y, B y)) x))
    (x : {x : M // Ψ x = 0 ∧ 0 ≤ B x})
    (Φ : PartialDiffeomorph I ((𝓡∂ (d + 1)).prod 𝓘(ℝ, G)) M
      (EuclideanHalfSpace (d + 1) × G) ∞)
    {c : ℝ} (hc : 0 ≤ c)
    (hΦ : ∀ y ∈ Φ.source, (Ψ y = 0 ∧ 0 ≤ B y) ↔ ((Φ y).2 = 0 ∧ c ≤ (Φ y).1.1 0))
    (hx : x.1 ∈ Φ.source) (hxpos : 0 < (Φ x.1).1.1 0) :
    letI := regularSublevelChartedSpace hdim hΨ hB hreg hregb
    IsImmersionAtOfComplement G (𝓡∂ (d + 1)) I ∞
      (Subtype.val : {x : M // Ψ x = 0 ∧ 0 ≤ B x} → M) x := by
  let _ := regularSublevelChartedSpace hdim hΨ hB hreg hregb
  let L : (EuclideanSpace ℝ (Fin (d + 1)) × G) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq
      (by rw [Module.finrank_prod, finrank_euclideanSpace_fin, hdim])
  have hcoord : Continuous fun q : EuclideanHalfSpace (d + 1) × G => q.1.1 0 := by fun_prop
  have hopen : IsOpen (Φ.source ∩ {y | 0 < (Φ y).1.1 0}) :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source
      (isOpen_lt continuous_const hcoord)
  let Φ' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ
    (Φ.source ∩ {y | 0 < (Φ y).1.1 0}) hopen
  have hsrc : Φ'.source = Φ.source ∩ (Φ.source ∩ {y | 0 < (Φ y).1.1 0}) := rfl
  exact slice_isImmersionAtOfComplement_val_of_modelWithCorners (fun x => Ψ x = 0 ∧ 0 ≤ B x) (fun x => B x = 0)
    (regularSublevel_sliceCharts hdim hΨ hB hreg hregb) L x Φ' hc
    (fun y hy => hΦ y (by rw [hsrc] at hy; exact hy.1))
    (by rw [hsrc]; exact ⟨hx, hx, hxpos⟩)
    (fun y hy => by rw [hsrc] at hy; exact hy.2.2)

theorem regularSublevel_isSmoothEmbedding_val
    (hdim : Module.finrank ℝ E = d + 1 + Module.finrank ℝ G)
    {Ψ : M → G} (hΨ : ContMDiff I 𝓘(ℝ, G) ∞ Ψ)
    {B : M → ℝ} (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hreg : ∀ x, Ψ x = 0 → 0 ≤ B x → Surjective (mfderiv I 𝓘(ℝ, G) Ψ x))
    (hregb : ∀ x, Ψ x = 0 → B x = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (Ψ y, B y)) x)) :
    letI := regularSublevelChartedSpace hdim hΨ hB hreg hregb
    IsSmoothEmbedding (𝓡∂ (d + 1)) I ∞
      (Subtype.val : {x : M // Ψ x = 0 ∧ 0 ≤ B x} → M) := by
  let _ := regularSublevelChartedSpace hdim hΨ hB hreg hregb
  refine ⟨IsImmersionOfComplement.isImmersion (F := G) (fun x => ?_),
    Topology.IsEmbedding.subtypeVal⟩
  have hint : I.IsInteriorPoint x.1 := BoundarylessManifold.isInteriorPoint
  rcases x.2.2.eq_or_lt with h0 | hpos
  · obtain ⟨Φ, hxΦ, hΦ1, hΦ⟩ := exists_sliceChart_of_zero hdim hΨ hB hint h0.symm
      (hregb x.1 x.2.1 h0.symm)
    exact regularSublevel_isImmersionAt_of_chart hdim hΨ hB hreg hregb x Φ zero_le_one hΦ
      hxΦ (by rw [hΦ1]; exact one_pos)
  · obtain ⟨Φ, hxΦ, hΦpos, hΦ⟩ := exists_sliceChart_of_pos hdim hΨ hB hint hpos
      (hreg x.1 x.2.1 x.2.2)
    exact regularSublevel_isImmersionAt_of_chart hdim hΨ hB hreg hregb x Φ le_rfl hΦ hxΦ
      (hΦpos x.1 hxΦ)

theorem isBoundaryPoint_iff_of_range_eq_regularSublevel
    (hdim : Module.finrank ℝ E = d + 1 + Module.finrank ℝ G)
    {Ψ : M → G} (hΨ : ContMDiff I 𝓘(ℝ, G) ∞ Ψ)
    {B : M → ℝ} (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hreg : ∀ x, Ψ x = 0 → 0 ≤ B x → Surjective (mfderiv I 𝓘(ℝ, G) Ψ x))
    (hregb : ∀ x, Ψ x = 0 → B x = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (Ψ y, B y)) x))
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d + 1)) X]
    {D : X → M}
    (hD : IsSmoothEmbedding (𝓡∂ (d + 1)) I ∞ D)
    (hDr : range D = {y | Ψ y = 0 ∧ 0 ≤ B y}) {x : X} :
    (𝓡∂ (d + 1)).IsBoundaryPoint x ↔ B (D x) = 0 := by
  let _ := regularSublevelChartedSpace hdim hΨ hB hreg hregb
  have _ := regularSublevel_isManifold hdim hΨ hB hreg hregb
  have hs := regularSublevel_isSmoothEmbedding_val hdim hΨ hB hreg hregb
  have hr : range D = range (Subtype.val : {x : M // Ψ x = 0 ∧ 0 ≤ B x} → M) := by
    rw [hDr, Subtype.range_coe_subtype]
  let e := hD.diffeomorphOfRangeEq hs hr
  have hDx : D x = (e x).1 := (hD.comp_diffeomorphOfRangeEq hs hr x).symm
  rw [((e.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)),
    regularSublevel_isBoundaryPoint_iff hdim hΨ hB hreg hregb, hDx]

end Sublevel

end DifferentialGeometry.Manifold.RegularLevel

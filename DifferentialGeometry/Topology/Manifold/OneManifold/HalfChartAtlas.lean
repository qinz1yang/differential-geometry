module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Topology.Manifold.OneManifold.HalfChart
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold.OneManifold

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure HalfChart (Bs T : Set H) where
  L : H →L[ℝ] ℝ
  κ : ℝ
  π : ℝ → H
  W : Set ℝ
  V : Set ℝ
  O : Set H
  isOpen_W : IsOpen W
  isOpen_V : IsOpen V
  V_subset : V ⊆ W
  smooth : ContDiffOn ℝ ∞ π W
  coord : ∀ t ∈ W, L (π t) + κ = t
  mem : ∀ t ∈ W, π t ∈ Bs
  relOpen : ∃ G : Set H, IsOpen G ∧ G ∩ Bs = π '' W
  isOpen_O : IsOpen O
  inter_eq : T ∩ O = π '' (V ∩ Ici 0)

namespace HalfChart

variable {Bs T : Set H} (d : Topology.HalfChart Bs T)

theorem exists_param {z : H} (hzT : z ∈ T) (hzO : z ∈ d.O) :
    d.L z + d.κ ∈ d.V ∩ Ici 0 ∧ d.π (d.L z + d.κ) = z := by
  have hz : z ∈ d.π '' (d.V ∩ Ici 0) := d.inter_eq ▸ ⟨hzT, hzO⟩
  obtain ⟨t, ht, rfl⟩ := hz
  rw [d.coord t (d.V_subset ht.1)]
  exact ⟨ht, rfl⟩

theorem coord_nonneg {z : H} (hzT : z ∈ T) (hzO : z ∈ d.O) : 0 ≤ d.L z + d.κ :=
  (d.exists_param hzT hzO).1.2

theorem mem_base {z : H} (hzT : z ∈ T) (hzO : z ∈ d.O) : z ∈ Bs := by
  obtain ⟨ht, hz⟩ := d.exists_param hzT hzO
  rw [← hz]
  exact d.mem _ (d.V_subset ht.1)

theorem continuousOn_π : ContinuousOn d.π d.W := d.smooth.continuousOn

theorem injOn_π : InjOn d.π d.W := fun s hs t ht hst => by
  rw [← d.coord s hs, ← d.coord t ht, hst]

open scoped Classical in
def invF (y₀ : T) (x : EuclideanHalfSpace 1) : T :=
  if h : d.π (x.val 0) ∈ T then ⟨d.π (x.val 0), h⟩ else y₀

theorem π_mem_of_target {x : EuclideanHalfSpace 1} (hx : x.val 0 ∈ d.V) :
    d.π (x.val 0) ∈ T ∩ d.O :=
  d.inter_eq ▸ ⟨x.val 0, ⟨hx, x.2⟩, rfl⟩

def toChart (y₀ : T) : OpenPartialHomeomorph T (EuclideanHalfSpace 1) where
  toFun z := halfPt (d.L z + d.κ)
  invFun := d.invF y₀
  source := Subtype.val ⁻¹' d.O
  target := {x | x.val 0 ∈ d.V}
  map_source' := by
    intro z hz
    have h := d.exists_param z.2 hz
    change (halfPt (d.L z + d.κ)).val 0 ∈ d.V
    have hval : (halfPt (d.L z + d.κ)).val 0 = d.L z + d.κ := by
      simp [halfPt, max_eq_left h.1.2]
    rw [hval]
    exact h.1.1
  map_target' := by
    intro x hx
    have hmem := d.π_mem_of_target hx
    change ((d.invF y₀ x : T) : H) ∈ d.O
    have hinv : ((d.invF y₀ x : T) : H) = d.π (x.val 0) := by
      unfold invF
      rw [dite_eq_left hmem.1]
    rw [hinv]
    exact hmem.2
  left_inv' := by
    intro z hz
    have h := d.exists_param z.2 hz
    have hv : (halfPt (d.L z + d.κ)).val 0 = d.L z + d.κ := by
      simp [halfPt, max_eq_left h.1.2]
    apply Subtype.ext
    have hinv : ((d.invF y₀ (halfPt (d.L z + d.κ)) : T) : H) =
        d.π ((halfPt (d.L z + d.κ)).val 0) := by
      unfold invF
      rw [dite_eq_left (by rw [hv, h.2]; exact z.2)]
    rw [hinv, hv, h.2]
  right_inv' := by
    intro x hx
    have hmem := d.π_mem_of_target hx
    change halfPt (d.L ((d.invF y₀ x : T) : H) + d.κ) = x
    have hinv : ((d.invF y₀ x : T) : H) = d.π (x.val 0) := by
      unfold invF
      rw [dite_eq_left hmem.1]
    rw [hinv, d.coord _ (d.V_subset hx)]
    exact halfPt_coord x
  open_source := d.isOpen_O.preimage continuous_subtype_val
  open_target := d.isOpen_V.preimage continuous_coord
  continuousOn_toFun :=
    (continuous_halfPt.comp ((d.L.continuous.comp continuous_subtype_val).add
      continuous_const)).continuousOn
  continuousOn_invFun := by
    refine Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr ?_
    have hc : ContinuousOn (fun x : EuclideanHalfSpace 1 => d.π (x.val 0)) {x | x.val 0 ∈ d.V} :=
      d.continuousOn_π.comp continuous_coord.continuousOn fun x hx => d.V_subset hx
    refine hc.congr fun x hx => ?_
    have hinv : ((d.invF y₀ x : T) : H) = d.π (x.val 0) := by
      unfold invF
      rw [dite_eq_left (d.π_mem_of_target hx).1]
    exact hinv

@[simp] theorem toChart_apply (y₀ : T) (z : T) :
    d.toChart y₀ z = halfPt (d.L z + d.κ) := rfl

theorem toChart_source (y₀ : T) :
    (d.toChart y₀).source = Subtype.val ⁻¹' d.O := rfl

theorem toChart_target (y₀ : T) :
    (d.toChart y₀).target = {x | x.val 0 ∈ d.V} := rfl

theorem toChart_symm_apply_val (y₀ : T) {x : EuclideanHalfSpace 1}
    (hx : x ∈ (d.toChart y₀).target) : (((d.toChart y₀).symm x : T) : H) = d.π (x.val 0) := by
  change ((d.invF y₀ x : T) : H) = d.π (x.val 0)
  unfold invF
  rw [dite_eq_left (d.π_mem_of_target hx).1]

theorem mem_relInterior_of_pos {z : H} (hzT : z ∈ T) (hzO : z ∈ d.O)
    (hpos : 0 < d.L z + d.κ) :
    z ∈ Subtype.val '' interior (Subtype.val ⁻¹' T : Set Bs) := by
  obtain ⟨ht, hz⟩ := d.exists_param hzT hzO
  obtain ⟨G, hG, hGB⟩ := d.relOpen
  set J : Set ℝ := d.V ∩ Ioi 0 with hJ
  refine mem_image_interior_preimage_val_iff.mpr ⟨d.mem_base hzT hzO,
    G ∩ (fun w => d.L w + d.κ) ⁻¹' J,
    hG.inter ((d.isOpen_V.inter isOpen_Ioi).preimage (d.L.continuous.add continuous_const)),
    ⟨?_, ht.1, hpos⟩, ?_⟩
  · have : z ∈ G ∩ Bs := hGB ▸ ⟨_, d.V_subset ht.1, hz⟩
    exact this.1
  · rintro w ⟨⟨hwG, hwJ⟩, hwB⟩
    obtain ⟨s, hs, rfl⟩ : w ∈ d.π '' d.W := hGB ▸ ⟨hwG, hwB⟩
    have hcs : d.L (d.π s) + d.κ = s := d.coord s hs
    have hsJ : s ∈ J := hcs ▸ hwJ
    have : d.π s ∈ T ∩ d.O := d.inter_eq ▸ ⟨s, ⟨hsJ.1, mem_Ici.mpr (le_of_lt hsJ.2)⟩, rfl⟩
    exact this.1

theorem not_mem_relInterior_of_eq_zero {z : H} (hzT : z ∈ T) (hzO : z ∈ d.O)
    (hzero : d.L z + d.κ = 0) :
    z ∉ Subtype.val '' interior (Subtype.val ⁻¹' T : Set Bs) := by
  intro hz
  obtain ⟨-, G, hG, hzG, hGT⟩ := mem_image_interior_preimage_val_iff.mp hz
  obtain ⟨ht, hπ⟩ := d.exists_param hzT hzO
  rw [hzero] at ht hπ
  have hW : d.W ∈ 𝓝 (0 : ℝ) := d.isOpen_W.mem_nhds (d.V_subset ht.1)
  have hcont : ContinuousAt d.π 0 := d.continuousOn_π.continuousAt hW
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), d.π s ∈ G ∩ d.O :=
    hcont.preimage_mem_nhds ((hG.inter d.isOpen_O).mem_nhds (hπ ▸ ⟨hzG, hzO⟩))
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ d.W := hW
  have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), (d.π s ∈ G ∩ d.O ∧ s ∈ d.W) ∧ s < 0 :=
    ((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨s, ⟨hsGO, hsW⟩, hs0⟩ := hev.exists
  have hsT : d.π s ∈ T := hGT ⟨hsGO.1, d.mem s hsW⟩
  obtain ⟨r, hr, hrs⟩ : d.π s ∈ d.π '' (d.V ∩ Ici 0) := d.inter_eq ▸ ⟨hsT, hsGO.2⟩
  have : r = s := d.injOn_π (d.V_subset hr.1) hsW hrs
  exact absurd (this ▸ hr.2 : (0 : ℝ) ≤ s) (not_le.mpr hs0)

theorem val_symm_of_mem_range {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ range (𝓡∂ 1)) :
    ((𝓡∂ 1).symm x).val = x := by
  obtain ⟨p, rfl⟩ := hx
  rw [ModelWithCorners.left_inv]
  rfl

theorem contDiffOn_π_comp :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) => d.π (x 0)) {x | x 0 ∈ d.W} :=
  d.smooth.comp (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffOn
    fun _ hx => hx

theorem contDiffOn_transition (d' : HalfChart Bs T) (y₀ y₀' : T) :
    ContDiffOn ℝ ∞ ((𝓡∂ 1) ∘ ((d.toChart y₀).symm ≫ₕ d'.toChart y₀') ∘ (𝓡∂ 1).symm)
      ((𝓡∂ 1).symm ⁻¹' ((d.toChart y₀).symm ≫ₕ d'.toChart y₀').source ∩ range (𝓡∂ 1)) := by
  have hsingle : ContDiff ℝ ∞ (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r) := by
    have h : (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r) =
        fun r => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext r
      ext i
      fin_cases i
      simp
    rw [h]
    exact contDiff_id.smul contDiff_const
  have hg : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single (0 : Fin 1) (d'.L (d.π (x 0)) + d'.κ))
      {x | x 0 ∈ d.W} :=
    hsingle.comp_contDiffOn ((d'.L.contDiff.comp_contDiffOn d.contDiffOn_π_comp).add
      contDiffOn_const)
  refine (hg.mono ?_).congr ?_
  · rintro x ⟨hx, hxr⟩
    have h1 : ((𝓡∂ 1).symm x).val 0 ∈ d.V := hx.1
    rw [val_symm_of_mem_range hxr] at h1
    exact d.V_subset h1
  · rintro x ⟨hx, hxr⟩
    have hval := val_symm_of_mem_range hxr
    have htgt : (𝓡∂ 1).symm x ∈ (d.toChart y₀).target := hx.1
    have hz := d.toChart_symm_apply_val y₀ htgt
    rw [hval] at hz
    have hzO : (((d.toChart y₀).symm ((𝓡∂ 1).symm x) : T) : H) ∈ d'.O := hx.2
    have hnn := d'.coord_nonneg ((d.toChart y₀).symm ((𝓡∂ 1).symm x)).2 hzO
    rw [hz] at hnn
    change (𝓡∂ 1) (halfPt (d'.L (((d.toChart y₀).symm ((𝓡∂ 1).symm x) : T) : H) + d'.κ)) = _
    have hmodel : (𝓡∂ 1) (halfPt (d'.L (d.π (x 0)) + d'.κ)) =
        EuclideanSpace.single 0 (d'.L (d.π (x 0)) + d'.κ) := by
      rw [modelWithCornersEuclideanHalfSpace_apply]
      change EuclideanSpace.single 0 (max (d'.L (d.π (x 0)) + d'.κ) 0) =
        EuclideanSpace.single 0 (d'.L (d.π (x 0)) + d'.κ)
      rw [max_eq_left hnn]
    rw [hz, hmodel]

theorem toChart_val_zero (y₀ : T) {z : T} (hz : (z : H) ∈ d.O) :
    (d.toChart y₀ z).val 0 = d.L z + d.κ := by
  change (halfPt (d.L z + d.κ)).val 0 = d.L z + d.κ
  simp [halfPt, max_eq_left (d.coord_nonneg z.2 hz)]

end HalfChart

structure HalfChartCover (Bs T : Set H) where
  chart : T → HalfChart Bs T
  mem : ∀ y : T, (y : H) ∈ (chart y).O

namespace HalfChartCover

variable {Bs T : Set H} (A : Topology.HalfChartCover Bs T)

theorem subset_base (A : HalfChartCover Bs T) : T ⊆ Bs := fun y hy =>
  (A.chart ⟨y, hy⟩).mem_base hy (A.mem ⟨y, hy⟩)

abbrev chartedSpace : ChartedSpace (EuclideanHalfSpace 1) T where
  atlas := range fun y : T => (A.chart y).toChart y
  chartAt y := (A.chart y).toChart y
  mem_chart_source y := A.mem y
  chart_mem_atlas y := ⟨y, rfl⟩

theorem mem_atlas :
    letI := A.chartedSpace
    ∀ e ∈ atlas (EuclideanHalfSpace 1) T, ∃ (d : HalfChart Bs T) (y₀ : T), e = d.toChart y₀ := by
  rintro e ⟨y, rfl⟩
  exact ⟨A.chart y, y, rfl⟩

end HalfChartCover

section Atlas

variable {Bs T : Set H} [ChartedSpace (EuclideanHalfSpace 1) T]

theorem isManifold_of_halfCharts
    (hA : ∀ e ∈ atlas (EuclideanHalfSpace 1) T, ∃ (d : HalfChart Bs T) (y₀ : T),
      e = d.toChart y₀) :
    IsManifold (𝓡∂ 1) ∞ T := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨d, y₀, rfl⟩ := hA e he
  obtain ⟨d', y₀', rfl⟩ := hA e' he'
  exact d.contDiffOn_transition d' y₀ y₀'

theorem val_comp_extChartAt_symm {d : HalfChart Bs T} {y₀ y : T}
    (he : chartAt (EuclideanHalfSpace 1) y = d.toChart y₀) :
    (fun x => (((extChartAt (𝓡∂ 1) y).symm x : T) : H)) =ᶠ[𝓝[range (𝓡∂ 1)] (extChartAt (𝓡∂ 1) y y)]
      fun x => d.π (x 0) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 1) y] with x hx
  rw [extChartAt_target] at hx
  have hval := HalfChart.val_symm_of_mem_range hx.2
  have htgt : (𝓡∂ 1).symm x ∈ (d.toChart y₀).target := by
    have h := hx.1
    rw [he] at h
    exact h
  rw [extChartAt_coe_symm, Function.comp_apply, he, d.toChart_symm_apply_val y₀ htgt, hval]

theorem extChartAt_self_mem {d : HalfChart Bs T} {y₀ y : T}
    (he : chartAt (EuclideanHalfSpace 1) y = d.toChart y₀) :
    (extChartAt (𝓡∂ 1) y y) 0 ∈ d.V ∧ d.π ((extChartAt (𝓡∂ 1) y y) 0) = y := by
  have hyO : (y : H) ∈ d.O := by
    have h := mem_chart_source (EuclideanHalfSpace 1) y
    rw [he] at h
    exact h
  have h0 : (extChartAt (𝓡∂ 1) y y) 0 = d.L y + d.κ := by
    rw [extChartAt_coe, Function.comp_apply, he]
    exact d.toChart_val_zero y₀ hyO
  rw [h0]
  exact ⟨(d.exists_param y.2 hyO).1.1, (d.exists_param y.2 hyO).2⟩

variable [IsManifold (𝓡∂ 1) ∞ T]

theorem isInteriorPoint_iff
    (hA : ∀ e ∈ atlas (EuclideanHalfSpace 1) T, ∃ (d : HalfChart Bs T) (y₀ : T),
      e = d.toChart y₀) {y : T} :
    (𝓡∂ 1).IsInteriorPoint y ↔ (y : H) ∈ Subtype.val '' interior (Subtype.val ⁻¹' T : Set Bs) := by
  obtain ⟨d, y₀, he⟩ := hA _ (chart_mem_atlas (EuclideanHalfSpace 1) y)
  have hyO : (y : H) ∈ d.O := by
    have h := mem_chart_source (EuclideanHalfSpace 1) y
    rw [he] at h
    exact h
  rw [isInteriorPoint_iff_coord_pos (chart_mem_atlas (EuclideanHalfSpace 1) y)
    (mem_chart_source (EuclideanHalfSpace 1) y), he, d.toChart_val_zero y₀ hyO]
  constructor
  · exact d.mem_relInterior_of_pos y.2 hyO
  · intro hy
    by_contra hle
    exact d.not_mem_relInterior_of_eq_zero y.2 hyO
      (le_antisymm (not_lt.mp hle) (d.coord_nonneg y.2 hyO)) hy

omit [IsManifold (𝓡∂ 1) ∞ T] in
theorem contMDiff_val
    (hA : ∀ e ∈ atlas (EuclideanHalfSpace 1) T, ∃ (d : HalfChart Bs T) (y₀ : T),
      e = d.toChart y₀) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, H) ∞ (Subtype.val : T → H) := by
  intro y
  obtain ⟨d, y₀, he⟩ := hA _ (chart_mem_atlas (EuclideanHalfSpace 1) y)
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  have hmem := (extChartAt_self_mem he).1
  have hg : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) => d.π (x 0)) (extChartAt (𝓡∂ 1) y y) :=
    d.contDiffOn_π_comp.contDiffAt
      ((d.isOpen_W.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous).mem_nhds
        (d.V_subset hmem))
  exact hg.contDiffWithinAt.congr_of_eventuallyEq (val_comp_extChartAt_symm he)
    ((val_comp_extChartAt_symm he).self_of_nhdsWithin
      (extChartAt_target_subset_range y (mem_extChartAt_target y)))

omit [IsManifold (𝓡∂ 1) ∞ T] in
theorem mfderiv_val_injective
    (hA : ∀ e ∈ atlas (EuclideanHalfSpace 1) T, ∃ (d : HalfChart Bs T) (y₀ : T),
      e = d.toChart y₀) (y : T) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, H) (Subtype.val : T → H) y) := by
  obtain ⟨d, y₀, he⟩ := hA _ (chart_mem_atlas (EuclideanHalfSpace 1) y)
  have hmem := (extChartAt_self_mem he).1
  set p₀ := extChartAt (𝓡∂ 1) y y with hp₀
  set c := p₀ 0 with hc
  have hW : d.W ∈ 𝓝 c := d.isOpen_W.mem_nhds (d.V_subset hmem)
  have hπd : HasDerivAt d.π (deriv d.π c) c :=
    ((d.smooth.contDiffAt hW).differentiableAt (by simp)).hasDerivAt
  have hL : d.L (deriv d.π c) = 1 := by
    have h1 : HasDerivAt (fun t => d.L (d.π t) + d.κ) (d.L (deriv d.π c)) c :=
      (d.L.hasFDerivAt.comp_hasDerivAt c hπd).add_const d.κ
    have h2 : HasDerivAt (fun t => d.L (d.π t) + d.κ) 1 c :=
      (hasDerivAt_id c).congr_of_eventuallyEq (by filter_upwards [hW] with t ht using d.coord t ht)
    exact h1.unique h2
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => d.π (x 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv d.π c)).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) p₀ :=
    hπd.hasFDerivAt.comp p₀
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := p₀))
  have hmd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, H) (Subtype.val : T → H) y :=
    ((contMDiff_val hA) y).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, H) y (Subtype.val : T → H) =ᶠ[𝓝[range (𝓡∂ 1)] p₀]
      fun x => d.π (x 0) := by
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
    exact val_comp_extChartAt_symm he
  have hp₀r : p₀ ∈ range (𝓡∂ 1) := extChartAt_target_subset_range y (mem_extChartAt_target y)
  have hfd : mfderiv (𝓡∂ 1) 𝓘(ℝ, H) (Subtype.val : T → H) y =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv d.π c)).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    rw [hmd.mfderiv_abuse, hw.fderivWithin_eq (hw.self_of_nhdsWithin hp₀r)]
    obtain ⟨q, hq⟩ := hp₀r
    exact hg.hasFDerivWithinAt.fderivWithin (hq ▸ (𝓡∂ 1).uniqueDiffWithinAt_image)
  have hD : ∀ u : EuclideanSpace ℝ (Fin 1),
      d.L (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv d.π c)).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) u) = u 0 := by
    intro u
    change d.L ((u 0) • deriv d.π c) = u 0
    rw [map_smul, hL, smul_eq_mul, mul_one]
  intro v w hvw
  rw [hfd] at hvw
  have h' := congrArg d.L hvw
  let v' : EuclideanSpace ℝ (Fin 1) := v
  let w' : EuclideanSpace ℝ (Fin 1) := w
  have e : v' 0 = w' 0 := (hD v').symm.trans (h'.trans (hD w'))
  exact (val_eq_single v').trans ((congrArg _ e).trans (val_eq_single w').symm)

end Atlas

end DifferentialGeometry.Topology

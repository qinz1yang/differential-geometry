module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Analysis.Calculus.CutoffExtension
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_regular_extension_agree (W : CompactCarrier.{u})
    (U : TopologicalSpace.Opens W.Carrier) (hU : (U : Set W.Carrier) ⊆ W.interior)
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hK : IsCompact {x | x ∈ U ∧ f x ≤ c}) :
    ∃ F : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x, F x = c → mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      (∀ x, F x = c → x ∈ W.interior) ∧
      (∀ x, F x ≤ c ↔ (x ∈ U ∧ f x ≤ c)) ∧
      (∀ x, F x = c ↔ (x ∈ U ∧ f x = c)) ∧
      ∀ x, x ∈ U → f x ≤ c → F =ᶠ[𝓝 x] f := by
  obtain ⟨F, hFs, hregF, hle, hFK⟩ :=
    DifferentialGeometry.Analysis.exists_contMDiff_regularLevel_extension
      (I := W.model) U hU f c hf hreg hK
  refine ⟨F, hFs, hregF, ?_, hle, ?_, hFK⟩
  · intro x hx
    exact hU ((hle x).mp hx.le).1
  · intro x
    constructor
    · intro hx
      obtain ⟨hxU, hfxle⟩ := (hle x).mp hx.le
      exact ⟨hxU, (hFK x hxU hfxle).self_of_nhds.symm.trans hx⟩
    · rintro ⟨hxU, hfxc⟩
      exact (hFK x hxU hfxc.le).self_of_nhds.trans hfxc

namespace Decomposition

namespace EdgeBundle

variable {W : CompactCarrier.{u}} (P : EdgeBundle W)

open Classical in
def heightExt : W.Carrier → ℝ := fun x =>
  if hx : x ∈ P.source then P.height ⟨x, hx⟩ else 0

theorem heightExt_apply (y : P.source) : P.heightExt y = P.height y := by
  simp [heightExt, y.2]

theorem heightExt_comp_val :
    P.heightExt ∘ (Subtype.val : P.source → W.Carrier) = P.height :=
  funext P.heightExt_apply

def overOpen (B : Set P.Base) (hB : IsOpen B) : TopologicalSpace.Opens W.Carrier :=
  ⟨Subtype.val '' (P.proj ⁻¹' B),
    P.source.isOpenEmbedding'.isOpenMap _ (hB.preimage P.proj.continuous)⟩

variable {P}

theorem mem_overOpen {B : Set P.Base} {hB : IsOpen B} {x : W.Carrier} :
    x ∈ P.overOpen B hB ↔ ∃ h : x ∈ P.source, P.proj ⟨x, h⟩ ∈ B := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem overOpen_subset_interior (B : Set P.Base) (hB : IsOpen B) :
    (P.overOpen B hB : Set W.Carrier) ⊆ W.interior := fun _ hx =>
  P.source_interior (mem_overOpen.mp hx).1

theorem contMDiffOn_heightExt :
    ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ P.heightExt P.source := by
  intro x hx
  have h : ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun y : P.source => P.heightExt y) ⟨x, hx⟩ := by
    have := P.height_smooth (⟨x, hx⟩ : P.source)
    rwa [← P.heightExt_comp_val] at this
  exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt

theorem mfderiv_heightExt (y : P.source) :
    mfderiv W.model 𝓘(ℝ, ℝ) P.heightExt y = mfderiv W.model 𝓘(ℝ, ℝ) P.height y := by
  have h := DifferentialGeometry.mfderiv_restrict_open (I := W.model) (J := 𝓘(ℝ, ℝ)) P.heightExt
    P.source y
  rw [show (fun z : P.source => P.heightExt z) = P.height from P.heightExt_comp_val] at h
  exact h.symm

theorem heightExt_regular {x : W.Carrier} (hx : x ∈ P.source)
    (h0 : P.heightExt x = P.level) :
    mfderiv W.model 𝓘(ℝ, ℝ) P.heightExt x ≠ 0 := by
  intro hzero
  let y : P.source := ⟨x, hx⟩
  have hy : P.height y = P.level := (P.heightExt_apply y).symm.trans h0
  obtain ⟨v, hv⟩ := P.rank_two y hy
    (show TangentSpace (𝓡 1) (P.proj y) × TangentSpace 𝓘(ℝ, ℝ) (P.height y) from (0, 1))
  have h1 : mfderiv W.model 𝓘(ℝ, ℝ) P.height y v = 1 := congrArg Prod.snd hv
  have h2 := mfderiv_heightExt (P := P) y
  rw [show ((y : P.source) : W.Carrier) = x from rfl, hzero] at h2
  have h3 : mfderiv W.model 𝓘(ℝ, ℝ) P.height y v = 0 := by
    rw [← h2]
    rfl
  have h4 : (1 : ℝ) = 0 := h1.symm.trans h3
  exact one_ne_zero h4

theorem isCompact_sublevel {B : Set P.Base} (hB : IsOpen B) (hBk : IsCompact B) :
    IsCompact {x | x ∈ P.overOpen B hB ∧ P.heightExt x ≤ P.level} := by
  have h := P.proper B hBk
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hle⟩
    obtain ⟨hs, hb⟩ := mem_overOpen.mp hx
    exact ⟨⟨x, hs⟩, ⟨hb, (P.heightExt_apply ⟨x, hs⟩).symm.trans_le hle⟩, rfl⟩
  · rintro ⟨y, ⟨hb, hle⟩, rfl⟩
    exact ⟨mem_overOpen.mpr ⟨y.2, hb⟩, by rwa [heightExt_apply]⟩

variable (P) in
theorem exists_sublevelExt {B : Set P.Base} (hB : IsOpen B) (hBk : IsCompact B) :
    ∃ F : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x, F x = P.level → mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      (∀ x, F x = P.level → x ∈ W.interior) ∧
      (∀ x, F x ≤ P.level ↔ (x ∈ P.overOpen B hB ∧ P.heightExt x ≤ P.level)) ∧
      (∀ x, F x = P.level ↔ (x ∈ P.overOpen B hB ∧ P.heightExt x = P.level)) ∧
      ∀ x, x ∈ P.overOpen B hB → P.heightExt x ≤ P.level →
        F =ᶠ[𝓝 x] P.heightExt :=
  exists_regular_extension_agree W (P.overOpen B hB) (overOpen_subset_interior B hB)
    P.heightExt P.level
    (P.contMDiffOn_heightExt.mono fun _ hx => (mem_overOpen.mp hx).1)
    (fun _ hx h0 => heightExt_regular (mem_overOpen.mp hx).1 h0)
    (isCompact_sublevel hB hBk)

variable (P) in
def sublevelFn {B : Set P.Base} (hB : IsOpen B) (hBk : IsCompact B) : W.Carrier → ℝ :=
  Classical.choose (P.exists_sublevelExt hB hBk)

section Spec

variable {B : Set P.Base} {hB : IsOpen B} {hBk : IsCompact B}

theorem contMDiff_sublevelFn :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (P.sublevelFn hB hBk) :=
  (Classical.choose_spec (P.exists_sublevelExt hB hBk)).1

theorem sublevelFn_regular (x : W.Carrier) (h : P.sublevelFn hB hBk x = P.level) :
    mfderiv W.model 𝓘(ℝ, ℝ) (P.sublevelFn hB hBk) x ≠ 0 :=
  (Classical.choose_spec (P.exists_sublevelExt hB hBk)).2.1 x h

theorem sublevelFn_interior (x : W.Carrier) (h : P.sublevelFn hB hBk x = P.level) :
    x ∈ W.interior :=
  (Classical.choose_spec (P.exists_sublevelExt hB hBk)).2.2.1 x h

theorem sublevelFn_le_iff {x : W.Carrier} :
    P.sublevelFn hB hBk x ≤ P.level ↔
      (x ∈ P.overOpen B hB ∧ P.heightExt x ≤ P.level) :=
  (Classical.choose_spec (P.exists_sublevelExt hB hBk)).2.2.2.1 x

theorem sublevelFn_eq_iff {x : W.Carrier} :
    P.sublevelFn hB hBk x = P.level ↔
      (x ∈ P.overOpen B hB ∧ P.heightExt x = P.level) :=
  (Classical.choose_spec (P.exists_sublevelExt hB hBk)).2.2.2.2.1 x

theorem sublevelFn_eventuallyEq {x : W.Carrier} (hx : x ∈ P.overOpen B hB)
    (hle : P.heightExt x ≤ P.level) :
    P.sublevelFn hB hBk =ᶠ[𝓝 x] P.heightExt :=
  (Classical.choose_spec (P.exists_sublevelExt hB hBk)).2.2.2.2.2 x hx hle

end Spec

variable (P) in
abbrev Total {B : Set P.Base} (hB : IsOpen B) (hBk : IsCompact B) : Type u :=
  {x : W.Carrier // P.sublevelFn hB hBk x ≤ P.level}

section Total

variable {B : Set P.Base} {hB : IsOpen B} {hBk : IsCompact B}

instance totalCharts : ChartedSpace (EuclideanHalfSpace 3) (P.Total hB hBk) :=
  carrierSublevelChartedSpace W (P.sublevelFn hB hBk) P.level
    P.contMDiff_sublevelFn P.sublevelFn_regular P.sublevelFn_interior

instance totalManifold : IsManifold (𝓡∂ 3) ∞ (P.Total hB hBk) :=
  carrierSublevel_isManifold W (P.sublevelFn hB hBk) P.level
    P.contMDiff_sublevelFn P.sublevelFn_regular P.sublevelFn_interior

instance totalCompact : CompactSpace (P.Total hB hBk) :=
  DifferentialGeometry.Topology.Manifold.compactSpace_regularSublevel W (P.sublevelFn hB hBk) P.level
    P.contMDiff_sublevelFn.continuous

theorem contMDiff_total_val :
    ContMDiff (𝓡∂ 3) W.model ∞ (Subtype.val : P.Total hB hBk → W.Carrier) :=
  carrierSublevel_contMDiff_val W (P.sublevelFn hB hBk) P.level
    P.contMDiff_sublevelFn P.sublevelFn_regular P.sublevelFn_interior

theorem mfderiv_total_val_bijective (x : P.Total hB hBk) :
    Bijective (mfderiv (𝓡∂ 3) W.model (Subtype.val : P.Total hB hBk → W.Carrier) x) :=
  Manifold.regularSublevel_mfderiv_val_bijective W (P.sublevelFn hB hBk) P.level
    P.contMDiff_sublevelFn P.sublevelFn_regular P.sublevelFn_interior x

theorem contMDiff_total_iff {F' G' X : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [TopologicalSpace G'] {J : ModelWithCorners ℝ F' G'} [TopologicalSpace X] [ChartedSpace G' X]
    {g : X → P.Total hB hBk} :
    ContMDiff J (𝓡∂ 3) ∞ g ↔ ContMDiff J W.model ∞ (Subtype.val ∘ g) :=
  DifferentialGeometry.Manifold.RegularLevel.slice_contMDiff_iff
    (DifferentialGeometry.Topology.Manifold.regularSublevel_sliceCharts W (P.sublevelFn hB hBk) P.level P.contMDiff_sublevelFn
      P.sublevelFn_regular P.sublevelFn_interior) le_rfl

theorem total_mem_overOpen (x : P.Total hB hBk) : x.1 ∈ P.overOpen B hB :=
  (sublevelFn_le_iff.mp x.2).1

theorem total_heightExt_le (x : P.Total hB hBk) : P.heightExt x.1 ≤ P.level :=
  (sublevelFn_le_iff.mp x.2).2

theorem total_mem_source (x : P.Total hB hBk) : x.1 ∈ P.source :=
  (mem_overOpen.mp (P.total_mem_overOpen x)).1

theorem total_isBoundaryPoint_iff {x : P.Total hB hBk} :
    (𝓡∂ 3).IsBoundaryPoint x ↔ P.heightExt x.1 = P.level := by
  rw [Manifold.regularSublevel_isBoundaryPoint_iff (hf := P.contMDiff_sublevelFn)
    (hreg := P.sublevelFn_regular) (hint := P.sublevelFn_interior)]
  constructor
  · rintro (hb | h0)
    · exact absurd hb ((W.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
        (overOpen_subset_interior B hB (P.total_mem_overOpen x)))
    · exact (sublevelFn_eq_iff.mp h0).2
  · intro h0
    exact Or.inr (sublevelFn_eq_iff.mpr ⟨P.total_mem_overOpen x, h0⟩)

end Total

end EdgeBundle

end Decomposition

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

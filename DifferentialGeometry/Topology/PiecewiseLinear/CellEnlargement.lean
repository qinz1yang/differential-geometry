module

public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactEmbeddingApproximation
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLMap

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def IsPLCell (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (S B : Set X) : Prop :=
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → X),
    IsPLBall n P ∧ IsPLHomeomorphInto n u P ∧ S = u '' P ∧ B = u '' frontier P

theorem isPLCell_iff_isPLCellOn {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {C B : Set X} :
    IsPLCell 3 C B ↔ IsPLCellOn 3 C B := by
  constructor
  · rintro ⟨P, u, ⟨r, hr⟩, hu, hC, hB⟩
    refine ⟨P, r, u, hr, hu, hC, ?_⟩
    rw [hB, hr.image_stdSimplexBoundary_eq_frontier]
  · rintro ⟨P, r, u, hr, hu, hC, hB⟩
    refine ⟨P, u, ⟨r, hr⟩, hu, hC, ?_⟩
    rw [hB, hr.image_stdSimplexBoundary_eq_frontier]

theorem subset_interior_image_of_bicollar_shift {X : Type*} [TopologicalSpace X]
    {C W : Set X} {ρ : X × ℝ → X} {β : ℝ → ℝ} (f : X ≃ₜ X)
    (hW : frontier C ⊆ W) (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hnegative : ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ interior C)
    (hpositive : ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ Cᶜ)
    (hβ : StrictMono β) (hβzero : 0 < β 0)
    (hβsurj : SurjOn β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hmove : ∀ x ∈ frontier C, ∀ t ∈ Icc (-1 : ℝ) 1, f (ρ (x, t)) = ρ (x, β t))
    (hfix : EqOn f id Wᶜ) : C ⊆ interior (f '' C) := by
  have himage : f '' interior C ⊆ interior (f '' C) :=
    interior_maximal (image_mono interior_subset) (f.isOpenMap _ isOpen_interior)
  intro y hy
  apply himage
  by_cases hyW : y ∈ W
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hbij.surjOn hyW
    have ht0 : t ≤ 0 := le_of_not_gt fun h =>
      hpositive ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩ hy
    obtain ⟨s, hs, hst⟩ := hβsurj ht
    have hs0 : s < 0 := by
      by_contra hnot
      have hle := hβ.monotone (le_of_not_gt hnot)
      linarith
    refine ⟨ρ (x, s), hnegative ⟨(x, s), ⟨hx, hs.1, hs0⟩, rfl⟩, ?_⟩
    rw [hmove x hx s hs, hst]
  · refine ⟨y, ?_, hfix hyW⟩
    by_contra hyI
    exact hyW (hW ⟨subset_closure hy, hyI⟩)

private theorem isPLHomeomorphInto_of_isPLOn_compact_model {n : ℕ} {N : Type*}
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {P : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → N}
    (hf : IsPLOn n n f P) (hP : IsCompact P) (hinj : InjOn f P) :
    IsPLHomeomorphInto n f P := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact isPLHomeomorphInto_empty f
  have hne : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨hPne.choose⟩
  have hcont : ContinuousOn f P := fun z hz => (hf z hz).continuousWithinAt
  have hleft : LeftInvOn (Function.invFunOn f P) f P := hinj.leftInvOn_invFunOn
  have hinvcont : ContinuousOn (Function.invFunOn f P) (f '' P) :=
    continuousOn_invFunOn_image_of_isCompact hP hcont hinj
  rw [isPLHomeomorphInto_iff_exists_inverse]
  refine ⟨hf, hinj, Function.invFunOn f P, ?_, hleft⟩
  rintro _ ⟨x, hx, rfl⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) (f x) with he
  have hey : f x ∈ e.source := mem_chart_source _ _
  change ChartedSpace.LiftPropWithinAt (piecewiseAffineProperty n n)
    (Function.invFunOn f P) (f '' P) (f x)
  rw [StructureGroupoid.liftPropWithinAt_self_target]
  refine ⟨hinvcont (f x) ⟨x, hx, rfl⟩, ?_⟩
  have hfx : ChartedSpace.LiftPropWithinAt (piecewiseAffineProperty n n) f P x := hf x hx
  rw [StructureGroupoid.liftPropWithinAt_self_source] at hfx
  obtain ⟨-, hFpa⟩ := hfx
  obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp
    ((hcont x hx).preimage_mem_nhdsWithin (e.open_source.mem_nhds hey))
  obtain ⟨ι, hι, C, A, hCprop, hCnhds⟩ :=
    hFpa.inter_of_mem_nhds (hUopen.mem_nhds hxU)
  have hQpoly : IsPolyhedron (⋃ i, C i) := ⟨ι, hι, C, fun i => (hCprop i).1, rfl⟩
  have hQsub : (⋃ i, C i) ⊆ P ∩ U := iUnion_subset fun i => (hCprop i).2.1
  have hQsrc : ∀ z ∈ ⋃ i, C i, f z ∈ e.source := fun z hz =>
    hUsub ⟨(hQsub hz).2, (hQsub hz).1⟩
  have hFQ : IsPiecewiseAffineOn (e ∘ f) (⋃ i, C i) := by
    intro z hz
    exact ⟨ι, hι, C, A, fun i => ⟨(hCprop i).1, subset_iUnion C i,
      (hCprop i).2.2⟩, self_mem_nhdsWithin⟩
  have hFinj : InjOn (e ∘ f) (⋃ i, C i) := by
    intro z hz w hw hzw
    change e (f z) = e (f w) at hzw
    have hzw' : f z = f w := by
      rw [← e.left_inv (hQsrc z hz), ← e.left_inv (hQsrc w hw), hzw]
    exact hinj (hQsub hz).1 (hQsub hw).1 hzw'
  have hinvpa : IsPiecewiseAffineOn (Function.invFunOn (e ∘ f) (⋃ i, C i))
      ((e ∘ f) '' ⋃ i, C i) :=
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQpoly hFQ hFinj.bijOn_image).2.2
  have hFQsub : (e ∘ f) '' (⋃ i, C i) ⊆ e.symm ⁻¹' (f '' P) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [mem_preimage, Function.comp_apply, e.left_inv (hQsrc z hz)]
    exact ⟨z, (hQsub hz).1, rfl⟩
  have hGeq : EqOn (Function.invFunOn f P ∘ e.symm)
      (Function.invFunOn (e ∘ f) (⋃ i, C i)) ((e ∘ f) '' ⋃ i, C i) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hFinj.leftInvOn_invFunOn hz]
    simp only [Function.comp_apply, e.left_inv (hQsrc z hz), hleft (hQsub hz).1]
  have hxPU : x ∈ P ∩ U := ⟨hx, hxU⟩
  have hxQ : x ∈ ⋃ i, C i := mem_of_mem_nhdsWithin hxPU hCnhds
  have hyQ : e (f x) ∈ (e ∘ f) '' ⋃ i, C i := by
    refine ⟨x, hxQ, ?_⟩
    simp only [Function.comp_apply]
  obtain ⟨V, hVopen, hxV, hVsub⟩ := mem_nhdsWithin.mp hCnhds
  have hPV : ∀ z ∈ P, z ∈ V ∩ U → z ∈ ⋃ i, C i := by
    intro z hz hzVU
    exact hVsub ⟨hzVU.1, hz, hzVU.2⟩
  have hVUopen : IsOpen (V ∩ U) := hVopen.inter hUopen
  have hclosed : IsClosed (f '' (P \ (V ∩ U))) :=
    ((hP.diff hVUopen).image_of_continuousOn (hcont.mono Set.sdiff_subset)).isClosed
  have hynot : f x ∉ f '' (P \ (V ∩ U)) := by
    rintro ⟨z, hz, hzx⟩
    have hzx' : z = x := hinj hz.1 hx hzx
    exact hz.2 (hzx' ▸ ⟨hxV, hxU⟩)
  have hOopen : IsOpen (e.target ∩ e.symm ⁻¹' (f '' (P \ (V ∩ U)))ᶜ) :=
    e.isOpen_inter_preimage_symm hclosed.isOpen_compl
  have hyO : e (f x) ∈ e.target ∩ e.symm ⁻¹' (f '' (P \ (V ∩ U)))ᶜ :=
    ⟨e.map_source hey, by simp only [mem_preimage, e.left_inv hey]; exact hynot⟩
  have hkey : e.symm ⁻¹' (f '' P) ∩ e.target ∩ e.symm ⁻¹' (f '' (P \ (V ∩ U)))ᶜ ⊆
      (e ∘ f) '' ⋃ i, C i := by
    intro w hw
    rcases hw with ⟨⟨hwimage, hwtarget⟩, hwout⟩
    rcases hwimage with ⟨z, hz, hzw⟩
    have hzVU : z ∈ V ∩ U := by
      by_contra hcon
      exact hwout ⟨z, ⟨hz, hcon⟩, hzw⟩
    refine ⟨z, hPV z hz hzVU, ?_⟩
    simp only [Function.comp_apply, hzw]
    exact e.right_inv hwtarget
  obtain ⟨κ, hκ, D, B, hDprop, hDnhds⟩ := hinvpa (e (f x)) hyQ
  obtain ⟨W, hWopen, hyW, hWsub⟩ := mem_nhdsWithin.mp hDnhds
  refine ⟨κ, hκ, D, B, fun j => ⟨(hDprop j).1, ((hDprop j).2.1).trans hFQsub, ?_⟩, ?_⟩
  · exact fun w hw => (hGeq ((hDprop j).2.1 hw)).trans ((hDprop j).2.2 hw)
  · refine mem_nhdsWithin.mpr ⟨W ∩ (e.target ∩ e.symm ⁻¹' (f '' (P \ (V ∩ U)))ᶜ),
      hWopen.inter hOopen, ⟨hyW, hyO⟩, ?_⟩
    rintro w ⟨⟨hwW, hwout⟩, hwimage⟩
    exact hWsub ⟨hwW, hkey ⟨⟨hwimage, hwout.1⟩, hwout.2⟩⟩

private theorem IsPLHomeomorphInto.image_interior_general {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {P : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → M}
    (hu : IsPLHomeomorphInto n u P) :
    u '' interior P = interior (u '' P) := by
  have hbij : BijOn u P (u '' P) := hu.injOn.bijOn_image
  have hug : ∀ y ∈ u '' P, u (Function.invFunOn u P y) = y :=
    fun y hy => hbij.invOn_invFunOn.2 hy
  have hgmaps : MapsTo (Function.invFunOn u P) (u '' P) P := hbij.surjOn.mapsTo_invFunOn
  have hgcont : ContinuousOn (Function.invFunOn u P) (u '' P) := fun y hy =>
    (hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn y hy).continuousWithinAt
  have hginj : InjOn (Function.invFunOn u P) (u '' P) := by
    intro y hy z hz hyz
    rw [← hug y hy, ← hug z hz, hyz]
  refine Subset.antisymm (interior_maximal (image_mono interior_subset) ?_) ?_
  · exact isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin n)) isOpen_interior
      (hu.continuousOn.mono interior_subset) (hu.injOn.mono interior_subset)
  · have hopen : IsOpen (Function.invFunOn u P '' interior (u '' P)) :=
      isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin n)) isOpen_interior
        (hgcont.mono interior_subset) (hginj.mono interior_subset)
    have hsub : Function.invFunOn u P '' interior (u '' P) ⊆ interior P := by
      refine interior_maximal ?_ hopen
      rintro _ ⟨y, hy, rfl⟩
      exact hgmaps (interior_subset hy)
    intro y hy
    exact ⟨Function.invFunOn u P y, hsub ⟨y, hy, rfl⟩, hug y (interior_subset hy)⟩

private theorem IsPLHomeomorphInto.image_frontier_of_isCompact_general {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
    {P : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → M}
    (hu : IsPLHomeomorphInto n u P) (hP : IsCompact P) :
    u '' frontier P = frontier (u '' P) := by
  have hclosed : IsClosed (u '' P) := (hP.image_of_continuousOn hu.continuousOn).isClosed
  rw [hP.isClosed.frontier_eq, hu.injOn.image_sdiff_subset interior_subset, image_interior_general hu,
    ← hclosed.frontier_eq]

theorem IsPLCellOn.isPLCellOn_image_of_bicollar_shift
    {n : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {C B W O : Set X} {ρ : X × ℝ → X} {β : ℝ → ℝ}
    (hC : IsPLCell n C B) (f : X ≃ₜ X) (hf : IsPL n n f) (_hfi : IsPL n n f.symm)
    (hCO : C ⊆ O) (hWO : W ⊆ O) (hW : frontier C ⊆ W)
    (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hnegative : ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ interior C)
    (hpositive : ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ Cᶜ)
    (hβ : StrictMono β) (hβzero : 0 < β 0)
    (hβsurj : SurjOn β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hmove : ∀ x ∈ frontier C, ∀ t ∈ Icc (-1 : ℝ) 1, f (ρ (x, t)) = ρ (x, β t))
    (hfix : EqOn f id Wᶜ) :
    IsPLCell n (f '' C) (frontier (f '' C)) ∧ C ⊆ interior (f '' C) ∧ f '' C ⊆ O := by
  obtain ⟨P, u, hball, hu, hCeq, _hBeq⟩ := hC
  have hPcompact : IsCompact P := hball.isPolyhedron.isCompact
  have hcompOn : IsPLOn n n (f ∘ u) P := hf.comp_isPLOn hu.isPLOn
  have hinj : InjOn (f ∘ u) P := fun x hx y hy h =>
    hu.injOn hx hy (f.injective h)
  have hcomp : IsPLHomeomorphInto n (f ∘ u) P :=
    isPLHomeomorphInto_of_isPLOn_compact_model hcompOn hPcompact hinj
  have hu_fr : u '' frontier P = frontier (u '' P) :=
    IsPLHomeomorphInto.image_frontier_of_isCompact_general hu hPcompact
  have hf_fr : f '' frontier (u '' P) = frontier (f '' (u '' P)) :=
    f.image_frontier (u '' P)
  have hcell : IsPLCell n (f '' C) (frontier (f '' C)) := by
    refine ⟨P, f ∘ u, hball, hcomp, ?_, ?_⟩
    · rw [hCeq, image_comp]
    · calc
        frontier (f '' C) = frontier (f '' (u '' P)) := by rw [hCeq]
        _ = f '' frontier (u '' P) := hf_fr.symm
        _ = f '' (u '' frontier P) := by rw [hu_fr]
        _ = (f ∘ u) '' frontier P := (image_comp f u (frontier P)).symm
  refine ⟨hcell, subset_interior_image_of_bicollar_shift f hW hbij hnegative hpositive
    hβ hβzero hβsurj hmove hfix, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  by_cases hxW : x ∈ W
  · apply hWO
    by_contra hnot
    have heq : f x = x := f.injective (hfix hnot)
    exact hnot (heq.symm ▸ hxW)
  · simpa only [hfix hxW, id_eq] using hCO hx

end DifferentialGeometry.Topology.PiecewiseLinear

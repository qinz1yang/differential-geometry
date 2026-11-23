module

public import DifferentialGeometry.Topology.Homeomorph.Conjugate
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactEmbeddingApproximation
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLOn.isPLHomeomorphInto_model {n : ℕ} {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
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

end DifferentialGeometry.Topology.PiecewiseLinear

section PLModelCellRestriction

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLOn.isPLHomeomorphInto_of_isCompact {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → N}
    (hf : IsPLOn 3 3 f P) (hP : IsCompact P) (hinj : InjOn f P) :
    IsPLHomeomorphInto 3 f P :=
  IsPLOn.isPLHomeomorphInto_model hf hP hinj

theorem IsPLHomeomorphInto.mono_of_model_cell
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {u : EuclideanSpace ℝ (Fin 3) → M} {P S B : Set (EuclideanSpace ℝ (Fin 3))}
    (hu : IsPLHomeomorphInto 3 u P) {d : ℕ} (hS : IsPLCellOn d S B) (hSP : S ⊆ P) :
    IsPLHomeomorphInto 3 u S := by
  have hpoly : IsPolyhedron S := by
    obtain ⟨Q, r, v, hr, hv, rfl, -⟩ := hS
    exact (IsPLBall.isPolyhedron ⟨r, hr⟩).image_of_isPiecewiseAffineOn
      (isPLOn_iff_isPiecewiseAffineOn.mp hv.isPLOn) hv.injOn
  exact (hu.isPLOn.mono_of_isPolyhedron hpoly hSP).isPLHomeomorphInto_of_isCompact
    hS.isCompact (hu.injOn.mono hSP)

end DifferentialGeometry.Topology.PiecewiseLinear

end PLModelCellRestriction

section ModelMotionTransport

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

theorem IsPLOn.isPLHomeomorphInto_of_isPLCellOn {d : ℕ} {S B : Set M} {f : M → N}
    (hf : IsPLOn 3 3 f S) (hS : IsPLCellOn d S B) (hinj : InjOn f S) :
    IsPLHomeomorphInto 3 f S := by
  obtain ⟨P, r, u, hr, hu, hS, -⟩ := hS
  have hmap : MapsTo u P S := fun x hx => hS.symm ▸ ⟨x, hx, rfl⟩
  have hfu : IsPLHomeomorphInto 3 (f ∘ u) P :=
    (hf.comp_of_mapsTo hu.isPLOn hmap).isPLHomeomorphInto_model
      (IsPLBall.isPolyhedron ⟨r, hr⟩).isCompact
      (fun x hx y hy hxy => hu.injOn hx hy (hinj (hmap hx) (hmap hy) hxy))
  have himage : f '' S = (f ∘ u) '' P := by rw [hS, image_comp]
  have hleft := hfu.injOn.leftInvOn_invFunOn
  have hmaps := hfu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
  have hpl := hu.isPLOn.comp_of_mapsTo (hfu.isPLOn_inverse hleft) hmaps
  refine ⟨hf, hinj, ?_⟩
  intro y hy
  refine ⟨u ∘ Function.invFunOn (f ∘ u) P, ?_, ?_⟩
  · rw [himage] at hy ⊢
    exact hpl y hy
  · intro x hx
    rw [hS] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    change u (Function.invFunOn (f ∘ u) P ((f ∘ u) z)) = u z
    rw [hleft hz]

theorem IsPLHomeomorphInto.postcomp_of_supported_isPLOn {d : ℕ} {D Bd : Set M}
    {f : M → N} (hf : IsPLHomeomorphInto 3 f D) (hD : IsPLCellOn d D Bd)
    (φ : N ≃ₜ N) {O K : Set N} (hφ : IsPLOn 3 3 φ O) (hO : IsOpen O)
    (hK : IsClosed K) (hKO : K ⊆ O) (hfix : EqOn φ id Kᶜ) :
    IsPLHomeomorphInto 3 (φ ∘ f) D := by
  have hpl : IsPLOn 3 3 (φ ∘ f) D := by
    intro x hx
    by_cases hxO : f x ∈ O
    · exact (hφ.isPLAt_of_isOpen hO hxO).comp_isPLWithinAt (hf.isPLOn x hx)
    · have hxK : f x ∉ K := fun hmem => hxO (hKO hmem)
      apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        (hf.isPLOn x hx) _ hx
      filter_upwards [(hf.continuousOn x hx).preimage_mem_nhdsWithin
        (hK.isOpen_compl.mem_nhds hxK)] with y hy
      exact hfix hy
  exact hpl.isPLHomeomorphInto_of_isPLCellOn hD
    (fun x hx y hy hxy => hf.injOn hx hy (φ.injective hxy))

theorem IsPLHomeomorphInto.exists_supported_model_motion
    {P C : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → N}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPolyhedron P)
    (hC : IsCompact C) (hCP : C ⊆ interior P)
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hφ : IsPLHomeomorphOn φ univ univ) (hfix : EqOn φ id Cᶜ) :
    ∃ ψ : N ≃ₜ N, EqOn ψ id (u '' C)ᶜ ∧
      (∀ x ∈ P, ψ (u x) = u (φ x)) ∧ IsPLOn 3 3 ψ (interior (u '' P)) := by
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτ : MapsTo τ (u '' P) P := hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
  have hτpl : IsPLOn 3 3 τ (u '' P) := hu.isPLOn_inverse hleft
  have hτint : MapsTo τ (interior (u '' P)) (interior P) := by
    intro y hy
    rw [← hu.image_interior] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hleft (interior_subset hx)]
    exact hx
  have hτcont : ContinuousOn τ (u '' P) := fun y hy => (hτpl y hy).continuousWithinAt
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N :=
    { toFun := u
      invFun := τ
      source := interior P
      target := interior (u '' P)
      map_source' := fun x hx => hu.image_interior ▸ ⟨x, hx, rfl⟩
      map_target' := hτint
      left_inv' := fun x hx => hleft (interior_subset hx)
      right_inv' := fun y hy => hright (interior_subset hy)
      open_source := isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := hu.continuousOn.mono interior_subset
      continuousOn_invFun := hτcont.mono interior_subset }
  let ψ := e.symm.conjugateHomeomorph φ hC hCP hfix
  have hoff : EqOn ψ id (u '' C)ᶜ := e.symm.conjugateMap_eqOn_compl hfix
  have hconj : ∀ x ∈ P, ψ (u x) = u (φ x) := by
    intro x hx
    by_cases hxi : x ∈ interior P
    · have hux : u x ∈ e.symm.source := by
        change u x ∈ interior (u '' P)
        exact hu.image_interior ▸ ⟨x, hxi, rfl⟩
      change e.symm.conjugateMap φ (u x) = u (φ x)
      rw [e.symm.conjugateMap_of_mem φ hux]
      change u (φ (τ (u x))) = u (φ x)
      rw [hleft hx]
    · have hxC : x ∉ C := fun hmem => hxi (hCP hmem)
      have huxC : u x ∉ u '' C := by
        rintro ⟨y, hy, heq⟩
        exact hxC ((hu.injOn (interior_subset (hCP hy)) hx heq) ▸ hy)
      rw [hoff huxC, hfix hxC]
      rfl
  have hφP : MapsTo φ P P := by
    intro x hx
    by_contra hnot
    have hnotC : φ x ∉ C := fun hmem => hnot (interior_subset (hCP hmem))
    have heq : φ x = x := φ.injective (hfix hnotC)
    exact hnot (heq.symm ▸ hx)
  have hφpl : IsPLOn 3 3 φ P := isPLOn_iff_isPiecewiseAffineOn.mpr
    (hφ.isPiecewiseAffineOn.mono_of_isPolyhedron hP (subset_univ P))
  have hcomp := hu.isPLOn.comp_of_mapsTo (hφpl.comp_of_mapsTo hτpl hτ)
    (hφP.comp hτ)
  have hψ : IsPLOn 3 3 ψ (u '' P) := hcomp.congr fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    change ψ (u x) = u (φ (τ (u x)))
    rw [hleft hx, hconj x hx]
  exact ⟨ψ, hoff, hconj, hψ.mono_of_isOpen isOpen_interior interior_subset⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ModelMotionTransport

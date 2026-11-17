module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Calculus.Inverse.SmoothLocalInverse
public import DifferentialGeometry.Analysis.Calculus.SmoothGluing
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Topology.Manifold.ImmersionInterior

@[expose] public section

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_contMDiff_vectorField_eqOn_of_closedEmbedding {f : N → M}
    (hf : Topology.IsClosedEmbedding f)
    (himm : ∀ y, Function.Injective (mfderiv I I f y))
    (V : (y : N) → TangentSpace I (f y))
    (hV : ContMDiff I I.tangent ∞
      (fun y => (⟨f y, V y⟩ : TangentBundle I M))) :
    ∃ (X : (x : M) → TangentSpace I x) (O : Set M),
      IsOpen O ∧ Set.range f ⊆ O ∧
      ContMDiffOn I I.tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle I M)) O ∧
      ∀ y, X (f y) = V y := by
  classical
  have hf_smooth : ContMDiff I I ∞ f :=
    (Bundle.contMDiff_proj (IB := I) (F := E)
      (E := fun x : M => TangentSpace I x) (n := ∞)).comp hV
  have hloc : IsLocalDiffeomorph I I ∞ f := fun y =>
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv
      hf_smooth BoundarylessManifold.isInteriorPoint rfl (himm y)
  have hOpen : IsOpen (Set.range f) := hloc.isOpen_range
  by_cases hN : Nonempty N
  · let r : M → N := @Function.invFun N M hN f
    have hrange : ∀ x, x ∈ Set.range f → f (r x) = x := by
      intro x hx
      exact Function.invFun_eq hx
    have hr : ContMDiffOn I I ∞ r (Set.range f) := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      let φ := (hloc y).localInverse
      have hφsrc : f y ∈ φ.source := (hloc y).localInverse_mem_source
      have hφsmooth : ContMDiffAt I I ∞ φ (f y) := (hloc y).contMDiffAt_localInverse
      have heq : r =ᶠ[𝓝 (f y)] φ := by
        filter_upwards [φ.open_source.mem_nhds hφsrc] with z hz
        have hzrange : z ∈ Set.range f := ⟨φ z, (hloc y).localInverse_right_inv hz⟩
        exact hf.injective (by
          rw [Function.invFun_eq hzrange, (hloc y).localInverse_right_inv hz])
      exact (hφsmooth.congr_of_eventuallyEq heq).contMDiffWithinAt
    let X : (x : M) → TangentSpace I x := fun x =>
      tangentSpaceCast I (f (r x)) x (V (r x))
    have hXeq : ∀ y, X (f y) = V y := by
      intro y
      have hrf : r (f y) = y := hf.injective (Function.invFun_eq ⟨y, rfl⟩)
      dsimp [X]
      rw [hrf]
      change V y = V y
      rfl
    have hX : ContMDiffOn I I.tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle I M)) (Set.range f) := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      have hz : f y ∈ Set.range f := ⟨y, rfl⟩
      have hr_at : ContMDiffAt I I ∞ r (f y) :=
        (hr (f y) hz).contMDiffAt (hOpen.mem_nhds hz)
      have hcomp : ContMDiffAt I I.tangent ∞
          (fun w => (⟨f (r w), V (r w)⟩ : TangentBundle I M)) (f y) :=
        hV.contMDiffAt.comp (f y) hr_at
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hOpen.mem_nhds hz] with w hw
      have hwr : f (r w) = w := hrange w hw
      have hXw : X w = V (r w) := by
        dsimp [X]
        rw [hwr]
        change V (r w) = V (r w)
        rfl
      have hsec : (⟨w, X w⟩ : TangentBundle I M) = ⟨f (r w), V (r w)⟩ := by
        rw [hwr]
        exact congrArg (fun v => (⟨w, v⟩ : TangentBundle I M)) hXw
      exact hsec
    exact ⟨X, Set.range f, hOpen, subset_rfl, hX, hXeq⟩
  · refine ⟨fun x => (0 : TangentSpace I x), univ, isOpen_univ, ?_, ?_, ?_⟩
    · simp
    · exact (Bundle.contMDiffOn_zeroSection ℝ (TangentSpace I : M → Type _))
    · intro y
      exact (hN ⟨y⟩).elim

theorem exists_contDiff_eqOn_of_compact_embedding
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : X → Z} {K : Set X}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ f)
    (himm : ∀ x ∈ K, Function.Injective (fderiv ℝ f x))
    (hinj : Set.InjOn f K) (hg : ContDiff ℝ ∞ g) :
    ∃ G : Y → Z, ContDiff ℝ ∞ G ∧ ∀ x ∈ K, G (f x) = g x := by
  classical
  have hloc : ∀ x : K, ∃ (r : Y → X) (U : Set Y) (V : Set X), IsOpen U ∧ IsOpen V ∧
      f x.1 ∈ U ∧ x.1 ∈ V ∧ ContDiffOn ℝ ∞ r U ∧ ∀ y ∈ V, r (f y) = y := by
    intro x
    obtain ⟨r, U, V, hU, hfxU, hV, hxV, hsubV, hr, hleft, -⟩ :=
      DifferentialGeometry.Analysis.exists_smooth_local_leftInverse
        (f := f) (s := univ) isOpen_univ hf.contDiffOn (mem_univ x.1)
        (himm x.1 x.2)
    exact ⟨r, U, V, hU, hV, hfxU, hxV, hr, hleft⟩
  choose r U V hUo hVo hfxU hxV hr hleft using hloc
  let U' : K → Set Y := fun x =>
    U x ∩ (f '' (K \ V x))ᶜ
  have hfxnot : ∀ x : K, f x.1 ∉ f '' (K \ V x) := by
    intro x hmem
    obtain ⟨z, hz, hfz⟩ := hmem
    have hzx : z = x.1 := hinj hz.1 x.2 hfz
    exact hz.2 (hzx ▸ hxV x)
  have hU'o : ∀ x : K, IsOpen (U' x) := by
    intro x
    have hKV : IsCompact (K \ V x) := hK.inter_right (hVo x).isClosed_compl
    exact (hUo x).inter (hKV.image hf.continuous).isClosed.isOpen_compl
  have hfxU' : ∀ x : K, f x.1 ∈ U' x := fun x => ⟨hfxU x, hfxnot x⟩
  have hcover : f '' K ⊆ ⋃ x : K, U' x := by
    rintro y ⟨z, hzK, rfl⟩
    exact mem_iUnion.mpr ⟨⟨z, hzK⟩, hfxU' ⟨z, hzK⟩⟩
  have hUK : IsCompact (f '' K) := hK.image hf.continuous
  obtain ⟨s, hs⟩ := hUK.elim_finite_subcover U' hU'o hcover
  have hsub : ∀ x : K, U' x ⊆ U x := fun x => inter_subset_left
  have hGsm : ∀ x : K, ContDiffOn ℝ ∞ (fun y => g (r x y)) (U' x) := by
    intro x
    exact hg.comp_contDiffOn ((hr x).mono (hsub x))
  have hcons : ∀ i ∈ s, ∀ j ∈ s, ∀ q ∈ (f '' K ∩ U' i) ∩ U' j,
      g (r i q) = g (r j q) := by
    rintro i hi j hj q ⟨⟨⟨z, hzK, hq⟩, hqi⟩, hqj⟩
    have hzVi : z ∈ V i := by
      by_contra hzV
      exact hqi.2 ⟨z, ⟨hzK, hzV⟩, hq⟩
    have hzVj : z ∈ V j := by
      by_contra hzV
      exact hqj.2 ⟨z, ⟨hzK, hzV⟩, hq⟩
    rw [← hq, hleft i z hzVi, hleft j z hzVj]
  obtain ⟨G, hG, hGeq⟩ := DifferentialGeometry.Analysis.exists_contDiff_eqOn_of_localCover
    (X := Y) (Y := Z) (K := f '' K) (s := s) (U := U')
    hUK hU'o hs hGsm hcons
  refine ⟨G, hG, ?_⟩
  intro x hxK
  obtain ⟨i, his, hxU⟩ := mem_iUnion₂.mp (hs ⟨x, hxK, rfl⟩)
  have hxVi : x ∈ V i := by
    by_contra hxV
    exact hxU.2 ⟨x, ⟨hxK, hxV⟩, rfl⟩
  have hEq := hGeq i his (f x) ⟨⟨x, hxK, rfl⟩, hxU⟩
  rw [hEq]
  exact congrArg g (hleft i x hxVi)


section SmoothPositiveField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
theorem exists_contMDiff_field_deriv_pos [T2Space M] [SigmaCompactSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K : Set M} (hK : IsClosed K)
    (hreg : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) ∧
        ∀ x ∈ K, 0 < mvfderiv I f x (Y x) := by
  classical
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ sl : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun y => (⟨y, sl y⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, sl y ∈ {w : TangentSpace I y | y ∈ K → 0 < mvfderiv I f y w} := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : TangentSpace I x₀, 0 < mvfderiv I f x₀ w₀ := by
        by_contra hneg
        push Not at hneg
        apply hreg x₀ hx₀
        apply ContinuousLinearMap.ext
        intro v
        have h1 := hneg v
        have h2 := hneg (-v)
        rw [map_neg] at h2
        have h3 : mvfderiv I f x₀ v = 0 := le_antisymm h1 (by linarith)
        exact h3
      let t := trivializationAt E (TangentSpace I : M → Type _) x₀
      have hxt : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      let v₀ : E := t.continuousLinearEquivAt ℝ x₀ hxt w₀
      let sl : (y : M) → TangentSpace I y := fun y => t.symmL ℝ y v₀
      have hon : ContMDiffOn I I.tangent ∞ (fun y => (⟨y, sl y⟩ : TangentBundle I M))
          t.baseSet := by
        rw [t.contMDiffOn_section_baseSet_iff]
        refine (contMDiffOn_const (c := v₀)).congr fun y hy => ?_
        change (t ⟨y, t.symmL ℝ y v₀⟩).2 = v₀
        rw [t.symmL_apply (R := ℝ) hy, t.apply_mk_symm hy]
      have hsl0 : sl x₀ = w₀ := by
        change t.symmL ℝ x₀ v₀ = w₀
        rw [← t.symm_continuousLinearEquivAt_eq (R := ℝ) hxt]
        exact (t.continuousLinearEquivAt ℝ x₀ hxt).symm_apply_apply w₀
      have hcont : ContinuousAt (fun y => mvfderiv I f y (sl y)) x₀ := by
        have ht := (hf.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x₀
          (hon.contMDiffAt (t.open_baseSet.mem_nhds hxt))
        exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp x₀
          ht).continuousAt
      have hpos0 : 0 < mvfderiv I f x₀ (sl x₀) := by rw [hsl0]; exact hw₀
      refine ⟨t.baseSet ∩ {y | 0 < mvfderiv I f y (sl y)},
        Filter.inter_mem (t.open_baseSet.mem_nhds hxt)
          (hcont.preimage_mem_nhds (Ioi_mem_nhds hpos0)), sl,
        hon.mono inter_subset_left, fun y hy _ => hy.2⟩
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun y => 0, ?_, fun y hy hyK => (hy hyK).elim⟩
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) (F := E)
        (IB := I)).contMDiffOn
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (F_fiber := E) (TangentSpace I : M → Type _)
    (fun y => {w : TangentSpace I y | y ∈ K → 0 < mvfderiv I f y w})
    (fun y => by
      by_cases hy : y ∈ K
      · have h : {w : TangentSpace I y | y ∈ K → 0 < mvfderiv I f y w} =
            (mvfderiv I f y).toLinearMap ⁻¹' Ioi 0 := by
          ext w
          simp only [mem_ofPred_eq, hy, true_implies, mem_preimage, mem_Ioi]
          rfl
        rw [h]
        exact (convex_Ioi 0).linear_preimage _
      · have h : {w : TangentSpace I y | y ∈ K → 0 < mvfderiv I f y w} = univ := by
          ext w
          simp only [mem_ofPred_eq, hy, false_implies, mem_univ]
        rw [h]
        exact convex_univ)
    hloc
  exact ⟨fun x => s x, s.contMDiff, fun x hx => hs x hx⟩

end SmoothPositiveField

end Geometry
end DifferentialGeometry

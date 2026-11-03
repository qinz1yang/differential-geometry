module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.SeparatedMap
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

theorem eventually_singleton_fiber
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f)
    {x : X} {U : Set X} (hU : IsOpen U) (hxU : x ∈ U)
    (hinj : Set.InjOn f U) (hsingle : ∀ y, f y = f x → y = x) :
    ∀ᶠ z in 𝓝 x, ∀ y, f y = f z → y = z := by
  let V : Set Y := (f '' Uᶜ)ᶜ
  have hV : IsOpen V := (hf.isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hxV : f x ∈ V := by
    rintro ⟨y, hy, hfy⟩
    exact hy ((hsingle y hfy).symm ▸ hxU)
  apply Filter.mem_of_superset ((hV.preimage hf).mem_nhds hxV)
  intro z hz y hfy
  have hzU : z ∈ U := by
    by_contra h
    exact hz ⟨z, h, rfl⟩
  have hyU : y ∈ U := by
    by_contra h
    exact hz ⟨y, h, hfy⟩
  exact hinj hyU hzU hfy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_injective_regular_neighborhood
    {Q : ℂ → M} {N : Set ℂ} (hN : IsOpen N)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 Q N)
    {a : ℂ} (ha : a ∈ N)
    (hrank : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q a)) :
    ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ V ⊆ N ∧
      Set.InjOn Q V ∧ ∀ z ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z) := by
  let S : TopologicalSpace.Opens ℂ := ⟨N, hN⟩
  let F : S → M := fun z => Q z
  let aS : S := ⟨a, ha⟩
  have hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 F :=
    hQ.comp_contMDiff contMDiff_subtype_val (fun z => z.property)
  have hDF : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F aS) := by
    change Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z : S => Q z) aS : ℂ →L[ℝ] E)
    rw [DifferentialGeometry.mfderiv_restrict_open]
    exact hrank
  have hImm := DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by norm_num : (1 : ℕ∞ω) ≠ 0) hF aS hDF
  have hnormal (z : S) (hz : z ∈ hImm.domChart.source) :
      (hImm.codChart.extend 𝓘(ℝ, E)) (F z) =
        hImm.equiv ((hImm.domChart.extend 𝓘(ℝ, ℂ)) z, 0) := by
    have hz' : z ∈ (hImm.domChart.extend 𝓘(ℝ, ℂ)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hh := hImm.writtenInCharts ((hImm.domChart.extend 𝓘(ℝ, ℂ)).map_source hz')
    simpa only [Function.comp_apply,
      (hImm.domChart.extend 𝓘(ℝ, ℂ)).left_inv hz'] using hh
  have hinj : Set.InjOn F hImm.domChart.source := by
    intro z hz w hw hzw
    have hh := (hnormal z hz).symm.trans
      ((congrArg (hImm.codChart.extend 𝓘(ℝ, E)) hzw).trans (hnormal w hw))
    apply (hImm.domChart.extend 𝓘(ℝ, ℂ)).injOn
    · rwa [OpenPartialHomeomorph.extend_source]
    · rwa [OpenPartialHomeomorph.extend_source]
    · exact congrArg Prod.fst (hImm.equiv.injective hh)
  let T : Set S := hImm.domChart.source ∩ {z | IsImmersionAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 F z}
  have hT : IsOpen T := hImm.domChart.open_source.inter IsOpen.isImmersionAt
  let V : Set ℂ := Subtype.val '' T
  have hV : IsOpen V := hN.isOpenMap_subtype_val T hT
  refine ⟨V, hV, ⟨aS, ⟨hImm.mem_domChart_source, hImm⟩, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    exact congrArg (fun t : S => (t : ℂ)) (hinj hz.1 hw.1 hzw)
  · rintro _ ⟨z, hz, rfl⟩
    have hd := hz.2.mfderiv_injective (by norm_num : (1 : ℕ∞ω) ≠ 0)
    change Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z : S => Q z) z : ℂ →L[ℝ] E) at hd
    rw [DifferentialGeometry.mfderiv_restrict_open] at hd
    exact hd

theorem exists_embedded_concentric_collar [T2Space M]
    {Q : ℂ → M} {N : Set ℂ} (hN : IsOpen N)
    (hDN : Metric.closedBall (0 : ℂ) 1 ⊆ N)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 Q N)
    (hsingle : ∀ z : closedDisk, ‖(z : ℂ)‖ = 1 →
      ∀ w : closedDisk, Q w = Q z → w = z)
    (hrank : ∀ z : ℂ, ‖z‖ = 1 →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z))
    (hsep : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
      ∀ θ : loopCircle, Q z ≠ Q (diskBoundary θ)) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧
      (∀ z : closedDisk, r₀ < ‖(z : ℂ)‖ →
        (∀ w : closedDisk, Q w = Q z → w = z) ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)) ∧
      (∀ x y : closedDisk, Q x = Q y → x ≠ y →
        ‖(x : ℂ)‖ ≤ r₀ ∧ ‖(y : ℂ)‖ ≤ r₀) := by
  have _ := hsep
  let q : C(closedDisk, M) :=
    ⟨fun z => Q z, hQ.continuousOn.comp_continuous continuous_subtype_val
      (fun z => hDN z.property)⟩
  let P : Set closedDisk := {z | (∀ w : closedDisk, Q w = Q z → w = z) ∧
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)}
  let S : Set closedDisk := interior P
  have hb (x : closedDisk) (hx : ‖(x : ℂ)‖ = 1) : x ∈ S := by
    have hxrank := hrank x (by simpa only [Metric.mem_sphere, dist_zero_right] using hx)
    obtain ⟨V, hV, hxV, _, hQV, hVr⟩ :=
      exists_injective_regular_neighborhood hN hQ (hDN x.property) hxrank
    let U : Set closedDisk := (Subtype.val : closedDisk → ℂ) ⁻¹' V
    have hU : IsOpen U := hV.preimage continuous_subtype_val
    have hqU : Set.InjOn q U := by
      intro z hz w hw hzw
      apply Subtype.ext
      apply hQV hz hw
      apply hzw
    have hsing := eventually_singleton_fiber q.continuous hU hxV hqU (hsingle x hx)
    have hmem : P ∈ 𝓝 x := by
      filter_upwards [hsing, hU.mem_nhds hxV] with z hz hzU
      exact ⟨hz, hVr z hzU⟩
    exact mem_interior_iff_mem_nhds.mpr hmem
  have hK : IsCompact Sᶜ := isOpen_interior.isClosed_compl.isCompact
  by_cases hne : (Sᶜ).Nonempty
  · obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hne
      (continuous_subtype_val.norm.continuousOn : ContinuousOn (fun z : closedDisk => ‖(z : ℂ)‖) Sᶜ)
    have hmle : ‖(m : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using m.property
    have hmlt : ‖(m : ℂ)‖ < 1 := lt_of_le_of_ne hmle (fun heq => hm (hb m heq))
    have hcollar (z : closedDisk) (hz : ‖(m : ℂ)‖ < ‖(z : ℂ)‖) :
        (∀ w : closedDisk, Q w = Q z → w = z) ∧
          Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z) := by
      have hzS : z ∈ S := by
        by_contra h
        exact (not_lt_of_ge (hmax h)) hz
      exact (interior_subset : interior P ⊆ P) hzS
    refine ⟨‖(m : ℂ)‖, norm_nonneg _, hmlt, ?_, ?_⟩
    · intro z hz
      exact hcollar z hz
    · intro x y hxy hxyne
      constructor
      · apply le_of_not_gt
        intro hx
        exact hxyne ((hcollar x hx).1 y hxy.symm).symm
      · apply le_of_not_gt
        intro hy
        exact hxyne ((hcollar y hy).1 x hxy)
  · refine ⟨0, le_rfl, zero_lt_one, ?_, ?_⟩
    · intro z _
      have hS : S = univ := Set.eq_univ_of_forall fun z => by
        by_contra h
        exact hne ⟨z, h⟩
      have hzS : z ∈ S := by rw [hS]; exact mem_univ z
      exact (interior_subset : interior P ⊆ P) (by simpa only [S] using hzS)
    · intro x y hxy hxyne
      have hS : S = univ := Set.eq_univ_of_forall fun z => by
        by_contra h
        exact hne ⟨z, h⟩
      have hxS : x ∈ S := by rw [hS]; exact mem_univ x
      have hxP : x ∈ P := (interior_subset : interior P ⊆ P) (by simpa only [S] using hxS)
      exfalso
      exact hxyne (hxP.1 y hxy.symm).symm

end DifferentialGeometry.Geometry

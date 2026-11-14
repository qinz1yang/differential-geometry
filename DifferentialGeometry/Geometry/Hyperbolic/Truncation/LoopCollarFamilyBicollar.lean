module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.LoopCollarFamilyMain

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Geometry.Hyperbolic

universe u v

section FamilyFinal

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {I : Type v} {H : I → FiniteVolumeHyperbolicModel.{u}}
  (T : ∀ i, HyperbolicTruncation (H i)) (D : ∀ i, Set (H i).Carrier)
  (f : ∀ i, (H i).Carrier → M)

omit [T2Space M] in
theorem isOpen_familyRegion_compl (hcont : ∀ i, ContinuousOn (f i) (D i))
    (hinj : ∀ i, InjOn (f i) (D i)) (hr : ∀ i, range (T i).inclusion ⊆ D i) :
    IsClosed (familyRegion T f) := by
  unfold familyRegion
  rw [isClosed_compl_iff]
  refine isOpen_iUnion fun i => ?_
  have hsub : (T i).inclusion '' ((T i).core.interior : Set (T i).core.Carrier) ⊆ D i :=
    (image_subset_range _ _).trans (hr i)
  exact DifferentialGeometry.Topology.Manifold.isOpen_image_of_injOn (E₁ := EuclideanSpace ℝ (Fin 3)) (by simp)
    (T i).interior_image ((hcont i).mono hsub) ((hinj i).mono hsub)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem familyRegion_frontier [Finite I] (hcont : ∀ i, ContinuousOn (f i) (D i))
    (hr : ∀ i, range (T i).inclusion ⊆ D i) {y : M} (hy : y ∈ familyRegion T f)
    (hy' : ∀ (i : I) (j : Fin (T i).count) (z : Torus),
      y ≠ f i ((T i).cuspMap j (z, halfZero))) : y ∈ interior (familyRegion T f) := by
  unfold familyRegion at *
  rw [interior_compl]
  intro hcl
  rw [closure_iUnion_of_finite] at hcl
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcl
  have hK : IsCompact (f i '' range (T i).inclusion) :=
    (isCompact_range (T i).inclusion.continuous).image_of_continuousOn ((hcont i).mono (hr i))
  have hsub : f i '' ((T i).inclusion '' ((T i).core.interior : Set (T i).core.Carrier)) ⊆
      f i '' range (T i).inclusion := image_mono (image_subset_range _ _)
  have := closure_minimal hsub hK.isClosed hi
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := this
  by_cases hx : x ∈ ((T i).core.interior : Set (T i).core.Carrier)
  · exact hy (mem_iUnion.mpr ⟨i, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩)
  · have hb : x ∈ (T i).core.model.boundary (T i).core.Carrier := by
      rw [← (T i).core.model.compl_interior]; exact hx
    rw [(T i).boundary_exhausted] at hb
    obtain ⟨_, ⟨j, rfl⟩, z, rfl⟩ := hb
    exact hy' i j z (by rw [← (T i).cusp_zero])

theorem exists_family_bicollar [Finite I] [Nonempty (TorusIdx T)]
    (hDo : ∀ i, IsOpen (D i)) (hcont : ∀ i, ContinuousOn (f i) (D i))
    (hinj : ∀ i, InjOn (f i) (D i))
    (hdisj : ∀ i i', i ≠ i' → Disjoint (f i '' D i) (f i' '' D i'))
    (hr : ∀ i, range (T i).inclusion ⊆ D i) :
    ∃ σ : OpenPartialHomeomorph ((TorusIdx T × Torus) × ℝ) M,
      σ.source = {p | -1 < p.2 ∧ p.2 < 1} ∧
      (∀ (j : TorusIdx T) (z : Torus),
        σ ((j, z), 0) = f j.1 ((T j.1).cuspMap j.2 (z, halfZero))) ∧
      (∀ p ∈ σ.source, σ p ∈ familyRegion T f ↔ 0 ≤ p.2) ∧
      IsClosed (familyRegion T f) ∧
      familyRegion T f \ range (fun x : TorusIdx T × Torus => σ (x, 0)) ⊆
        interior (familyRegion T f) := by
  obtain ⟨c, hc0, hc1, hcD⟩ := exists_uniform_scale T D hDo hr
  have : Nonempty ((TorusIdx T × Torus) × ℝ) := ⟨((Classical.arbitrary _, (1, 1)), 0)⟩
  let σ : OpenPartialHomeomorph ((TorusIdx T × Torus) × ℝ) M :=
    DifferentialGeometry.RicciFlow.LongTime.ofInjOnSigma (sigmaFun T f c) (sigmaSource T) (isOpen_sigmaSource T)
      (continuousOn_sigmaFun hcont hc0 hc1 hcD)
      (injOn_sigmaFun hinj hdisj hc0 hc1 hcD)
  have hσ : ∀ p, σ p = sigmaFun T f c p := fun _ => rfl
  have hzero : ∀ (j : TorusIdx T) (z : Torus),
      σ ((j, z), 0) = f j.1 ((T j.1).cuspMap j.2 (z, halfZero)) := by
    intro j z
    rw [hσ]
    change f j.1 (bicollar (T j.1) j.2 (z, c * 0)) = _
    rw [mul_zero, bicollar_zero_eq_cusp]
  refine ⟨σ, rfl, hzero, ?_, isOpen_familyRegion_compl T D f hcont hinj hr, ?_⟩
  · rintro ⟨⟨⟨i, q⟩, z⟩, s⟩ hp
    rw [hσ]
    change f i (bicollar (T i) q (z, c * s)) ∈ familyRegion T f ↔ 0 ≤ s
    have hsrc : (z, c * s) ∈ (bicollar (T i) q).source :=
      scaled_mem_source hc0 hc1 hp
    have ha := hcD ⟨i, q⟩ z (c * s) (abs_scaled_lt hc0 hp)
    constructor
    · intro hmem
      by_contra hneg
      have hs : s < 0 := not_le.1 hneg
      have hcs : (z, c * s).2 < 0 := by change c * s < 0; nlinarith
      obtain ⟨y, hy, hyeq⟩ := bicollar_neg_mem (T i) q hsrc hcs
      exact hmem (mem_iUnion.mpr ⟨i, ⟨_, ⟨y, hy, rfl⟩, by rw [hyeq]⟩⟩)
    · intro hs hmem
      obtain ⟨i', ⟨_, ⟨y, hy, rfl⟩, h⟩⟩ := mem_iUnion.mp hmem
      have hyD : (T i').inclusion y ∈ D i' := hr i' ⟨y, rfl⟩
      by_cases hii : i' = i
      · subst hii
        have := hinj i' hyD ha h
        refine bicollar_nonneg_not_mem (T i') q (p := (z, c * s)) (by
          change 0 ≤ c * s; positivity) ⟨y, hy, this⟩
      · exact Set.disjoint_left.mp (hdisj i' i hii) ⟨_, hyD, rfl⟩ ⟨_, ha, h.symm⟩
  · rintro y ⟨hy, hy'⟩
    refine familyRegion_frontier T D f hcont hr hy (fun i j z hyz => hy' ?_)
    exact ⟨((⟨i, j⟩, z)), (hzero ⟨i, j⟩ z).trans hyz.symm⟩

end FamilyFinal

end DifferentialGeometry.Geometry.Hyperbolic

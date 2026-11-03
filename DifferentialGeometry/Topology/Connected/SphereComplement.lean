module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Topology

theorem isPathConnected_sphere_compl_finite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (h : 2 < Module.finrank ℝ E) (s : Set (Metric.sphere (0 : E) 1))
    (hs : s.Finite) :
    IsPathConnected (sᶜ : Set (Metric.sphere (0 : E) 1)) := by
  classical
  have hn : 1 < n := by
    have := Fact.out (p := (Module.finrank ℝ E = n + 1))
    omega
  have hrankE : 1 < Module.rank ℝ E :=
    Module.one_lt_rank_of_one_lt_finrank (by omega)
  have hsphere : IsPathConnected (Metric.sphere (0 : E) 1) :=
    isPathConnected_sphere hrankE 0 zero_le_one
  have hsphereSub : IsPathConnected (univ : Set (Metric.sphere (0 : E) 1)) := by
    simpa using hsphere.preimage_coe (subset_refl (Metric.sphere (0 : E) 1))
  by_cases hs0 : s = ∅
  · subst s
    simpa using hsphereSub
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hs0
  let e := stereographic' n p
  let T : Set (EuclideanSpace ℝ (Fin n)) := e '' (s \ {p})
  have hTfin : T.Finite := (hs.subset sdiff_subset).image e
  have hrankT : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa only [finrank_euclideanSpace_fin] using hn
  have htarget : IsPathConnected (Tᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    hTfin.countable.isPathConnected_compl_of_one_lt_rank hrankT
  let U : Set (Metric.sphere (0 : E) 1) := sᶜ
  have hU_source : U ⊆ e.source := by
    intro x hx
    change x ∈ (stereographic' n p).source
    rw [stereographic'_source]
    intro hxp
    exact hx (hxp ▸ hp)
  have himage : e '' U = Tᶜ := by
    ext y
    constructor
    · rintro ⟨x, hxU, rfl⟩
      rw [mem_compl_iff]
      change e x ∉ e '' (s \ {p})
      rintro ⟨z, hz, hzx⟩
      have hxsource : x ∈ e.source := hU_source hxU
      have hzsource : z ∈ e.source := by
        change z ∈ (stereographic' n p).source
        rw [stereographic'_source]
        intro hzp
        exact hz.2 (by simp [hzp])
      have hxz : x = z := e.injOn hxsource hzsource hzx.symm
      exact hxU (by rw [hxz]; exact hz.1)
    · intro hy
      rw [mem_compl_iff] at hy
      change y ∉ e '' (s \ {p}) at hy
      let x := e.symm y
      have hytarget : y ∈ e.target := by
        change y ∈ (stereographic' n p).target
        rw [stereographic'_target]
        exact mem_univ y
      have hxsource : x ∈ e.source := e.map_target hytarget
      have hxp : x ≠ p := by
        change x ∈ (stereographic' n p).source at hxsource
        rw [stereographic'_source] at hxsource
        simpa using hxsource
      have hxnotS : x ∉ s := by
        intro hxS
        apply hy
        exact ⟨x, ⟨hxS, hxp⟩, e.right_inv hytarget⟩
      exact ⟨x, hxnotS, e.right_inv hytarget⟩
  let hU : U ≃ₜ (Tᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    e.homeomorphOfImageSubsetSource hU_source himage
  have htargetSub : IsPathConnected (univ : Set (Tᶜ : Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa using htarget.preimage_coe (subset_refl (Tᶜ : Set (EuclideanSpace ℝ (Fin n))))
  have hUsub : IsPathConnected (univ : Set U) := by
    simpa using (hU.symm.isPathConnected_image).mpr htargetSub
  have hUambient : IsPathConnected
      ((Subtype.val : U → Metric.sphere (0 : E) 1) '' univ) :=
    hUsub.image continuous_subtype_val
  simpa only [U, image_univ, Subtype.range_coe, Set.compl_def] using hUambient

end DifferentialGeometry.Topology

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ConvexCone
public import DifferentialGeometry.Topology.PiecewiseLinear.PolytopeBoundary
public import Mathlib.Analysis.Convex.Star
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.StdSimplexCone
public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricConnectivity
public import DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain
public import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation

@[expose] public section

section ConvexPolytope

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_frontier_and_isPLBall_of_convex {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {C : Set E} (hC : Convex ℝ C)
    (hcompact : IsCompact C) (hinter : (interior C).Nonempty)
    (hfront : IsPolyhedron (frontier C)) :
    IsPLSphere n (frontier C) ∧ IsPLBall (n + 1) C := by
  classical
  obtain ⟨p, hp⟩ := hinter
  obtain ⟨L, hLfin, hLspace⟩ := hfront.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  let hpL := isConeBase_of_space_subset_frontier_convex hC hcompact.isClosed hp L hLspace.le
  let _ : Finite (coneComplex hpL).faces := (coneComplex_faces_finite hpL hLfin).to_subtype
  have hcone : (coneComplex hpL).space = C :=
    coneComplex_space_eq_of_convex hC hcompact (interior_subset hp) hpL hLspace
  have hlink : SimplicialComplex.geometricLink (coneComplex hpL) {p} = L := by
    apply Geometry.SimplicialComplex.ext
    exact geometricLink_coneComplex_faces hpL
  have hL : IsPLSphere n L.space := by
    rw [← hlink]
    exact isPLSphere_geometricLink_of_mem_nhds hn (coneComplex hpL) (Or.inr (Or.inl rfl))
      (hcone.symm ▸ mem_interior_iff_mem_nhds.mp hp)
  exact ⟨hLspace ▸ hL, hcone ▸ hpL.isPLBall_of_isPLSphere hL⟩

theorem IsHPolytope.isPLSphere_frontier {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {C : Set E} (hC : IsHPolytope C)
    (hinter : (interior C).Nonempty) : IsPLSphere n (frontier C) :=
  (isPLSphere_frontier_and_isPLBall_of_convex hn hC.convex hC.isCompact hinter
    hC.isPolyhedron_frontier).1

theorem IsHPolytope.isPLBall {C : Set E} (hC : IsHPolytope C)
    (hinter : (interior C).Nonempty) : IsPLBall (Module.finrank ℝ E) C := by
  classical
  cases hn : Module.finrank ℝ E with
  | zero =>
    let _ : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hn
    obtain ⟨p, hp⟩ := hinter
    have heq : C = {p} := Subset.antisymm (fun _ _ => Subsingleton.elim _ _)
      (singleton_subset_iff.mpr (interior_subset hp))
    rw [heq]
    simpa only [Finset.coe_singleton, convexHull_singleton] using
      isPLBall_convexHull_of_affineIndependent ({p} : Finset E)
        (affineIndependent_of_subsingleton ℝ _) (by simp : ({p} : Finset E).card = 0 + 1)
  | succ n =>
    exact (isPLSphere_frontier_and_isPLBall_of_convex hn hC.convex hC.isCompact hinter
      hC.isPolyhedron_frontier).2

end DifferentialGeometry.Topology.PiecewiseLinear

end ConvexPolytope

section StandardSimplexCollar

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def stdSimplexCenter (n : ℕ) : Fin (n + 1) → ℝ := fun _ => ((n : ℝ) + 1)⁻¹

private noncomputable def stdDepth {n : ℕ} (z : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty z

private theorem stdDepth_le {n : ℕ} (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    stdDepth z ≤ z i :=
  Finset.inf'_le z (Finset.mem_univ i)

private theorem exists_eq_stdDepth {n : ℕ} (z : Fin (n + 1) → ℝ) :
    ∃ i, z i = stdDepth z := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    (H := Finset.univ_nonempty) (f := z)
  exact ⟨i, hi.symm⟩

private theorem le_stdDepth {n : ℕ} {z : Fin (n + 1) → ℝ} {a : ℝ}
    (h : ∀ i, a ≤ z i) : a ≤ stdDepth z := by
  obtain ⟨i, hi⟩ := exists_eq_stdDepth z
  rw [← hi]
  exact h i

private theorem stdSimplexCenter_apply {n : ℕ} (i : Fin (n + 1)) :
    stdSimplexCenter n i = ((n : ℝ) + 1)⁻¹ := rfl

private theorem sum_stdSimplexCenter (n : ℕ) : ∑ i : Fin (n + 1), stdSimplexCenter n i = 1 := by
  simp only [stdSimplexCenter_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [nsmul_eq_mul]
  field_simp
  norm_num

private theorem stdSimplexCenter_mem_stdSimplex (n : ℕ) :
    stdSimplexCenter n ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) := by
  refine ⟨fun _ => ?_, sum_stdSimplexCenter n⟩
  rw [stdSimplexCenter_apply]
  positivity

theorem stdSimplexCenter_succ_eq_stdCenter (n : ℕ) : stdSimplexCenter (n + 1) = stdCenter n := by
  funext i
  simp [stdSimplexCenter, stdCenter]
  ring

noncomputable def radialCollar {n : ℕ} (B : Set (Fin (n + 1) → ℝ))
    (τ : (Fin (n + 1) → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {z | ∃ b ∈ B, ∃ t : ℝ, 1 - τ b ≤ t ∧ t ≤ 1 ∧
    stdSimplexCenter n + t • (b - stdSimplexCenter n) = z}

private noncomputable def stdRadialPoint {n : ℕ} (b : Fin (n + 1) → ℝ) (t : ℝ) :
    Fin (n + 1) → ℝ :=
  stdSimplexCenter n + t • (b - stdSimplexCenter n)

private theorem stdRadialPoint_apply {n : ℕ} (b : Fin (n + 1) → ℝ) (t : ℝ)
    (i : Fin (n + 1)) :
    stdRadialPoint b t i = ((n : ℝ) + 1)⁻¹ + t * (b i - ((n : ℝ) + 1)⁻¹) := by
  simp only [stdRadialPoint, stdSimplexCenter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]

private theorem stdDepth_stdRadialPoint {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : b ∈ stdSimplexBoundary n) {t : ℝ} (ht : 0 ≤ t) :
    stdDepth (stdRadialPoint b t) = (1 - t) / ((n : ℝ) + 1) := by
  obtain ⟨hbΔ, i, hi⟩ := hb
  have hN : 0 < (n : ℝ) + 1 := by positivity
  apply le_antisymm
  · calc stdDepth (stdRadialPoint b t) ≤ stdRadialPoint b t i := stdDepth_le _ i
      _ = (1 - t) / ((n : ℝ) + 1) := by
          rw [stdRadialPoint_apply, hi]
          ring
  · refine le_stdDepth fun j => ?_
    rw [stdRadialPoint_apply]
    have hb0 : 0 ≤ b j := hbΔ.1 j
    have htb : 0 ≤ t * b j := mul_nonneg ht hb0
    field_simp
    nlinarith

private noncomputable def stdRadialProjection {n : ℕ} (z : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  stdSimplexCenter n + (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ • (z - stdSimplexCenter n)

private theorem stdRadialProjection_apply {n : ℕ} (z : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    stdRadialProjection z i =
      ((n : ℝ) + 1)⁻¹ + (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ *
        (z i - ((n : ℝ) + 1)⁻¹) := by
  simp only [stdRadialProjection, stdSimplexCenter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]

private theorem stdRadialProjection_mem {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)))
    (hd : stdDepth z < ((n : ℝ) + 1)⁻¹) :
    stdRadialProjection z ∈ stdSimplexBoundary n := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < 1 - ((n : ℝ) + 1) * stdDepth z := by
    have := mul_lt_mul_of_pos_left hd hN
    field_simp at this
    linarith
  have hsne : 1 - ((n : ℝ) + 1) * stdDepth z ≠ 0 := hs.ne'
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [stdRadialProjection_apply]
    have h1 := stdDepth_le z i
    have h2 : (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ *
        (stdDepth z - ((n : ℝ) + 1)⁻¹) = -(((n : ℝ) + 1)⁻¹) := by
      field_simp
      ring
    have h3 : (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ *
          (stdDepth z - ((n : ℝ) + 1)⁻¹) ≤
        (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ * (z i - ((n : ℝ) + 1)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs.le)
    linarith
  · have hc : (∑ i : Fin (n + 1), ((n : ℝ) + 1)⁻¹) = 1 := by
      simpa [stdSimplexCenter_apply] using sum_stdSimplexCenter n
    calc ∑ i : Fin (n + 1), stdRadialProjection z i
        = ∑ i : Fin (n + 1), (((n : ℝ) + 1)⁻¹ +
            (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ *
              (z i - ((n : ℝ) + 1)⁻¹)) := by
            simp only [stdRadialProjection_apply]
      _ = (∑ i : Fin (n + 1), ((n : ℝ) + 1)⁻¹) +
            (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ *
              ∑ i : Fin (n + 1), (z i - ((n : ℝ) + 1)⁻¹) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 1 + (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ *
            (∑ i : Fin (n + 1), z i - (∑ i : Fin (n + 1), ((n : ℝ) + 1)⁻¹)) := by
            rw [Finset.sum_sub_distrib, hc]
      _ = 1 + (1 - ((n : ℝ) + 1) * stdDepth z)⁻¹ * (1 - 1) := by
            rw [hz.2, hc]
      _ = 1 := by ring
  · obtain ⟨i, hi⟩ := exists_eq_stdDepth z
    refine ⟨i, ?_⟩
    rw [stdRadialProjection_apply, hi]
    field_simp
    ring

private theorem stdRadialPoint_projection {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hd : stdDepth z < ((n : ℝ) + 1)⁻¹) :
    stdRadialPoint (stdRadialProjection z) (1 - ((n : ℝ) + 1) * stdDepth z) = z := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hsne : 1 - ((n : ℝ) + 1) * stdDepth z ≠ 0 := by
    have := mul_lt_mul_of_pos_left hd hN
    field_simp at this
    linarith
  funext i
  rw [stdRadialPoint_apply, stdRadialProjection_apply]
  field_simp
  ring

private theorem eq_of_stdRadialPoint_eq {n : ℕ} {b b' : Fin (n + 1) → ℝ}
    (hb : b ∈ stdSimplexBoundary n) (hb' : b' ∈ stdSimplexBoundary n)
    {t t' : ℝ} (ht : 0 < t) (ht' : 0 ≤ t')
    (h : stdRadialPoint b t = stdRadialPoint b' t') : b = b' ∧ t = t' := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have htt : t = t' := by
    have h1 := congrArg stdDepth h
    rw [stdDepth_stdRadialPoint hb ht.le, stdDepth_stdRadialPoint hb' ht'] at h1
    field_simp at h1
    linarith
  subst htt
  refine ⟨?_, rfl⟩
  funext i
  have h2 := congrFun h i
  rw [stdRadialPoint_apply, stdRadialPoint_apply] at h2
  have h3 : t * (b i - b' i) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

private theorem stdDepth_le_of_mem_radialCollar {n : ℕ} {B : Set (Fin (n + 1) → ℝ)}
    {τ : (Fin (n + 1) → ℝ) → ℝ} (hB : B ⊆ stdSimplexBoundary n)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) {z : Fin (n + 1) → ℝ} (hz : z ∈ radialCollar B τ) :
    stdDepth z ≤ 1 / (2 * ((n : ℝ) + 1)) := by
  obtain ⟨b, hb, t, ht1, ht2, rfl⟩ := hz
  change stdDepth (stdRadialPoint b t) ≤ 1 / (2 * ((n : ℝ) + 1))
  rw [stdDepth_stdRadialPoint (hB hb) (by linarith [hτ1 b])]
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have ht : 1 / 2 ≤ t := by linarith [hτ1 b]
  field_simp
  nlinarith

theorem starConvex_sdiff_radialCollar {n : ℕ} {B : Set (Fin (n + 1) → ℝ)}
    {τ : (Fin (n + 1) → ℝ) → ℝ} (hB : B ⊆ stdSimplexBoundary n)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) :
    StarConvex ℝ (stdSimplexCenter n)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) \ radialCollar B τ) := by
  have hcΔ : stdSimplexCenter n ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) :=
    stdSimplexCenter_mem_stdSimplex n
  intro y ⟨hyΔ, hyM⟩ a b ha hb hab
  refine ⟨(Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))) hcΔ hyΔ ha hb hab,
    fun hw => ?_⟩
  have hwd := stdDepth_le_of_mem_radialCollar hB hτ1 hw
  have hyd0 : 0 ≤ stdDepth y := le_stdDepth fun i => hyΔ.1 i
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hN : 0 < (n : ℝ) + 1 := by positivity
  by_cases hyc : stdDepth y < ((n : ℝ) + 1)⁻¹
  · have hs0 : 0 < 1 - ((n : ℝ) + 1) * stdDepth y := by
      have := mul_lt_mul_of_pos_left hyc hN
      field_simp at this
      linarith
    have hsne : 1 - ((n : ℝ) + 1) * stdDepth y ≠ 0 := hs0.ne'
    have hπ := stdRadialProjection_mem hyΔ hyc
    have hweq : (1 - b) • stdSimplexCenter n + b • y =
        stdRadialPoint (stdRadialProjection y) (b * (1 - ((n : ℝ) + 1) * stdDepth y)) := by
      funext i
      rw [stdRadialPoint_apply, stdRadialProjection_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexCenter]
      field_simp
      ring
    obtain ⟨b₀, hb₀, t₀, ht₀1, ht₀2, hρ⟩ := hw
    rw [hweq] at hρ
    obtain ⟨hbb, htt⟩ := eq_of_stdRadialPoint_eq (hB hb₀) hπ
      (by linarith [hτ1 b₀]) (mul_nonneg hb hs0.le) hρ
    apply hyM
    have hb1 : b ≤ 1 := by linarith
    have hbs : b * (1 - ((n : ℝ) + 1) * stdDepth y) ≤
        1 - ((n : ℝ) + 1) * stdDepth y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hs0.le]
    have ht_le : 1 - ((n : ℝ) + 1) * stdDepth y ≤ 1 := by
      have := mul_nonneg hN.le hyd0
      linarith
    refine ⟨stdRadialProjection y, hbb ▸ hb₀, 1 - ((n : ℝ) + 1) * stdDepth y, ?_,
      ht_le, ?_⟩
    · rw [← hbb]
      linarith
    · simpa only [stdRadialPoint] using stdRadialPoint_projection hyc
  · have hge : ∀ i, ((n : ℝ) + 1)⁻¹ ≤ y i := fun i =>
      (not_lt.mp hyc).trans (stdDepth_le y i)
    have hwN : ((n : ℝ) + 1)⁻¹ ≤
        stdDepth ((1 - b) • stdSimplexCenter n + b • y) := by
      refine le_stdDepth fun i => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexCenter]
      have := mul_le_mul_of_nonneg_left (hge i) hb
      linarith
    have hlt : 1 / (2 * ((n : ℝ) + 1)) < ((n : ℝ) + 1)⁻¹ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
      field_simp
      nlinarith
    linarith

end DifferentialGeometry.Topology.PiecewiseLinear

end StandardSimplexCollar

section PolyhedronLocalConnectedness

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPolyhedron.locallyPathConnectedSpace [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsPolyhedron P) : LocallyPathConnectedSpace P := by
  obtain ⟨K, hKfin, hK⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  rw [← hK]
  exact DifferentialGeometry.Topology.SimplicialComplex.locallyPathConnectedSpace_geometricSpace K

theorem locallyConnectedSpace_space (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    LocallyConnectedSpace K.space := by
  let _ : LocallyPathConnectedSpace K.space :=
    DifferentialGeometry.Topology.SimplicialComplex.locallyPathConnectedSpace_geometricSpace K
  exact inferInstance

theorem IsPolyhedron.locallyConnectedSpace [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsPolyhedron P) : LocallyConnectedSpace P := by
  let _ : LocallyPathConnectedSpace P := hP.locallyPathConnectedSpace
  exact inferInstance

end DifferentialGeometry.Topology.PiecewiseLinear

end PolyhedronLocalConnectedness

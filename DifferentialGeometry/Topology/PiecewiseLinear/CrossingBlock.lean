module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.InteriorTwoSided

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_stable_crossing_block_of_transverse_sheets
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → M} {y : M}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hy : y ∈ e.source)
    (h : HasPLDoubleCrossingAt (e ∘ g) (S ∩ g ⁻¹' e.source) (e y))
    (hi : (S ∩ g ⁻¹' e.source) ∩ (e ∘ g) ⁻¹' {e y} ⊆
      interior (S ∩ g ⁻¹' e.source)) :
    ∃ (Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (U : Set (EuclideanSpace ℝ (Fin 3))),
      y ∈ Ψ.source ∧ IsOpen U ∧ U ⊆ Ψ.target ∧ Ψ y = 0 ∧
        Ψ '' (g '' S ∩ Ψ.source) ∩ U =
          ({z : EuclideanSpace ℝ (Fin 3) | z 0 = 0} ∪
            {z : EuclideanSpace ℝ (Fin 3) | z 1 = 0}) ∩ U := by
  classical
  let F := EuclideanSpace ℝ (Fin 3)
  let f : EuclideanSpace ℝ (Fin 2) → F := e ∘ g
  let P : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ g ⁻¹' e.source
  have htwo : HasPLTwoSidedDoubleCrossingAt f P (e y) := by
    refine h.hasPLTwoSidedDoubleCrossingAt ?_ hi
    exact finrank_euclideanSpace_fin
  obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds,
    hfA, hfB, hcross, hcover⟩ := htwo
  obtain ⟨O₀, V₀, h₀, L, hO₀, hV₀, hyO₀, hh₀, hh₀y, hnear⟩ :=
    hcross.exists_linearEquiv_normalForm
  have hev : ∀ᶠ z in 𝓝 (e y),
      z ∈ e.target ∧ z ∈ O₀ ∧ (z ∈ f '' A ↔ (L (h₀ z)).2.2 = 0) ∧
        (z ∈ f '' B ↔ (L (h₀ z)).2.1 = 0) ∧
          P ∩ f ⁻¹' {z} ⊆ A ∪ B := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hy), hO₀.mem_nhds hyO₀,
      hnear, hcover] with z hzt hzO hzn hzc
    exact ⟨hzt, hzO, hzn.1, hzn.2, hzc⟩
  obtain ⟨O, hOsub, hO, hO_mem⟩ := mem_nhds_iff.mp hev
  have hOtgt : O ⊆ e.target := fun z hz => (hOsub hz).1
  have hOU : O ⊆ O₀ := fun z hz => (hOsub hz).2.1
  let φ : F → ℝ × ℝ × ℝ := fun z => L (h₀ z)
  have hV' : IsOpen (L '' V₀) :=
    L.toContinuousLinearEquiv.toHomeomorph.isOpenMap V₀ hV₀
  have hφ : IsPLHomeomorphOn φ O₀ (L '' V₀) :=
    hh₀.trans (isPLHomeomorphOn_linearEquiv L hV₀)
  have hO' : IsOpen (φ '' O) := hφ.isOpen_image_of_isOpen hV' hO hOU
  have hφO : IsPLHomeomorphOn φ O (φ '' O) := hφ.restrict_isOpen hO hOU hO'
  let c₀ : OpenPartialHomeomorph F (ℝ × ℝ × ℝ) :=
    hφO.toOpenPartialHomeomorph hO hO'
  let perm : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.2.2, p.2.1, p.1]
      invFun := fun z => (z 2, z 1, z 0)
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro r p
        ext i
        fin_cases i <;> simp
      left_inv := by
        intro p
        ext <;> simp
      right_inv := by
        intro z
        funext i
        fin_cases i <;> simp }
  let toE : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] F :=
    perm.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv
  have htoE0 : ∀ p : ℝ × ℝ × ℝ, (toE p) 0 = p.2.2 := by
    intro p
    simp [toE, perm]
  have htoE1 : ∀ p : ℝ × ℝ × ℝ, (toE p) 1 = p.2.1 := by
    intro p
    simp [toE, perm]
  let coord : OpenPartialHomeomorph (ℝ × ℝ × ℝ) F :=
    toE.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph
  let c : OpenPartialHomeomorph F F := c₀.trans coord
  let Ψ : OpenPartialHomeomorph M F := e.trans c
  let U : Set F := toE '' (φ '' O)
  have hc₀source : c₀.source = O := rfl
  have hcsource : c.source = O := by
    simp [c, hc₀source, coord]
  have hcapply : ∀ z ∈ O, c z = toE (φ z) := by
    intro z hz
    change coord (c₀ z) = toE (φ z)
    change toE (φ z) = toE (φ z)
    rfl
  have hΨsource : ∀ x, x ∈ Ψ.source ↔ x ∈ e.source ∧ e x ∈ O := by
    intro x
    change x ∈ (e.trans c).source ↔ x ∈ e.source ∧ e x ∈ O
    rw [OpenPartialHomeomorph.trans_source, hcsource]
    simp only [mem_inter_iff, mem_preimage]
  have hΨapply : ∀ x ∈ Ψ.source, Ψ x = toE (φ (e x)) := by
    intro x hx
    change (e.trans c) x = toE (φ (e x))
    rw [OpenPartialHomeomorph.trans_apply]
    exact hcapply (e x) ((hΨsource x).mp hx).2
  have hΨy : y ∈ Ψ.source := by
    rw [hΨsource]
    exact ⟨hy, hO_mem⟩
  have hΨ0 : Ψ y = 0 := by
    rw [hΨapply y hΨy]
    simp [φ, hh₀y, toE]
  have hφopen : IsOpen (φ '' O) := hO'
  have hUopen : IsOpen U :=
    toE.toContinuousLinearEquiv.toHomeomorph.isOpenMap (φ '' O) hφopen
  have hUtarget : U ⊆ Ψ.target := by
    rintro q ⟨p, ⟨z, hzO, rfl⟩, rfl⟩
    have hzsrc : z ∈ c.source := by
      rw [hcsource]
      exact hzO
    have hcz : c z = toE (φ z) := hcapply z hzO
    have hqctarget : toE (φ z) ∈ c.target := by
      rw [← hcz]
      exact c.map_source hzsrc
    have hqetarget : c.symm (toE (φ z)) ∈ e.target := by
      rw [← hcz]
      rw [c.left_inv hzsrc]
      exact hOtgt hzO
    change toE (φ z) ∈ (e.trans c).target
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨hqctarget, hqetarget⟩
  refine ⟨Ψ, U, hΨy, hUopen, hUtarget, hΨ0, ?_⟩
  ext q
  constructor
  · rintro ⟨hqimg, hqU'⟩
    rcases hqimg with ⟨x, hx, rfl⟩
    rcases hx.1 with ⟨s, hsS, rfl⟩
    have hxsrc : g s ∈ Ψ.source := hx.2
    have hgsrc : g s ∈ e.source := (hΨsource (g s)).mp hxsrc |>.1
    have hexO : e (g s) ∈ O := (hΨsource (g s)).mp hxsrc |>.2
    have hsP : s ∈ P := ⟨hsS, hgsrc⟩
    have hsAB : s ∈ A ∪ B := (hOsub hexO).2.2.2.2 ⟨hsP, rfl⟩
    rw [hΨapply (g s) hxsrc]
    have hA0 : (toE (φ (e (g s)))) 0 = (φ (e (g s))).2.2 := htoE0 _
    have hA1 : (toE (φ (e (g s)))) 1 = (φ (e (g s))).2.1 := htoE1 _
    rcases hsAB with hsA | hsB
    · have hplane : (φ (e (g s))).2.2 = 0 :=
        (hOsub hexO).2.2.1.mp ⟨s, hsA, rfl⟩
      refine ⟨Or.inl ?_, hqU'⟩
      change (toE (φ (e (g s)))) 0 = 0
      rw [hA0, hplane]
    · have hplane : (φ (e (g s))).2.1 = 0 :=
        (hOsub hexO).2.2.2.1.mp ⟨s, hsB, rfl⟩
      refine ⟨Or.inr ?_, hqU'⟩
      change (toE (φ (e (g s)))) 1 = 0
      rw [hA1, hplane]
  · rintro ⟨hqplane, hqU'⟩
    obtain ⟨p, ⟨z, hzO, rfl⟩, rfl⟩ := hqU'
    have hqU' : toE (φ z) ∈ U := ⟨φ z, ⟨z, hzO, rfl⟩, rfl⟩
    have hzmem : z ∈ f '' A ∪ f '' B := by
      rcases hqplane with h0 | h1
      · have h0' : (φ z).2.2 = 0 := by
          change (toE (φ z)) 0 = 0 at h0
          rwa [htoE0] at h0
        exact Or.inl ((hOsub hzO).2.2.1.mpr h0')
      · have h1' : (φ z).2.1 = 0 := by
          change (toE (φ z)) 1 = 0 at h1
          rwa [htoE1] at h1
        exact Or.inr ((hOsub hzO).2.2.2.1.mpr h1')
    rcases hzmem with hzA | hzB
    · rcases hzA with ⟨s, hsA, hsEq⟩
      have hzEq : e (g s) = z := hsEq
      have hsP : s ∈ P := hAP hsA
      have hxsrc : g s ∈ Ψ.source := by
        rw [hΨsource]
        exact ⟨hsP.2, by rw [hzEq]; exact hzO⟩
      refine ⟨⟨g s, ⟨⟨s, hsP.1, rfl⟩, hxsrc⟩, ?_⟩, hqU'⟩
      rw [hΨapply (g s) hxsrc, hzEq]
    · rcases hzB with ⟨s, hsB, hsEq⟩
      have hzEq : e (g s) = z := hsEq
      have hsP : s ∈ P := hBP hsB
      have hxsrc : g s ∈ Ψ.source := by
        rw [hΨsource]
        exact ⟨hsP.2, by rw [hzEq]; exact hzO⟩
      refine ⟨⟨g s, ⟨⟨s, hsP.1, rfl⟩, hxsrc⟩, ?_⟩, hqU'⟩
      rw [hΨapply (g s) hxsrc, hzEq]

end DifferentialGeometry.Topology.PiecewiseLinear

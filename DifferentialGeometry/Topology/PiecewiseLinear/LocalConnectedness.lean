module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactEmbeddingApproximation

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_isOpen_isPreconnected_inter_interior_euclidean
    {n : ℕ} {Dom : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hDom : IsPLBall (n + 1) Dom) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Dom)
    {V₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hV₀ : V₀ ∈ 𝓝 x) :
    ∃ V : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen V ∧ x ∈ V ∧ V ⊆ V₀ ∧
      IsPreconnected (V ∩ interior Dom) := by
  obtain ⟨φ, hφ⟩ := hDom
  have hφc : ContinuousOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) :=
    hφ.isPiecewiseAffineOn.continuousOn
  have hinv : ContinuousOn
      (Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))) Dom := by
    have h := continuousOn_invFunOn_image_of_isCompact
      (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin (n + 2))) hφc hφ.bijOn.injOn
    rwa [hφ.bijOn.image_eq] at h
  have hxex : ∃ a ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)), φ a = x :=
    hφ.bijOn.surjOn hx
  obtain ⟨hy, hφy⟩ := Function.invFunOn_pos hxex
  have hcw : φ ⁻¹' interior V₀ ∈
      𝓝[Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))]
        Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) x :=
    hφc _ hy (by
      rw [hφy]
      exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV₀))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.mp hcw
  obtain ⟨V₁, hV₁, hV₁eq⟩ := continuousOn_iff'.mp hinv
    (Metric.ball
      (Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) x) r)
    Metric.isOpen_ball
  refine ⟨V₁ ∩ interior V₀, hV₁.inter isOpen_interior, ⟨?_, ?_⟩,
    inter_subset_right.trans interior_subset, ?_⟩
  · have hxmem : x ∈ Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) ⁻¹'
        Metric.ball
          (Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) x) r ∩ Dom :=
      ⟨Metric.mem_ball_self hr, hx⟩
    rw [hV₁eq] at hxmem
    exact hxmem.1
  · exact mem_interior_iff_mem_nhds.mpr hV₀
  · have hint : φ '' Analysis.Convex.openSimplex (stdVertices n) = interior Dom :=
      hφ.image_openSimplex_eq_interior
    have heq : (V₁ ∩ interior V₀) ∩ interior Dom =
        φ '' (Analysis.Convex.openSimplex (stdVertices n) ∩
          Metric.ball
            (Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) x) r) := by
      ext z
      constructor
      · rintro ⟨⟨hzV₁, -⟩, hzint⟩
        have hzDom : z ∈ Dom := interior_subset hzint
        rw [← hint] at hzint
        obtain ⟨w, hw, rfl⟩ := hzint
        have hwS : w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
          openSimplex_stdVertices_subset_stdSimplex hw
        have hball : φ w ∈ Function.invFunOn φ
              (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) ⁻¹'
              Metric.ball
                (Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) x) r ∩
            Dom := by
          rw [hV₁eq]
          exact ⟨hzV₁, hzDom⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        have := hball.1
        rwa [mem_preimage, hφ.bijOn.injOn.leftInvOn_invFunOn hwS] at this
      · rintro ⟨w, ⟨hw, hwr⟩, rfl⟩
        have hwS : w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
          openSimplex_stdVertices_subset_stdSimplex hw
        have hφwDom : φ w ∈ Dom := hφ.bijOn.mapsTo hwS
        refine ⟨⟨?_, ?_⟩, hint ▸ ⟨w, hw, rfl⟩⟩
        · have hmem : φ w ∈ Function.invFunOn φ
              (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) ⁻¹'
              Metric.ball
                (Function.invFunOn φ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) x) r ∩
            Dom := by
            refine ⟨?_, hφwDom⟩
            rw [mem_preimage, hφ.bijOn.injOn.leftInvOn_invFunOn hwS]
            exact hwr
          rw [hV₁eq] at hmem
          exact hmem.1
        · exact hrsub ⟨hwr, hwS⟩
    rw [heq]
    exact ((convex_openSimplex _).inter (convex_ball _ _)).isPreconnected.image _
      (hφc.mono (inter_subset_left.trans openSimplex_stdVertices_subset_stdSimplex))

theorem IsPLBall.exists_isOpen_isPreconnected_inter_interior_of_finiteDimensional {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Dom : Set E} (hDom : IsPLBall n Dom) {x : E} (hx : x ∈ Dom) {V₀ : Set E}
    (hV₀ : V₀ ∈ 𝓝 x) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ V₀ ∧ IsPreconnected (V ∩ interior Dom) := by
  classical
  rcases n with _ | m
  · have hsingle : Dom.Subsingleton := hDom.subsingleton_of_zero
    obtain ⟨V, hVV₀, hVopen, hxV⟩ := mem_nhds_iff.mp hV₀
    exact ⟨V, hVopen, hxV, hVV₀,
      (show (V ∩ interior Dom).Subsingleton from
        fun y hy z hz => hsingle (interior_subset hy.2) (interior_subset hz.2)).isPreconnected⟩
  · by_cases hlt : m + 1 < Module.finrank ℝ E
    · rw [IsPLBall.interior_eq_empty_of_lt_finrank hDom hlt]
      obtain ⟨V, hVV₀, hVopen, hxV⟩ := mem_nhds_iff.mp hV₀
      refine ⟨V, hVopen, hxV, hVV₀, ?_⟩
      simpa using (isPreconnected_empty : IsPreconnected (∅ : Set E))
    · have hfrle : Module.finrank ℝ E ≤ m + 1 := le_of_not_gt hlt
      have hdim : Module.finrank ℝ E = m + 1 := by
        apply le_antisymm hfrle
        obtain ⟨K, hKfin, hKspace⟩ := hDom.isPolyhedron.exists_simplicialComplex
        let _ : Finite K.faces := hKfin.to_subtype
        have hK : IsPLBall (m + 1) K.space := hKspace.symm ▸ hDom
        obtain ⟨x₀, hx₀⟩ := hDom.nonempty
        have hxK : x₀ ∈ K.space := hKspace.symm ▸ hx₀
        obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp hxK
        obtain ⟨t, ht, -, hcard⟩ :=
          exists_face_superset_card_eq_of_isPLBall_or_isPLSphere K (Or.inl hK) hs
        have hcardle : t.card ≤ Module.finrank ℝ E + 1 :=
          card_le_finrank_succ_of_mem_faces K ht
        rw [hcard] at hcardle
        omega
      let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
        ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
      have hepl : IsPiecewiseAffineOn (e : E → EuclideanSpace ℝ (Fin (m + 1))) Dom :=
        (isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
          hDom.isPolyhedron (subset_univ _)
      have hehomeo : IsPLHomeomorphOn (e : E → EuclideanSpace ℝ (Fin (m + 1))) Dom
          (e '' Dom) :=
        isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hDom.isPolyhedron hepl
          e.injective.injOn.bijOn_image
      have heDom : IsPLBall (m + 1) (e '' Dom) := hDom.of_isPLHomeomorphOn hehomeo
      have hV₀' : e '' V₀ ∈ 𝓝 (e x) :=
        e.toHomeomorph.isOpenMap.image_mem_nhds (by simpa using hV₀)
      obtain ⟨V', hV'open, hxV', hV'sub, hV'conn⟩ :=
        exists_isOpen_isPreconnected_inter_interior_euclidean (n := m) heDom
          ⟨x, hx, rfl⟩ hV₀'
      have hpreint : e ⁻¹' interior (e '' Dom) = interior Dom := by
        change (e.toHomeomorph : E → EuclideanSpace ℝ (Fin (m + 1))) ⁻¹'
          interior ((e.toHomeomorph : E → EuclideanSpace ℝ (Fin (m + 1))) '' Dom) = interior Dom
        rw [e.toHomeomorph.preimage_interior, e.toHomeomorph.preimage_image]
      have hpreconn : IsPreconnected (e ⁻¹' (V' ∩ interior (e '' Dom))) :=
        hV'conn.preimage_of_isOpenMap e.injective e.toHomeomorph.isOpenMap (by
          intro y _
          exact ⟨e.symm y, by simp⟩)
      refine ⟨e ⁻¹' V', hV'open.preimage e.continuous, hxV', ?_, ?_⟩
      · intro y hy
        obtain ⟨z, hz, hzy⟩ := hV'sub hy
        have hyz : y = z := e.injective hzy.symm
        exact hyz ▸ hz
      · rwa [preimage_inter, hpreint] at hpreconn

end DifferentialGeometry.Topology.PiecewiseLinear

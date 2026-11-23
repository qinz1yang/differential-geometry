module

public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCellChain
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfPlaneRectangle
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskChartTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingSurfaceLineChart
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCover
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCrossingAt.exists_isolated_circle_chart_of_local_ball_charts {A B J N : Set E} {x : E}
    (hcross : HasPLCrossingAt A B x)
    (hA : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (A ∩ N) ∧ g c = x)
    (hB : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (B ∩ N) ∧ g c = x)
    (hJ : J ⊆ A ∩ B)
    (hN : IsOpen N) (hxN : x ∈ N) (htrace : (A ∩ B) ∩ N ⊆ J) :
    ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E),
      IsOpen V ∧ IsOpen Ω ∧ x ∈ Ω ∧ Ω ⊆ N ∧ IsPLHomeomorphOn ψ V Ω ∧
        (∀ p ∈ V, (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0)) ∧
        (∀ p ∈ V, ψ p ∈ A ∪ B ↔ p ∈ crossPlanes) ∧
        ∀ p ∈ V, ψ p ∈ J ↔ p.1 = 0 := by
  obtain ⟨U, φ, ρ, hU, hxU, -, hφ, -, hloc⟩ :=
    hcross.exists_lineChart_of_local_disks hA hB
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    LinearEquiv.prodComm ℝ ℝ (ℝ × ℝ)
  let χ : E → (ℝ × ℝ) × ℝ := L ∘ φ
  have hV : IsOpen (L '' Metric.ball (0 : ℝ × ℝ × ℝ) ρ) :=
    L.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hL : IsPLHomeomorphOn L (Metric.ball 0 ρ) (L '' Metric.ball 0 ρ) := by
    refine ⟨L.injective.injOn.bijOn_image,
      isPiecewiseAffineOn_of_affine L.toLinearMap.toAffineMap Metric.isOpen_ball, ?_⟩
    apply (isPiecewiseAffineOn_of_affine L.symm.toLinearMap.toAffineMap hV).congr
    rintro y ⟨z, hz, rfl⟩
    change Function.invFunOn (⇑L) (Metric.ball 0 ρ) (L z) = L.symm (L z)
    rw [L.injective.injOn.leftInvOn_invFunOn hz, L.symm_apply_apply]
  have hχ : IsPLHomeomorphOn χ U (L '' Metric.ball 0 ρ) := hφ.trans hL
  have hO := hU.inter hN
  have hχO := hχ.isOpen_image_of_isOpen hV hO inter_subset_left
  have hχ' := hχ.restrict_isOpen hO inter_subset_left hχO
  let ψ := Function.invFunOn χ (U ∩ N)
  have hread : ∀ p ∈ χ '' (U ∩ N),
      (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0) := by
    intro p hp
    have hy := hχ'.symm.bijOn.mapsTo hp
    have heq := hχ'.bijOn.invOn_invFunOn.2 hp
    have hh := hloc (ψ p) hy.1
    change χ (ψ p) = p at heq
    have h₁ := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) heq
    have h₂ := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) heq
    change (φ (ψ p)).2.2 = p.1.2 at h₁
    change (φ (ψ p)).2.1 = p.1.1 at h₂
    rwa [h₁, h₂] at hh
  refine ⟨ψ, χ '' (U ∩ N), U ∩ N, hχO, hO, ⟨hxU, hxN⟩,
    inter_subset_right, hχ'.symm, hread, ?_, ?_⟩
  · intro p hp
    change (ψ p ∈ A ∨ ψ p ∈ B) ↔ p.1.1 = 0 ∨ p.1.2 = 0
    rw [(hread p hp).1, (hread p hp).2, or_comm]
  · intro p hp
    have hy := hχ'.symm.bijOn.mapsTo hp
    rw [Prod.ext_iff]
    change (ψ p ∈ J) ↔ p.1.1 = 0 ∧ p.1.2 = 0
    rw [← (hread p hp).1, ← (hread p hp).2, and_comm]
    exact ⟨fun h => hJ h, fun h => htrace ⟨h, hy.2⟩⟩

theorem HasPLCrossingAt.exists_isolated_circle_disks_of_local_ball_charts {A B J N : Set E} {x : E}
    (hcross : HasPLCrossingAt A B x)
    (hA : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (A ∩ N) ∧ g c = x)
    (hB : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (B ∩ N) ∧ g c = x)
    (hxJ : x ∈ J) (hJ : J ⊆ A ∩ B)
    (hN : IsOpen N) (hxN : x ∈ N) (htrace : (A ∩ B) ∩ N ⊆ J) :
    ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω W : Set E)
      (P : Fin 4 → Set E) (q : Fin 4 → (Fin 3 → ℝ) → E),
      IsOpen V ∧ IsOpen Ω ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧ Ω ⊆ N ∧
      IsPLHomeomorphOn ψ V Ω ∧
      (∀ p ∈ V, (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0)) ∧
      (∀ p ∈ V, ψ p ∈ A ∪ B ↔ p ∈ crossPlanes) ∧
      (∀ p ∈ V, ψ p ∈ J ↔ p.1 = 0) ∧
      (∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i)) ∧
      (∀ i, P i ⊆ N ∩ (A ∪ B)) ∧
      (∀ y ∈ W, ∀ i, y ∈ P i ↔ Function.invFunOn ψ V y ∈ crossHalfPlane i) ∧
      ∀ y ∈ W, ∀ i, y ∈ q i '' stdSimplexBoundary 2 ↔ y ∈ J := by
  obtain ⟨ψ, V, Ω, hV, hΩ, hxΩ, hΩN, hψ, hAB, hF, hΓ⟩ :=
    hcross.exists_isolated_circle_chart_of_local_ball_charts hA hB hJ hN hxN htrace
  have hψ' : IsPLHomeomorphOn ψ V (N ∩ Ω) := by
    simpa only [inter_eq_right.mpr hΩN] using hψ
  obtain ⟨W, P, q, hW, hxW, hWΩ, hq, hP, hread, hbd⟩ :=
    hψ'.exists_crossHalfPlane_disks hV hΩ hF hΓ ⟨hxN, hxΩ⟩ hxJ
  exact ⟨ψ, V, Ω, W, P, q, hV, hΩ, hW, hxW, hWΩ, hΩN, hψ, hAB, hF, hΓ, hq, hP,
    fun y hy => hread y ⟨hΩN (hWΩ hy), hy⟩,
    fun y hy => hbd y ⟨hΩN (hWΩ hy), hy⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_subdivision_isolated_crossing_circle_disks_of_local_ball_charts
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {A B J N : Set E}
    (hJ : IsPLSphere 1 J) (hJA : J ⊆ A ∩ B) (hJK : J ⊆ interior K.space)
    (hcross : ∀ x ∈ J, HasPLCrossingAt A B x)
    (hA : ∀ x ∈ J, ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (A ∩ N) ∧ g c = x)
    (hB : ∀ x ∈ J, ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (B ∩ N) ∧ g c = x)
    (hN : IsOpen N) (hJN : J ⊆ N) (htrace : (A ∩ B) ∩ N ⊆ J) :
    ∃ (t : Finset J) (R : Geometry.SimplicialComplex ℝ E)
      (ψ : t → (ℝ × ℝ) × ℝ → E) (V : t → Set ((ℝ × ℝ) × ℝ))
      (Ω W : t → Set E) (P : t → Fin 4 → Set E)
      (q : t → Fin 4 → (Fin 3 → ℝ) → E),
      IsSubdivision R K ∧ R.faces.Finite ∧
      (PiecewiseLinear.restrict R J).space = J ∧
      (∀ j, IsOpen (V j) ∧ IsOpen (Ω j) ∧ IsOpen (W j) ∧ W j ⊆ Ω j ∧
        Ω j ⊆ N ∩ interior K.space ∧
        IsPLHomeomorphOn (ψ j) (V j) (R.space ∩ Ω j) ∧
        (∀ p ∈ V j, (ψ j p ∈ A ↔ p.1.2 = 0) ∧ (ψ j p ∈ B ↔ p.1.1 = 0)) ∧
        (∀ p ∈ V j, ψ j p ∈ A ∪ B ↔ p ∈ crossPlanes) ∧
        (∀ p ∈ V j, ψ j p ∈ J ↔ p.1 = 0) ∧
        ∀ i, IsPLHomeomorphOn (q j i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P j i) ∧
          P j i ⊆ K.space ∩ (A ∪ B) ∧
          (PiecewiseLinear.restrict R (P j i)).space = P j i ∧
          ∀ x ∈ R.space ∩ W j,
            (x ∈ P j i ↔ Function.invFunOn (ψ j) (V j) x ∈ crossHalfPlane i) ∧
            (x ∈ q j i '' stdSimplexBoundary 2 ↔ x ∈ J)) ∧
      ∀ s ∈ (PiecewiseLinear.restrict R J).faces,
        ∃ j, (⋃ v ∈ s, closedStar R v) ⊆ W j ∧
          (derivedNeighborhoodCell R s).space ⊆ W j := by
  choose ψ V Ω W P q hV hΩ hW hxW hWΩ hΩN hψ hAB hF hΓ hq hP hread hbd using
    (fun x : J => (hcross x x.2).exists_isolated_circle_disks_of_local_ball_charts
      (hA x x.2) (hB x x.2) x.2 hJA
      (hN.inter isOpen_interior) ⟨hJN x.2, hJK x.2⟩
      (fun _ h => htrace ⟨h.1, h.2.1⟩))
  have hcover : J ⊆ ⋃ x : J, W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hJ.isPolyhedron.isCompact.elim_finite_subcover W hW hcover
  have hcoverE : ∀ x ∈ J, ∃ j : t, x ∈ W j.1 := by
    intro x hx
    obtain ⟨j, hjt, hxj⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨⟨j, hjt⟩, hxj⟩
  have hPpoly : ∀ j : t × Fin 4, IsPolyhedron (P j.1.1 j.2) := fun j =>
    (show IsPLBall 2 (P j.1.1 j.2) from ⟨q j.1.1 j.2, hq j.1.1 j.2⟩).isPolyhedron
  have hPK : ∀ j : t × Fin 4, P j.1.1 j.2 ⊆ K.space := by
    intro j x hx
    exact interior_subset (hP j.1.1 j.2 hx).1.2
  obtain ⟨R, hRK, hRfin, hJR, hPR, hcells⟩ :=
    exists_isSubdivision_derivedCells_subset_cover K hJ.isPolyhedron
      (hJK.trans interior_subset) (fun j : t × Fin 4 => P j.1.1 j.2) hPpoly hPK
      (fun j : t => W j.1) (fun j => hW j.1) hcoverE
  refine ⟨t, R, fun j => ψ j.1, fun j => V j.1, fun j => Ω j.1, fun j => W j.1,
    fun j => P j.1, fun j => q j.1, hRK, hRfin, hJR, ?_, hcells⟩
  intro j
  have hΩR : Ω j.1 ⊆ R.space := by
    rw [hRK.space_eq]
    exact fun _ hx => interior_subset (hΩN j.1 hx).2
  refine ⟨hV j.1, hΩ j.1, hW j.1, hWΩ j.1, hΩN j.1, ?_,
    hAB j.1, hF j.1, hΓ j.1, fun i => ?_⟩
  · simpa only [inter_eq_right.mpr hΩR] using hψ j.1
  · exact ⟨hq j.1 i, fun _ hx => ⟨hPK (j, i) hx, (hP j.1 i hx).2⟩,
      hPR (j, i), fun x hx => ⟨hread j.1 x hx.2 i, hbd j.1 x hx.2 i⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_interior_crossing_cell_chain
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ E = 3)
    {A B J N : Set E} (hJ : IsPLSphere 1 J) (hJA : J ⊆ A ∩ B)
    (hJK : J ⊆ interior K.space) (hcross : ∀ x ∈ J, HasPLCrossingAt A B x)
    (hA : ∀ x ∈ J, ∀ O ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (A ∩ O) ∧ g c = x)
    (hB : ∀ x ∈ J, ∀ O ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (B ∩ O) ∧ g c = x)
    (hN : IsOpen N) (hJN : J ⊆ N) (htrace : (A ∩ B) ∩ N ⊆ J) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      (PiecewiseLinear.restrict R J).space = J ∧
      Nonempty (CrossingCellChain R (PiecewiseLinear.restrict R J) A B N) := by
  obtain ⟨t, R, ψ, V, Ω, W, P, q, hRK, hRfin, hJR, hcharts, hcover⟩ :=
    exists_subdivision_isolated_crossing_circle_disks_of_local_ball_charts K
      hJ hJA hJK hcross hA hB hN hJN htrace
  let := hRfin.to_subtype
  let Γ := PiecewiseLinear.restrict R J
  let := (restrict_faces_finite R J).to_subtype
  have hΓJ : Γ.space = J := hJR
  have hΓ : IsPLSphere 1 Γ.space := hΓJ.symm ▸ hJ
  have hΓint : Γ.space ⊆ interior R.space := by
    rw [hΓJ, hRK.space_eq]
    exact hJK
  refine ⟨R, hRK, hRfin, hJR, ?_⟩
  apply exists_crossing_cell_chain_of_chart_cover R Γ (hK.of_isSubdivision hRK)
    hdim hΓ (restrict_faces_subset R J) hΓint (ψ := ψ) (V := V) (Ω := Ω) (W := W)
    (P := P) (q := q) ?_ hcover
  intro j
  obtain ⟨-, -, -, hWΩ, hΩN, hψ, hsheets, -, haxis, hP⟩ := hcharts j
  refine ⟨hWΩ, fun _ hx => (hΩN hx).1, hψ, hsheets, ?_, ?_⟩
  · simpa only [hΓJ] using haxis
  · intro i
    obtain ⟨hqi, -, hPi, hread⟩ := hP i
    exact ⟨hqi, hPi, fun x hx => by simpa only [hΓJ] using hread x hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear

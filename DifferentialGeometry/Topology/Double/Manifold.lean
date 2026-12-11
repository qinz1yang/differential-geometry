module

public import DifferentialGeometry.Topology.Double.SmoothAtlas
public import DifferentialGeometry.Topology.Double.SmoothCopies
public import DifferentialGeometry.Topology.Manifold.Boundary.DefiningCollar
public import DifferentialGeometry.Topology.Manifold.BoundaryCollar.PositiveCoordinates

public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology TopologicalSpace
open scoped ContDiff Topology
open DifferentialGeometry.Geometry.Boundary.Model
namespace DifferentialGeometry.Topology

theorem exists_smoothStructure_double_of_collar
    {M E H F G : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (B : Set M) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [ChartedSpace G B] (J : ModelWithCorners ℝ F G)
    [hJ : IsManifold J ∞ B] [hJB : BoundarylessManifold J B]
    (L : (F × ℝ) ≃L[ℝ] E)
    (r : C(M, ℝ)) (hr : ∀ b : B, r b.val = 0)
    (hz : ∀ x, r x = 0 → x ∈ B) (hn : ∀ x, 0 ≤ r x)
    (hI : ∀ x, 0 < r x → I.IsInteriorPoint x)
    {a : ℝ} [Fact ((0 : ℝ) < a)]
    (c : C(B × Icc (0 : ℝ) a, M))
    (hheight : ∀ q, r (c q) = q.2.val)
    (hsmall : ∀ x, r x ≤ a → x ∈ range c) (hc : IsEmbedding c) (ha : 0 < a)
    (Y : Opens M) (hY : (Y : Set M) = {x | r x < a})
    (d : Diffeomorph (J.prod (𝓡∂ 1)) I
      (⟨{q : B × Icc (0 : ℝ) a | q.2.val < a},
        isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩ :
          Opens (B × Icc (0 : ℝ) a)) Y ∞)
    (hd : ∀ q, (d q).val = c q.val) :
    ∃ A : ChartedSpace E (Double B), let _ := A
      IsManifold 𝓘(ℝ, E) ∞ (Double B) ∧
      BoundarylessManifold 𝓘(ℝ, E) (Double B) ∧
      T2Space (Double B) ∧
      ContMDiff I 𝓘(ℝ, E) ∞ (doublePositive B) ∧
      ContMDiff I 𝓘(ℝ, E) ∞ (doubleNegative B) ∧
      ∀ b : B, ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b) {q | |q.2| < a} ∧
        ContMDiffOn 𝓘(ℝ, E) (J.prod 𝓘(ℝ, ℝ)) ∞
          (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b).symm
          {z | |doubleHeight B r hr z| < a} := by
  obtain ⟨d', hd'⟩ := DifferentialGeometry.Manifold.BoundaryCollar.exists_positiveCoordinates_diffeomorph
    J I r c hheight Y hY d hd
  obtain ⟨A, hA, hp, hm, hs⟩ := exists_smoothAtlas_double_of_collar I B J L r hr hz hn hI c hheight
    hsmall hc ha d' hd'
  let _ := A
  have hcopies := contMDiff_double_copies_of_collar I B J r hr hz hn c hheight hsmall hc ha Y hY d hd
    hp hm (fun b => (hs b).1)
  exact ⟨A, hA, inferInstance, t2Space_double B r hr hz, hcopies.1, hcopies.2, hs⟩

theorem exists_smoothStructure_double_boundary
    {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ A : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Double ((𝓡∂ (n + 1)).boundary M)), let _ := A
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (Double ((𝓡∂ (n + 1)).boundary M)) ∧
      BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (Double ((𝓡∂ (n + 1)).boundary M)) ∧
      T2Space (Double ((𝓡∂ (n + 1)).boundary M)) ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (doublePositive ((𝓡∂ (n + 1)).boundary M)) ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (doubleNegative ((𝓡∂ (n + 1)).boundary M)) := by
  let I := 𝓡∂ (n + 1)
  let J := HasSmoothBoundary.boundaryModel I
  let _ : ChartedSpace (HasSmoothBoundary.boundaryH I) (I.boundary M) :=
    inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryH I) (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M))
  let _ : IsManifold J ∞ (I.boundary M) := inferInstanceAs (IsManifold J ∞ (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M))
  obtain ⟨r, _, hn, hzero, a, ha, c, hc, _, _, hheight, hrange, Y, hY, d, hd⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar (n := n) (M := M)
  let _ : Fact ((0 : ℝ) < a) := ⟨ha⟩
  have hr (b : (I.boundary M)) : r b.val = 0 := (hzero b.val).mpr b.property
  have hz (x : M) (hx : r x = 0) : x ∈ (I.boundary M) := (hzero x).mp hx
  have hsmall (x : M) (hx : r x ≤ a) : x ∈ range c := by rw [hrange]; exact hx
  have hI (x : M) (hx : 0 < r x) : I.IsInteriorPoint x :=
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).mpr (fun hb => hx.ne' ((hzero x).mpr hb))
  have hdim : Module.finrank ℝ (HasSmoothBoundary.boundaryE I × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact HasSmoothBoundary.finrank_boundaryE_succ
  let L : (HasSmoothBoundary.boundaryE I × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq hdim
  have hboundary : IsManifold J ∞ (I.boundary M) := by infer_instance
  have hboundaryless : BoundarylessManifold J (I.boundary M) := by infer_instance
  obtain ⟨A, hA, hB, hT2, hp, hm, _⟩ :=
    exists_smoothStructure_double_of_collar (hJ := hboundary) (hJB := hboundaryless)
      I (I.boundary M) J L r hr hz hn hI c hheight hsmall hc.isEmbedding ha Y hY d hd
  exact ⟨A, hA, hB, hT2, hp, hm⟩

theorem exists_smoothAtlas_intrinsicDouble
    {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ A : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Double ((𝓡∂ (n + 1)).boundary M)), let _ := A
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (Double ((𝓡∂ (n + 1)).boundary M)) ∧
      T2Space (Double ((𝓡∂ (n + 1)).boundary M)) ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (doublePositive ((𝓡∂ (n + 1)).boundary M)) ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (doubleNegative ((𝓡∂ (n + 1)).boundary M)) := by
  obtain ⟨A, hA, _, hT2, hp, hm⟩ := exists_smoothStructure_double_boundary (n := n) (M := M)
  exact ⟨A, hA, hT2, hp, hm⟩

end DifferentialGeometry.Topology

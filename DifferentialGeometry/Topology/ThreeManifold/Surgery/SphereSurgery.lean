module

public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.CutCapExistence
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Irreducible
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.SphereTube
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallDistinctRadial
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallDistinctSmooth
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedCongruence
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology

private theorem cutCapVertex_ne_aux
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hsep : E.cutCapVertex a false ≠ E.cutCapVertex a true) :
    (∀ K, K = E.cutCapVertex a false ∨ K = E.cutCapVertex a true) ∧
      Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        (connectedSum (E.capped.component (E.cutCapVertex a false))
          (E.capped.component (E.cutCapVertex a true))).Carrier) := by
  classical
  let N := E.capped.component
  let ep := E.cutCapVertex
  let ch := fun a t => E.capComponentBallChart (a, t)
  let hd := E.pairwise_disjoint_capComponentBallChart_image
  let C := fun K =>
    (PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N ep ch hd K).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N ep ch v) := fun v => (C v).toChartedSpace
  obtain ⟨b, hbL, hbR, hd', H, hfirst, hsecond, hu, -, J, hJ⟩ :=
    PairedBallGluing.exists_quotient_homeomorph_merge N ep ch a hd
      (fun e => boundaryAttachment) hsep
  let N' := PairedBallGluing.mergeFactor N ep ch a boundaryAttachment
  let ep' := fun e t => (PairedBallGluing.mergeFlag N ep ch a boundaryAttachment b e t).fst
  let ch' := fun e t => (PairedBallGluing.mergeFlag N ep ch a boundaryAttachment b e t).snd
  let C' := fun v =>
    (PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N' ep' ch' hd' v).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N' ep' ch' v) := fun v => (C' v).toChartedSpace
  have : IsEmpty {e : E.tubes.Index // e ≠ a} :=
    ⟨fun e => e.property (Subsingleton.elim _ _)⟩
  obtain ⟨Qcharts', hm', hc', hs', D', -⟩ :=
    PairedBallGluing.exists_smooth_quotient_atlas_of_isEmpty N' ep' ch' hd'
      (fun e => boundaryAttachment) C'
  let _ := Qcharts'
  let _ := hm'
  have hbd := PairedBallGluing.pairwise_disjoint_survivorChart_of_mergeFlag N ep ch a
    boundaryAttachment hsep b hd'
  obtain ⟨A, -, hcH, hsH, G, hG⟩ :=
    PairedBallGluing.exists_smooth_distinct_merge_of_factor_representatives N ep ch hd a
      boundaryAttachment hsep b C C' H hfirst hsecond hu hbd hbL hbR
  let _ := A
  have hGc : (fun q => G q) = H := funext hG
  have hcoreH : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamCoreInclusion N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hcH
    simpa only [hGc] using hh
  have hseamH : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamChart N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hsH
    simpa only [hGc] using hh
  have hrad := PairedBallGluing.merge_homeomorph_radialPoint N ep ch hd a boundaryAttachment
    hsep b H hfirst hsecond hu hbL hbR hd'
  obtain ⟨Qcharts, -, hc, hs, D, -⟩ :=
    PairedBallGluing.exists_smooth_quotient_step_atlas N ep ch hd (fun e => boundaryAttachment) a
      N' ep' ch' hd' H J hJ (𝓡 3) hcoreH hseamH hrad hc' hs'
  let _ := Qcharts
  obtain ⟨U⟩ := E.exists_pairedBallQuotient_diffeomorph C Qcharts hc
    (fun e z => hs e ⟨(z, 0), Set.mem_univ _, by
      norm_num [SelfAttachment.directSeamDomain]⟩)
  obtain ⟨w₀, hall, ⟨K⟩⟩ :=
    nonempty_diffeomorph_sigma_fiber N' ((U.symm.trans D).trans D')
  obtain rfl := hall none
  obtain ⟨F⟩ := nonempty_orientedDiffeomorph_smoothConnectedSum_of_charts
    (ch a false) (orientedBallChart (N (ep a false))) (ch a true)
    (orientedBallChart (N (ep a true))) boundaryAttachment
  refine ⟨fun K' => ?_, ⟨K.trans F.1⟩⟩
  by_contra hK'
  rw [not_or] at hK'
  exact Option.some_ne_none _ (hall (some ⟨K', hK'.1, hK'.2⟩))

theorem nonempty_diffeomorph_connectedSum_of_cutCapVertex_ne
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hsep : E.cutCapVertex a false ≠ E.cutCapVertex a true) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum (E.capped.component (E.cutCapVertex a false))
        (E.capped.component (E.cutCapVertex a true))).Carrier) :=
  (cutCapVertex_ne_aux E a hsep).2

theorem nonempty_diffeomorph_connectedSum_sphereTwoTimesCircle_ulift_of_cutCapVertex_eq
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hloop : E.cutCapVertex a false = E.cutCapVertex a true) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum (E.capped.component (E.cutCapVertex a false))
        sphereTwoTimesCircleLift.ulift.{0, u}).Carrier) := by
  obtain ⟨d⟩ := nonempty_diffeomorph_connectedSum_sphereTwoTimesCircle_of_cutCapVertex_eq E a
    hloop
  obtain ⟨g⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (M := E.capped.component (E.cutCapVertex a false))
    (M' := E.capped.component (E.cutCapVertex a false))
    (N := sphereTwoTimesCircleLift) (N' := sphereTwoTimesCircleLift.ulift.{0, u})
    (ClosedOrientedManifold.OrientedDiffeomorph.refl
      (E.capped.component (E.cutCapVertex a false)).toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0, u}
      sphereTwoTimesCircleLift.toClosedOrientedManifold)
  exact ⟨d.trans g.1⟩

theorem exists_sphere_surgery (M : ConnectedClosedOrientedManifold.{u} 3)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M.Carrier)
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ (Q : ClosedOrientedManifold.{u} 3)
      (X : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : X.tubes.Index),
      Subsingleton X.tubes.Index ∧ tubeMiddleSphere X.tubes a = e ∧
        ((X.cutCapVertex a false ≠ X.cutCapVertex a true ∧
          Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
            (connectedSum (X.capped.component (X.cutCapVertex a false))
              (X.capped.component (X.cutCapVertex a true))).Carrier)) ∨
        (X.cutCapVertex a false = X.cutCapVertex a true ∧
          Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
            (connectedSum (X.capped.component (X.cutCapVertex a false))
              sphereTwoTimesCircleLift.ulift.{0, u}).Carrier))) := by
  obtain ⟨T, hT, a, rfl⟩ := sphereTubeExtension M e he
  obtain ⟨Q, X, rfl⟩ := sphereSystemCapping M T ⟨a⟩
  refine ⟨Q, X, a, hT, rfl, ?_⟩
  by_cases h : X.cutCapVertex a false = X.cutCapVertex a true
  · exact Or.inr ⟨h, nonempty_diffeomorph_connectedSum_sphereTwoTimesCircle_ulift_of_cutCapVertex_eq X a h⟩
  · exact Or.inl ⟨h, nonempty_diffeomorph_connectedSum_of_cutCapVertex_ne X a h⟩


end DifferentialGeometry.Topology

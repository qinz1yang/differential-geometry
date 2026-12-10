module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
public import DifferentialGeometry.Topology.Manifold.Boundary.Collar
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionWithToriProfile
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.ClosedTerminalPrimeNonneg
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionWithToriTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.PrimeGeometricDecompositionHyperbolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.GoodBlockUnionGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionHyperbolic

public section

set_option autoImplicit false

noncomputable section
open Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.Geometrization
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization

theorem geometrizes_sphereSummand : Geometrizes sphereSummand.{u} := by
  have h : isStandardFactor sphereSummand.{u} :=
    isStandardFactor_ulift isStandardFactor_sphereTwoTimesCircleLift
  exact geometrizes_of_exists_prime_geometric_decomposition
    (exists_prime_geometric_decomposition_of_isPrime_of_nonempty
      (isPrime_of_isStandardFactor _ h) (GraphManifold.Seifert.geometricDecomposition_of_isStandardFactor h))

theorem exists_prime_geometric_decomposition_of_blockPresentation
    (hA : FilledPantsBlockGeometry.{u}) {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation.{u} (Geometrization.carrier Q)) (hcount : 0 < T.pairing.count)
    (hports : ∀ i, (T.pieceBoundaryTori i).incompressible)
    (hpieces : ∀ i,
      (∃ g : T.cutCarrier.InteriorGeometry (T.components.piece i),
        letI := Manifold.interiorChartedSpace T.cutCarrier.model ∞
          (M := T.cutCarrier.pieceInterior (T.components.piece i))
        letI := Manifold.interiorIsManifold T.cutCarrier.model ∞
          (M := T.cutCarrier.pieceInterior (T.components.piece i))
        g.model = .hyperbolic) ∨
      ∃ (d : Seifert.Data.SeifertData) (B : SeifertBlock (componentCarrier T.cutCarrier T.components i) d),
        B.IsGoodBlock ∧ 0 < d.ports) :
    ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  have hvert : ∀ i (x : T.components.piece i),
      IndecomposableNoncyclic (FundamentalGroup (T.components.piece i) x) := by
    intro i x
    rcases hpieces i with ⟨g, hg⟩ | ⟨d, B, hB, hp⟩
    · exact T.indecomposableNoncyclic_of_hyperbolic i (hports i) (T.card_ownedSide_pos hcount i)
        g hg x
    · exact B.indecomposableNoncyclic hB hp.ne' x
  have hgeo : ∀ i, Nonempty (T.cutCarrier.InteriorGeometry (T.components.piece i)) := by
    intro i
    rcases hpieces i with ⟨g, -⟩ | ⟨d, B, hB, hp⟩
    · exact ⟨g⟩
    · obtain ⟨G⟩ := B.exists_openInteriorGeometry_of_torusMappingClassLinear hB hp torusMappingClassLinear_holds hA
      exact ⟨transportInteriorGeometry
        (componentInteriorDiffeomorph T.cutCarrier T.components i).symm G⟩
  exact exists_prime_geometric_decomposition_of_isPrime_of_geometry Q
    (GraphManifold.Seifert.isPrime_of_torusPresentation T hports hvert) T.toTorusDecomposition
    (T.incompressible_toTorusDecomposition_of_ports hports) fun i => Classical.choice (hgeo i)

theorem exists_prime_geometric_decomposition_of_closedTerminal
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hC : ClosedTriangleBlockGeometry.{u}) (hA : FilledPantsBlockGeometry.{u})
    {Q : ConnectedClosedOrientedManifold.{u} 3} (T : TerminalPresentation Q) :
    ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) :=
  exists_prime_geometric_decomposition_of_isPrime_of_nonempty (T.isPrime_of_nonneg hnon)
    (GraphManifold.Seifert.geometricDecomposition_of_seifertFactor hC (GraphManifold.Seifert.goodBlockUnionGeometry_of_filledPantsBlock_and_closedTriangleBlock hA hC)
      T.factor)

theorem exists_prime_geometric_decomposition_of_frozen_of_prot_eq_empty
    {Q : ConnectedClosedOrientedManifold.{u} 3} (σ : MixedStage Q) (hp : σ.prot = ∅)
    (hf : σ.frozen ≠ ∅) :
    ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  have hcount : σ.toTorus.pairing.count = 0 := by
    by_contra h
    exact hf (σ.frozen_eq_empty_of_prot_eq_empty hp (Nat.pos_of_ne_zero h))
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hf
  exact exists_prime_geometric_decomposition_of_zeroCut_of_hyperbolic Q
    σ.toTorus.toTorusDecomposition hcount i (σ.hyperbolic i hi)

theorem exists_prime_geometric_decomposition_of_isTerminal
    (hRT : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : MixedStage Q), σ.IsTerminal →
      σ.prot.Nonempty →
      (∀ k : σ.ProtSeam, ∀ t₀,
        Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t₀)) →
      ∃ T : TorusPresentation.{u} (Geometrization.carrier Q), 0 < T.pairing.count ∧
        (∀ i, (T.pieceBoundaryTori i).incompressible) ∧
        ∀ i, (∃ g : T.cutCarrier.InteriorGeometry (T.components.piece i),
          letI := Manifold.interiorChartedSpace T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          letI := Manifold.interiorIsManifold T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          g.model = .hyperbolic) ∨
        ∃ (d : Seifert.Data.SeifertData) (B : SeifertBlock (componentCarrier T.cutCarrier T.components i) d),
          B.IsGoodBlock ∧ 0 < d.ports)
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hC : ClosedTriangleBlockGeometry.{u}) (hA : FilledPantsBlockGeometry.{u})
    {Q : ConnectedClosedOrientedManifold.{u} 3} (σ : MixedStage Q) (ht : σ.IsTerminal)
    (hInc : ∀ k : σ.ProtSeam, ∀ t₀,
      Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t₀)) :
    ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  rcases σ.prot.eq_empty_or_nonempty with hp | hne
  · by_cases hf : σ.frozen = ∅
    · exact exists_prime_geometric_decomposition_of_closedTerminal hnon hC hA
        (σ.terminalPresentation hf hp ht)
    · exact exists_prime_geometric_decomposition_of_frozen_of_prot_eq_empty σ hp hf
  · obtain ⟨T, hcount, hports, hpieces⟩ := hRT Q σ ht hne hInc
    exact exists_prime_geometric_decomposition_of_blockPresentation hA T hcount hports hpieces

theorem geometrizes_of_terminalExpansion
    (hRT : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : MixedStage Q), σ.IsTerminal →
      σ.prot.Nonempty →
      (∀ k : σ.ProtSeam, ∀ t₀,
        Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t₀)) →
      ∃ T : TorusPresentation.{u} (Geometrization.carrier Q), 0 < T.pairing.count ∧
        (∀ i, (T.pieceBoundaryTori i).incompressible) ∧
        ∀ i, (∃ g : T.cutCarrier.InteriorGeometry (T.components.piece i),
          letI := Manifold.interiorChartedSpace T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          letI := Manifold.interiorIsManifold T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          g.model = .hyperbolic) ∨
        ∃ (d : Seifert.Data.SeifertData) (B : SeifertBlock (componentCarrier T.cutCarrier T.components i) d),
          B.IsGoodBlock ∧ 0 < d.ports)
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hC : ClosedTriangleBlockGeometry.{u}) (hA : FilledPantsBlockGeometry.{u}) (s : Stage.{u})
    (E : Expansion Sigma.fst sphereSummand stageProt stagePred (fun t : Stage.{u} => t.2.IsTerminal)
      s)
    (hs : ∀ p, stagePred s p) : Geometrizes s.1 := by
  have hall : ∀ q : Σ i, stageProt (E.stage i), stagePred (E.stage q.1) q.2 := by
    intro q
    obtain ⟨p, rfl⟩ := E.seam.surjective q
    exact (E.seam_pred p).mp (hs p)
  have hstage : ∀ i, Geometrizes (E.stage i).1 := fun i =>
    geometrizes_of_exists_prime_geometric_decomposition
      (exists_prime_geometric_decomposition_of_isTerminal hRT hnon hC hA (E.stage i).2 (E.good i)
        fun k => hall ⟨i, ⟨.inl k⟩⟩)
  have hsum : Geometrizes (finiteConnectedSum (E.enum.map (Sigma.fst ∘ E.stage) ++
      List.replicate E.count sphereSummand)) := by
    refine geometrizes_finiteConnectedSum _ fun P hP => ?_
    rcases List.mem_append.mp hP with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      exact hstage i
    · rw [List.eq_of_mem_replicate h]
      exact geometrizes_sphereSummand
  obtain ⟨f⟩ := E.reconstruction
  exact geometrizes_of_orientedDiffeomorph f hsum

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization

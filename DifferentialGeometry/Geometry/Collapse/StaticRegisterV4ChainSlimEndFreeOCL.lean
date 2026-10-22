import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimEndCoordOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimExitAt3OCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem exit_cover_comp_of_rel_OCL {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {A : SmoothStageGeometry74 W E} {D : StageCutChoice74 A}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H}
    (Dc : SmoothCompactOneDomain_BCF Bs) (comp : ActualComponent D.D₃ ≃ ActualComponent Dc.carrier)
    (Xe : SlimExit74 A D) (Parc : Fin Dc.m → Fin Xe.count → Prop)
    (Ploop : Fin Dc.l → Fin Xe.count → Prop)
    (harc : ∀ k : Fin Dc.m, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx)
    (hloop : ∀ j : Fin Dc.l, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx) (jx : Fin Xe.count) :
    (∃ k, (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx) ∨
      ∃ j, (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx := by
  have hinj : Injective fun j : Fin Xe.count => comp (Xe.componentEquiv j) :=
    comp.injective.comp Xe.componentEquiv.injective
  have hc : Dc.componentEquiv74 (Dc.componentEquiv74.symm (comp (Xe.componentEquiv jx))) =
      comp (Xe.componentEquiv jx) := Dc.componentEquiv74.apply_symm_apply _
  rcases hi : Dc.componentEquiv74.symm (comp (Xe.componentEquiv jx)) with k | j
  · obtain ⟨jx', h1, hP⟩ := harc k
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    subst h3
    exact Or.inl ⟨k, h1, hP⟩
  · obtain ⟨jx', h1, hP⟩ := hloop j
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    subst h3
    exact Or.inr ⟨j, h1, hP⟩

theorem slimPieceExit_noEnd_OCL {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} (x : SlimPieceExit74 Z C)
    (hx : (∃ l : SphereLoopExit74 W, x = .sphereLoop l) ∨ ∃ l : TorusLoopExit74 W,
      x = .torusLoop l) (h : slimModelIsInterval x.model) : False := by
  rcases hx with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact h.elim
  · exact h.elim

theorem slimPieceExit_endData_OCL {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} (x : SlimPieceExit74 Z C)
    (Sl : Bool → Set W.Carrier) (Pb : Bool → Prop)
    (hx : (∃ a : SphereArcExit74 Z C, x = .sphereArc a ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = Sl b) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ Pb b) ∨
      (∃ a : TorusArcExit74 Z C, x = .torusArc a ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = Sl b) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ Pb b))
    (b : Bool) (h : slimModelIsInterval x.model) :
    x.slice b = Sl b ∧ (x.endKind b h = none ↔ Pb b) := by
  rcases hx with ⟨a, rfl, hsl, hiff⟩ | ⟨a, rfl, hsl, hiff⟩
  · exact ⟨hsl b, hiff b⟩
  · exact ⟨hsl b, hiff b⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)

theorem slimEnd_free_iff_OCL
    (e : (slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
      (S.slimExitAt3_OCL B hT hεr A hK).disjoint).End) :
    ∃ k : Fin (S.chain.slimD₃_OCL hεr).m,
      ((S.stagesAtZ_OCL B hT hεr A).comp
        ((S.slimExitAt3_OCL B hT hεr A hK).componentEquiv e.1.1)).1 =
          (S.chain.slimD₃_OCL hεr).arc k '' Icc 0 1 ∧
      (slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
        (S.slimExitAt3_OCL B hT hεr A hK).disjoint).endSet e =
          M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
            {(S.chain.slimD₃_OCL hεr).arc k (iccEnd e.1.2)}) ∧
      ((slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
        (S.slimExitAt3_OCL B hT hεr A hK).disjoint).endKind e = none ↔
          (S.chain.slimD₃_OCL hεr).arc k (iccEnd e.1.2) ∉ S.chain.slimFacePoints_ZSP35) := by
  obtain ⟨harc, hloop⟩ := S.slimExitOf3_rel3_OCL B hT hεr (S.zsp02SmoothExit74 hεr)
    (S.stagesAtZ_OCL B hT hεr A) hK
  have hcov := exit_cover_comp_of_rel_OCL (S.chain.slimD₃_OCL hεr)
    (S.stagesAtZ_OCL B hT hεr A).comp (S.slimExitAt3_OCL B hT hεr A hK) _ _ harc hloop e.1.1
  rcases hcov with ⟨k, hkc, ⟨a, ha, -, hsl, -, hiff⟩ | ⟨a, ha, -, hsl, -, hiff⟩⟩ |
    ⟨j, -, ⟨l, hl, -⟩ | ⟨l, hl, -⟩⟩
  · have hd := slimPieceExit_endData_OCL ((S.slimExitAt3_OCL B hT hεr A hK).exit e.1.1)
      (fun b => M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹' {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)}))
      (fun b => (S.chain.slimD₃_OCL hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints_ZSP35)
      (Or.inl ⟨a, ha, hsl, hiff⟩) e.1.2 e.2
    exact ⟨k, hkc, ((S.slimExitAt3_OCL B hT hεr A hK).exit e.1.1).image_end_eq e.1.2 e.2 |>.trans
      hd.1, hd.2⟩
  · have hd := slimPieceExit_endData_OCL ((S.slimExitAt3_OCL B hT hεr A hK).exit e.1.1)
      (fun b => M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹' {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)}))
      (fun b => (S.chain.slimD₃_OCL hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints_ZSP35)
      (Or.inr ⟨a, ha, hsl, hiff⟩) e.1.2 e.2
    exact ⟨k, hkc, ((S.slimExitAt3_OCL B hT hεr A hK).exit e.1.1).image_end_eq e.1.2 e.2 |>.trans
      hd.1, hd.2⟩
  · exact (slimPieceExit_noEnd_OCL _ (Or.inl ⟨l, hl⟩) e.2).elim
  · exact (slimPieceExit_noEnd_OCL _ (Or.inr ⟨l, hl⟩) e.2).elim

theorem slimEnd3_coord_OCL
    (en : (slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
      (S.slimExitAt3_OCL B hT hεr A hK).disjoint).NewEnd) :
    ∃ (Ne : Set S.blockSpace_R74) (e : S.blockSpace_R74 → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
      (∀ y ∈ ((slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
          (S.slimExitAt3_OCL B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier),
        S.chain.slimMap_ZSP35 (M.ψ.symm y) ∈ Ne) ∧
      ∀ y ∈ ((slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
          (S.slimExitAt3_OCL B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier),
        (slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
          (S.slimExitAt3_OCL B hT hεr A hK).disjoint).residualFn (.inr en) y =
          e (S.chain.slimMap_ZSP35 (M.ψ.symm y)) := by
  obtain ⟨harc, hloop⟩ := S.slimExitOf3_rel3_OCL B hT hεr (S.zsp02SmoothExit74 hεr)
    (S.stagesAtZ_OCL B hT hεr A) hK
  have hcov := exit_cover_of_rel_OCL (S.chain.slimD₃_OCL hεr) (S.stagesAtZ_OCL B hT hεr A).comp
    (S.slimExitAt3_OCL B hT hεr A hK) _ _ harc hloop en.1.1.1
  refine slimPieceExit_endCoord_OCL (fun y => S.chain.slimMap_ZSP35 (M.ψ.symm y))
    ((S.slimExitAt3_OCL B hT hεr A hK).exit en.1.1.1) ?_ en.1.1.2 en.1.2 en.2
  rcases hcov with ⟨k, ⟨a, ha, -, -, hend, -⟩ | ⟨a, ha, -, -, hend, -⟩⟩ |
    ⟨j, ⟨l, hl, -⟩ | ⟨l, hl, -⟩⟩
  exacts [Or.inl ⟨a, ha, hend⟩, Or.inr (Or.inl ⟨a, ha, hend⟩),
    Or.inr (Or.inr (Or.inl ⟨l, hl⟩)), Or.inr (Or.inr (Or.inr ⟨l, hl⟩))]

theorem slimEnd3_fibreConst_OCL
    (en : (slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
      (S.slimExitAt3_OCL B hT hεr A hK).disjoint).NewEnd) {y y' : W.Carrier}
    (hy : y ∈ ((slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
      (S.slimExitAt3_OCL B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier))
    (hy' : y' ∈ ((slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
      (S.slimExitAt3_OCL B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier))
    (hE : S.chain.toChain.E (M.ψ.symm y) = S.chain.toChain.E (M.ψ.symm y')) :
    (slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
      (S.slimExitAt3_OCL B hT hεr A hK).disjoint).residualFn (.inr en) y =
    (slimPiecesOfExits74 (S.slimExitAt3_OCL B hT hεr A hK).exit
      (S.slimExitAt3_OCL B hT hεr A hK).disjoint).residualFn (.inr en) y' := by
  obtain ⟨Ne, e, -, -, -, hfe⟩ := S.slimEnd3_coord_OCL B hT hεr A hK en
  refine endFn_fibreConst_of_coord_OCL (f := fun y => S.chain.slimMap_ZSP35 (M.ψ.symm y))
    hfe hy hy' ?_
  unfold Gaf02ChainE.slimMap_ZSP35
  rw [hE]

end At

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse

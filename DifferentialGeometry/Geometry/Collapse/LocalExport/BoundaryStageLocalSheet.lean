module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageRank
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import DifferentialGeometry.Geometry.Fibration.StageChainSubmersionInputs
public import DifferentialGeometry.Geometry.Metric.CloudManifold
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem native_eq_ambient (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      ((actualSlots S).stageCloud st) ((actualSlots S).stageCloudEnlarged st)
      (DP.stageRadius st (Sg st)) (DP.stagePlane st))
    (h : C.toChain.slot st = .active O) (p : W.Carrier)
    (hψ : (actualSlots S).cutoff st (C.toChain.stage st.castSucc p) = 1) :
    C.toChain.nativeStageMap st p =
      O.ambient ((actualSlots S).stageProj st (C.toChain.stage st.castSucc p)) := by
  have hz : C.toChain.stage st.castSucc p ∈ tsupport ((actualSlots S).cutoff st) :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hψ]; exact one_ne_zero))
  have hZ := O.ambient_mem (C.toChain.input_mem_omega st p hz)
  have hZQ : O.zeroSet ⊆ (actualSlots S).stageQ st :=
    O.zeroSet_subset_stageQ _ (fun x hx => by
      obtain ⟨q', -, rfl⟩ := hx
      exact LinearMap.mem_range_self _ _) (DP.plane_le_stageQ st)
  have hm : (C.toChain.slot st).map = O.ambient := by rw [h]; rfl
  have e := (C.toChain.native_plateau st p hψ).trans (congrArg (fun f =>
    ((actualSlots S).stageQ st).starProjection
      (f (((actualSlots S).stageQ st).starProjection (C.toChain.stage st.castSucc p))))
    hm)
  have e2 := Submodule.starProjection_eq_self_iff.mpr (hZQ hZ)
  have e3 : ((actualSlots S).stageQ st).starProjection (C.toChain.stage st.castSucc p) =
      (actualSlots S).stageProj st (C.toChain.stage st.castSucc p) :=
    DFunLike.congr_fun (BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st) _
  exact (e.trans e2).trans (congrArg O.ambient e3)

theorem native_localInverse (st : Fin 3) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (κc : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] F)
    (hκ : ∀ y, κc ((actualSlots S).stageProj st y) = κc y)
    (hdimF : Module.finrank ℝ F = gafStageDim st)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      ((actualSlots S).stageCloud st) ((actualSlots S).stageCloudEnlarged st)
      (DP.stageRadius st (Sg st)) (DP.stagePlane st))
    (hO : C.toChain.slot st = .active O) {q : W.pieceInterior ⊤}
    {U : Set (W.pieceInterior ⊤)} (hU : U ∈ 𝓝 q)
    (hψ : ∀ q' ∈ U, (actualSlots S).cutoff st (C.toChain.stage st.castSucc q'.val) = 1)
    (hs : Surjective (mfderiv W.model 𝓘(ℝ, F)
      (fun p => κc (C.toChain.nativeStageMap st p)) q.val)) :
    ∃ (V : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) (δ : ℝ)
      (ζ : F → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      IsOpen V ∧ C.toChain.nativeStageMap st q.val ∈ V ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ ζ (ball (κc (C.toChain.nativeStageMap st q.val)) δ) ∧
      (∀ b ∈ ball (κc (C.toChain.nativeStageMap st q.val)) δ,
        ζ b ∈ O.zeroSet ∩ V ∧ κc (ζ b) = b) ∧
      (∀ w ∈ O.zeroSet ∩ V, κc w ∈ ball (κc (C.toChain.nativeStageMap st q.val)) δ ∧
        ζ (κc w) = w) := by
  have hψq := hψ q (mem_of_mem_nhds hU)
  have e := C.native_eq_ambient st O hO q.val hψq
  have hz : C.toChain.stage st.castSucc q.val ∈ tsupport ((actualSlots S).cutoff st) :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hψq]; exact one_ne_zero))
  have e3 : ((actualSlots S).stageQ st).starProjection
      (C.toChain.stage st.castSucc q.val) =
      (actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val) :=
    DFunLike.congr_fun (BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st) _
  have hzΩ := C.toChain.input_mem_omega st q.val hz
  obtain ⟨x, hx, hzx⟩ := mem_cloudDomain.mp hzΩ
  have hzx' : (actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val) ∈
      ball x (DP.stageRadius st (Sg st) x) := by
    rw [← e3]
    exact hzx
  have hzΩ' := mem_cloudDomain_of_mem hx hzx'
  have hm : (C.toChain.slot st).map = O.ambient := by rw [hO]; rfl
  have hda : DifferentiableAt ℝ (C.toChain.slot st).map
      ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val)) := by
    rw [hm]
    exact (O.ambient_contDiffAt hzΩ').differentiableAt (by simp)
  have hdim : Module.finrank ℝ F = Module.finrank ℝ (DP.stagePlane st x) :=
    hdimF.trans (BoundaryStageChainWithBounds.finrank_stagePlane (DP := DP) st hx).symm
  have hm' : fderiv ℝ (C.toChain.slot st).map
      ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val)) =
      fderiv ℝ O.ambient
        ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val)) := by
    rw [hm]
  have hsurj : ∀ v : F, ∃ u, κc (fderiv ℝ O.ambient
      ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val)) u) = v := by
    intro v
    obtain ⟨w, hw⟩ := hs v
    obtain ⟨u, rfl⟩ := exists_mfderiv_val_eq q w
    have e1 := C.native_mvfderiv st κc hκ hU hψ hda u
    exact ⟨_, (congrArg (fun L : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ]
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
        κc (L ((actualSlots S).stageProj st (mvfderiv W.model
          (C.toChain.stage st.castSucc) q.val (mfderiv (𝓡 3) W.model Subtype.val q u)))))
            hm').symm.trans (e1.symm.trans hw)⟩
  have key : ∀ w₀, O.ambient ((actualSlots S).stageProj st
      (C.toChain.stage st.castSucc q.val)) = w₀ →
      ∃ (V : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) (δ : ℝ)
        (ζ : F → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
        IsOpen V ∧ w₀ ∈ V ∧ 0 < δ ∧ ContDiffOn ℝ ∞ ζ (ball (κc w₀) δ) ∧
        (∀ b ∈ ball (κc w₀) δ, ζ b ∈ O.zeroSet ∩ V ∧ κc (ζ b) = b) ∧
        (∀ w ∈ O.zeroSet ∩ V, κc w ∈ ball (κc w₀) δ ∧ ζ (κc w) = w) := by
    rintro w₀ rfl
    exact O.exists_localInverse ⟨x, hx⟩ hzx' κc hdim hsurj
  exact key _ e.symm

theorem circle_localInverse (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (O : CloudManifold (gafStageDim 0) Kj (Ξ 0) (cw 0)
      ((actualSlots S).stageCloud 0) ((actualSlots S).stageCloudEnlarged 0)
      (DP.stageRadius 0 (Sg 0)) (DP.stagePlane 0))
    (hO : C.toChain.slot 0 = .active O) (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    ∃ (V : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) (δ : ℝ)
      (ζ : ℝ² → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      IsOpen V ∧ C.toChain.nativeStageMap 0 q.val ∈ V ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ ζ (ball (S.circleKappa j (C.toChain.nativeStageMap 0 q.val)) δ) ∧
      (∀ b ∈ ball (S.circleKappa j (C.toChain.nativeStageMap 0 q.val)) δ,
        ζ b ∈ O.zeroSet ∩ V ∧ S.circleKappa j (ζ b) = b) ∧
      (∀ w ∈ O.zeroSet ∩ V,
        S.circleKappa j w ∈ ball (S.circleKappa j (C.toChain.nativeStageMap 0 q.val))
          δ ∧ ζ (S.circleKappa j w) = w) :=
  C.native_localInverse 0 (S.circleKappa j)
    (fun y => congrArg (S.circleKappa j) (stageProj_zero S y)) (by simp [gafStageDim])
    O hO (S.circle_plateau_mem_nhds j hq hη)
    (fun q' hq' => C.circle_plateau_cutoff j hq'.1 hq'.2)
    (C.stage_submersion_circle hβ2 hγ j hq hη)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

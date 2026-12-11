module

public import DifferentialGeometry.Geometry.Collapse.ZeroModel.KleinZeroModel
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.PuncturedRP3ZeroModel
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Module Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.VectorBundle

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

theorem norm_unitDiscCore_symm_eq_one_iff {e : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) IN
    (TotalSpace F V) N ∞} (hd : Module.finrank ℝ (E2 × F) = 2 + 1) {T : ℝ} (hT : 0 < T)
    {x : {x : N // ‖(e.symm x).2‖ ≤ T}} :
    letI := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
    letI := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
    ‖((DifferentialGeometry.Topology.VectorBundle.unitDiscCoreDiffeomorph e hd T hT).symm x).val.2‖ = 1 ↔ ‖(e.symm x.val).2‖ = T := by
  let csNorm_LPA02 := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  let csCore_LPA02 := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
  have h := DifferentialGeometry.Topology.VectorBundle.unitDiscCoreDiffeomorph_apply e hd T hT ((DifferentialGeometry.Topology.VectorBundle.unitDiscCoreDiffeomorph e hd T hT).symm x)
  rw [Diffeomorph.apply_symm_apply] at h
  generalize (DifferentialGeometry.Topology.VectorBundle.unitDiscCoreDiffeomorph e hd T hT).symm x = z at h ⊢
  have hzT : ‖(e.symm x.val).2‖ = T * ‖z.val.2‖ := by
    rw [h, e.symm_apply_apply]
    change ‖T • z.val.2‖ = T * ‖z.val.2‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT]
  rw [hzT]
  constructor
  · intro h1
    rw [h1, mul_one]
  · intro h1
    exact mul_left_cancel₀ hT.ne' (h1.trans (mul_one T).symm)

theorem exists_puncturedRP3_embedding_discCore_of_antipodal_unit_map
    (e : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞)
    (hd : Module.finrank ℝ (E2 × F) = 2 + 1)
    (ν : S2 → TotalSpace F V) (hν : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν)
    (hνS : ∀ x, ‖(ν x).2‖ = 1) (hνinj : Function.Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z)
    (hνneg : ∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩)
    (hνloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) (T : ℝ) (hT : 0 < T) :
    letI := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
    ∃ (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : {x : N // ‖(e.symm x).2‖ ≤ T} → projectiveThreeSpaceLift.{u}.Carrier),
      IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
      range f = {y | y ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1} ∧
      ∀ x, f x ∈ c.chart '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
        ‖(e.symm x.val).2‖ = T := by
  let csNorm_LPA02 := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  let csCore_LPA02 := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
  let csNormT_LPA02 := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd T hT
  let mfNormT_LPA02 := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundle_isManifold (IB := 𝓡 2) (V := V) hd T hT
  let mfCore_LPA02 := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
    (I := morseModelWithCornersHalfSpace 2) (n := ∞) (DifferentialGeometry.Topology.VectorBundle.discCoreHomeomorph e T).symm
  obtain ⟨c, f, hf, hrange, hbd⟩ :=
    ZeroModel.VectorBundle.exists_puncturedRP3_embedding_boundary_of_antipodal_unit_map.{u} hd ν hν hνS hνinj hνsurj
      hνneg hνloc
  let Φ := DifferentialGeometry.Topology.VectorBundle.unitDiscCoreDiffeomorph e hd T hT
  refine ⟨c, f ∘ Φ.symm, hf.comp_diffeomorph Φ.symm, ?_, fun x => ?_⟩
  · calc
      range (f ∘ Φ.symm) = range f := by
        apply Set.ext
        intro y
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨Φ.symm x, hx⟩
        · rintro ⟨z, hz⟩
          exact ⟨Φ z, (congrArg f (Φ.symm_apply_apply z)).trans hz⟩
      _ = _ := hrange
  · exact (hbd (Φ.symm x)).trans (norm_unitDiscCore_symm_eq_one_iff hd hT)

theorem exists_mobiusBundleSet_diffeomorph_discCore_of_klein_unit_map
    (e : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞)
    (hd : Module.finrank ℝ (E2 × F) = 2 + 1)
    (ν : T2 → TotalSpace F V) (hν : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν)
    (hνS : ∀ p, ‖(ν p).2‖ = 1) (hνinj : Function.Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z)
    (hνneg : ∀ x y : AddCircle (1 : ℝ),
      ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩)
    (hνloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj))
    (T : ℝ) (hT : 0 < T) :
    letI := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
    ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        {x : N // ‖(e.symm x).2‖ ≤ T} DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} ∞,
      ∀ x, ‖(e.symm x.val).2‖ = T ↔ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction (Φ x).val = 0 := by
  let csNorm_LPA02 := DifferentialGeometry.Topology.VectorBundle.normClosedDiscBundleChartedSpace (IB := 𝓡 2) (V := V) hd 1 one_pos
  let csCore_LPA02 := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
  obtain ⟨Φ₀, hΦ₀⟩ :=
    ZeroModel.VectorBundle.exists_mobiusBundleSet_diffeomorph_boundary_of_klein_unit_map.{u} hd ν hν hνS hνinj hνsurj
      hνneg hνloc
  refine ⟨(DifferentialGeometry.Topology.VectorBundle.unitDiscCoreDiffeomorph e hd T hT).symm.trans Φ₀, fun x => ?_⟩
  rw [← norm_unitDiscCore_symm_eq_one_iff (e := e) hd hT (x := x)]
  exact hΦ₀ _

end DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.VectorBundle

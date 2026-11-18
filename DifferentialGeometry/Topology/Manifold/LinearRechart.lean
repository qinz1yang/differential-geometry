module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Morse.Defs
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport

@[expose] public section

namespace DifferentialGeometry.Topology

open Set Function
open scoped _root_.Manifold ContDiff

noncomputable section

section LinearRechart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

@[instance_reducible]
def linearRechart (L : E ≃L[ℝ] F) : ChartedSpace F M where
  atlas := (fun e : OpenPartialHomeomorph M E =>
    e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas E M
  chartAt x := (chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨chartAt E x, chart_mem_atlas E x, rfl⟩

theorem linearRechart_extChartAt (L : E ≃L[ℝ] F) (x : M) :
    (letI := linearRechart (M := M) L; ⇑(extChartAt 𝓘(ℝ, F) x)) =
      L ∘ extChartAt 𝓘(ℝ, E) x := rfl

theorem linearRechart_extChartAt_symm (L : E ≃L[ℝ] F) (x : M) :
    (letI := linearRechart (M := M) L; ⇑(extChartAt 𝓘(ℝ, F) x).symm) =
      (extChartAt 𝓘(ℝ, E) x).symm ∘ L.symm := rfl

theorem linearRechart_extChartAt_target (L : E ≃L[ℝ] F) (x : M) :
    (letI := linearRechart (M := M) L; (extChartAt 𝓘(ℝ, F) x).target) =
      L '' (extChartAt 𝓘(ℝ, E) x).target := by
  change (univ ∩ (fun y : F => y) ⁻¹' (univ ∩ L.symm ⁻¹' (chartAt E x).target)) =
    L '' (univ ∩ (fun y : E => y) ⁻¹' (chartAt E x).target)
  simp only [univ_inter, ContinuousLinearEquiv.image_eq_preimage_symm]
  rfl

theorem linearRechart_isManifold (L : E ≃L[ℝ] F) (r : ℕ∞ω)
    [IsManifold 𝓘(ℝ, E) r M] :
    letI := linearRechart (M := M) L
    IsManifold 𝓘(ℝ, F) r M := by
  let C : ChartedSpace F E :=
    L.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  have hC : linearRechart (M := M) L =
      DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := M) L.toHomeomorph := by
    change linearRechart (M := M) L = @ChartedSpace.comp F _ E _ M _ C _
    refine ChartedSpace.ext ?_ ?_
    · change ((fun e : OpenPartialHomeomorph M E =>
          e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas E M) =
        Set.image2 OpenPartialHomeomorph.trans (atlas E M) (@atlas F _ E _ C)
      have hAtlas : @atlas F _ E _ C = {L.toHomeomorph.toOpenPartialHomeomorph} := rfl
      rw [hAtlas]
      ext c
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨e, he, L.toHomeomorph.toOpenPartialHomeomorph, by simp, rfl⟩
      · rintro ⟨e, he, e', he', rfl⟩
        rw [Set.mem_singleton_iff] at he'
        subst e'
        exact ⟨e, he, rfl⟩
    · rfl
  rw [hC]
  exact DifferentialGeometry.Manifold.isManifold_transHomeomorph_of_le
    (n := r) (m := r) 𝓘(ℝ, E) 𝓘(ℝ, F) L.toHomeomorph L (fun _ => rfl) (le_refl r)

def linearRechartDiffeomorph (L : E ≃L[ℝ] F) (r : ℕ∞ω) :
    letI := linearRechart (M := M) L
    M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ M := by
  let := linearRechart (M := M) L
  refine { toEquiv := Equiv.refl M, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro x
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine L.contDiff.contDiffWithinAt.congr_of_mem (fun y hy => ?_) ?_
    · simp only [Equiv.coe_refl, id, Function.comp_def, linearRechart_extChartAt,
        Function.comp_apply, (extChartAt 𝓘(ℝ, E) x).right_inv hy.1]
    · exact ⟨(extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x), trivial,
        by simp only [mfld_simps]⟩
  · intro x
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine L.symm.contDiff.contDiffWithinAt.congr_of_mem (fun y hy => ?_) ?_
    · simp only [mem_inter_iff, linearRechart_extChartAt_target,
        ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage] at hy
      simp only [Equiv.coe_refl, Equiv.refl_symm, id, Function.comp_def,
        linearRechart_extChartAt_symm, Function.comp_apply,
        (extChartAt 𝓘(ℝ, E) x).right_inv hy.1]
    · exact ⟨(extChartAt 𝓘(ℝ, F) x).map_source (mem_extChartAt_source x), trivial,
        by simp only [mfld_simps]⟩

@[simp]
theorem linearRechartDiffeomorph_apply (L : E ≃L[ℝ] F) (r : ℕ∞ω) (x : M) :
    letI := linearRechart (M := M) L
    linearRechartDiffeomorph (M := M) L r x = x := rfl

@[simp]
theorem linearRechartDiffeomorph_symm_apply (L : E ≃L[ℝ] F) (r : ℕ∞ω) (x : M) :
    letI := linearRechart (M := M) L
    (linearRechartDiffeomorph (M := M) L r).symm x = x := rfl

theorem contMDiff_linearRechart_iff (L : E ≃L[ℝ] F) (r : ℕ∞ω)
    [IsManifold 𝓘(ℝ, E) r M] {f : M → ℝ} :
    (letI := linearRechart (M := M) L; ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) r f) ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r f := by
  let := linearRechart (M := M) L
  have := linearRechart_isManifold (M := M) L r
  let Φ := linearRechartDiffeomorph (M := M) L r
  constructor
  · intro h
    exact h.comp Φ.contMDiff
  · intro h
    exact h.comp Φ.symm.contMDiff

theorem isCriticalPointAt_linearRechart_iff (L : E ≃L[ℝ] F)
    [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (letI := linearRechart (M := M) L; DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ, F) f x) ↔
      DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ, E) f x := by
  let := linearRechart (M := M) L
  have := linearRechart_isManifold (M := M) L ∞
  let Φ := linearRechartDiffeomorph (M := M) L ∞
  have hf' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f :=
    (contMDiff_linearRechart_iff L ∞).2 hf
  have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ.symm x) :=
    mfderiv_comp (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) x
      (f := Φ.symm) (g := f) (hf.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ x) :=
    mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, ℝ)) x
      (f := Φ) (g := f) (hf'.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
  unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt
  constructor
  · intro h
    rw [h2, h]
    exact ContinuousLinearMap.zero_comp _
  · intro h
    rw [h1, h]
    exact ContinuousLinearMap.zero_comp _

end LinearRechart

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_euclideanTwo_charts_of_finTwo
    {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {B : Type*} [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] {n : ℕ∞ω} (b : B → M)
    (hb : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) IM n b) (R : M → B) (S : Set M)
    (hR : ∀ x ∈ S, ContMDiffAt IM 𝓘(ℝ, Fin 2 → ℝ) n R x) :
    ∃ cs : ChartedSpace E2 B,
      letI := cs
      IsManifold (𝓡 2) ∞ B ∧ ContMDiff (𝓡 2) IM n b ∧ ∀ x ∈ S, ContMDiffAt IM (𝓡 2) n R x := by
  let L : (Fin 2 → ℝ) ≃L[ℝ] E2 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let cs : ChartedSpace E2 B := DifferentialGeometry.Topology.linearRechart (M := B) L
  let Φ := DifferentialGeometry.Topology.linearRechartDiffeomorph (M := B) L n
  refine ⟨cs, ?_, ?_, ?_⟩
  · exact DifferentialGeometry.Topology.linearRechart_isManifold (M := B) L ∞
  · exact hb.comp Φ.symm.contMDiff
  · intro x hx
    exact (Φ.contMDiff (R x)).comp x (hR x hx)

def productModelEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
    simp [Module.finrank_prod]))

@[instance_reducible]
def productChartedSpace (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (M × ℝ) := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ) (M × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) (M × ℝ))
  exact linearRechart (M := M × ℝ) (productModelEquiv n)

section Product

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

theorem product_isManifold :
    letI := productChartedSpace n M
    IsManifold (𝓡 (n + 1)) ∞ (M × ℝ) := by
  have hprod : IsManifold ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ) := inferInstance
  let : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ) (M × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) (M × ℝ))
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hprod
  exact linearRechart_isManifold (M := M × ℝ) (productModelEquiv n) ∞

theorem contMDiff_productChartedSpace_iff {f : M × ℝ → ℝ} :
    (letI := productChartedSpace n M; ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f) ↔
      ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f := by
  have hprod : IsManifold ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ) := inferInstance
  let : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ) (M × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) (M × ℝ))
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hprod
  have h := contMDiff_linearRechart_iff (M := M × ℝ) (f := f) (productModelEquiv n) ∞
  rwa [modelWithCornersSelf_prod] at h

theorem isCriticalPointAt_productChartedSpace_iff {f : M × ℝ → ℝ}
    (hf : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) (x : M × ℝ) :
    (letI := productChartedSpace n M; DifferentialGeometry.Topology.Morse.IsCriticalPointAt (𝓡 (n + 1)) f x) ↔
      DifferentialGeometry.Topology.Morse.IsCriticalPointAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) f x := by
  have hprod : IsManifold ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ) := inferInstance
  let : ChartedSpace (EuclideanSpace ℝ (Fin n) × ℝ) (M × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) (M × ℝ))
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hprod
  have hf' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) 𝓘(ℝ, ℝ) ∞ f := by
    rwa [modelWithCornersSelf_prod]
  have h := isCriticalPointAt_linearRechart_iff (M := M × ℝ) (productModelEquiv n) hf' x
  rwa [modelWithCornersSelf_prod] at h

end Product

end

end DifferentialGeometry.Topology

import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.OpenRestriction
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
import DifferentialGeometry.Geometry.Connection.CovariantDerivativeRestriction

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold Filter TopologicalSpace DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Tensor0SBundle

open Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

private theorem metricCov_restrictOpen_tangentConst (G : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (x : U) (v : E) (w : TangentSpace I x) :
    (metricCov (G.restrictOpen U) (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x) w =
      (metricCov G (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v) (x : M)) w := by
  let e := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  have hx : (x : M) ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (x : M)
  have hsec : ∀ _ : Unit, CMDiff[e.baseSet] ∞
      (T% (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v : (p : M) → TangentSpace I p)) :=
    fun _ => tangentConstInChart_contMDiffOn_baseSet (𝕜 := ℝ) (I := I) (M := M) (n := ∞)
      (x : M) v
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_eqOn_nhd (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) hsec e.open_baseSet hx
  have hYM : ∀ᶠ p in 𝓝 (x : M), Y () p =
      tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v p := hY.mono fun p hp => hp ()
  have hM : metricCov G (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v)
      (x : M) = metricCov G (fun p : M => Y () p) (x : M) := by
    refine (metricCov G).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ?_ ?_ Filter.univ_mem (hYM.mono fun p hp => hp.symm)
    · exact ((hsec ()).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
    · exact ((Y ()).contMDiff (x : M)).mdifferentiableAt (by simp)
  have hUeq : ∀ᶠ p in 𝓝 x, tangentConstInChart (𝕜 := ℝ) (I := I) x v p =
      restrictOpenTangentField (I := I) U (fun y : M => Y () y) p := by
    have hnb : {p : U | (p : M) ∈ (chartAt H (x : M)).source ∧ Y () (p : M) =
        tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v (p : M)} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (inter_mem ((chartAt H (x : M)).open_source.mem_nhds (mem_chart_source H (x : M))) hYM)
    filter_upwards [hnb] with p hp
    rw [restrictOpenTangentField_apply, hp.2]
    have hsrc : p ∈ (chartAt H x).source := by
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
      exact hp.1
    simp only [tangentConstInChart_apply]
    rw [TangentBundle.symmL_trivializationAt_eq_core hsrc,
      TangentBundle.symmL_trivializationAt_eq_core hp.1,
      tangentCoordChange_opens (I := I) x p p hp.1]
    rfl
  have hU : metricCov (G.restrictOpen U)
      (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x =
      metricCov (G.restrictOpen U)
        (restrictOpenTangentField (I := I) U (fun y : M => Y () y)) x := by
    refine (metricCov (G.restrictOpen U)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ?_ ?_ Filter.univ_mem hUeq
    · exact ((tangentConstInChart_contMDiffOn_baseSet (𝕜 := ℝ) (I := I) (M := U) (n := ∞)
        x v).contMDiffAt ((trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) x))).mdifferentiableAt (by simp)
    · exact ((restrictOpenTangentSection U (Y ())).contMDiff x).mdifferentiableAt (by simp)
  rw [hU, hM]
  exact metricCov_restrictOpen_globalSection G U (Y ()) x w

theorem totalNabla0SFun_metricCov_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (s : ℕ)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) (x : U) :
    totalNabla0SFun s (metricCov (g.restrictOpen U)) (restrictOpen0S s A) x =
      totalNabla0SFun s (metricCov g) A (x : M) := by
  have hU : ∀ (x : U) (v w : E),
      (metricCov (g.restrictOpen U) (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x) w =
        (metricCov g (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v) (x : M)) w := by
    intro x v w
    exact metricCov_restrictOpen_tangentConst g U x v w
  have h := DifferentialGeometry.Geometry.Connection.totalCovDerivTensor0S_restrictOpen_of_tangentConst
    (cov := metricCov g) (covU := metricCov (g.restrictOpen U)) hU s (fun x => A x) x
  rw [totalNabla0SFun_eq_totalCovDerivTensor0S, totalNabla0SFun_eq_totalCovDerivTensor0S]
  change totalCovDerivTensor0S s (metricCov (g.restrictOpen U))
      (fun z : U => Tensor0SSpace.ofModel (A (z : M)).toModel) x =
    Tensor0SSpace.ofModel (totalCovDerivTensor0S s (metricCov g) (fun y => A y) (x : M)).toModel
  exact h

end DifferentialGeometry.Tensor0SBundle

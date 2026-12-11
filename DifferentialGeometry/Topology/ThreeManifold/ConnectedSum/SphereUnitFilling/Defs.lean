module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Module
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.BallChart.Defs
public import DifferentialGeometry.Topology.Manifold.StereographicAntipodal

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SphereUnitFilling

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := Metric.sphere (0 : E4) 1

def radialSigma (s : ℝ) : ℝ :=
  if (4 / 3 : ℝ) ≤ s then 2 / s - 2 else -(3 / 8) * s

def radialPhi (s : ℝ) : ℝ :=
  if (4 / 3 : ℝ) ≤ s then (2 - 2 * s) / s ^ 2 else -(3 / 8)

def nu (v : E3) : E3 := radialPhi ‖v‖ • v

lemma chartAt_eq_stereographic (P : S3) :
    (chartAt E3 P : OpenPartialHomeomorph S3 E3) = stereographic' 3 (-P) := rfl

lemma contMDiffOn_stereographic_symm (P : S3) :
    ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) ∞ (fun u : E3 => (stereographic' 3 P).symm u) Set.univ := by
  have h := contMDiffOn_chart_symm (I := (𝓡 3 : ModelWithCorners ℝ E3 E3)) (n := ∞) (M := S3)
    (x := (-P : S3))
  rw [chartAt_eq_stereographic, neg_neg] at h
  rw [stereographic'_target] at h
  exact h

lemma contMDiffOn_stereographic (P : S3) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x : S3 => (stereographic' 3 P) x) {(P : S3)}ᶜ := by
  have h := contMDiffOn_chart (I := (𝓡 3 : ModelWithCorners ℝ E3 E3)) (n := ∞) (M := S3)
    (x := (-P : S3))
  rw [chartAt_eq_stereographic, neg_neg] at h
  rwa [stereographic'_source] at h

lemma mem_target_stereographic (P : S3) (v : E3) :
    v ∈ (stereographic' 3 P).target := by
  rw [stereographic'_target]; exact Set.mem_univ v

lemma mem_source_stereographic (P : S3) {x : S3} (hx : x ≠ P) :
    x ∈ (stereographic' 3 P).source := by
  rw [stereographic'_source]; exact hx

def sphereChartPartial (P : S3) : PartialDiffeomorph 𝓘(ℝ, E3) (𝓡 3) E3 S3 ∞ where
  toFun := fun u => (stereographic' 3 P).symm (-((2 : ℝ) • u))
  invFun := fun x => -(((2 : ℝ)⁻¹) • (stereographic' 3 P) x)
  source := Set.univ
  target := {(P : S3)}ᶜ
  map_source' := by
    intro u _
    have hv := (stereographic' 3 P).symm.map_source (x := -((2 : ℝ) • u))
      (mem_target_stereographic P _)
    rwa [OpenPartialHomeomorph.symm_target, stereographic'_source] at hv
  map_target' := by intro x _; exact Set.mem_univ _
  left_inv' := by
    intro u _
    have h : (stereographic' 3 P) ((stereographic' 3 P).symm (-((2:ℝ) • u))) =
        -((2:ℝ) • u) :=
      (stereographic' 3 P).right_inv (mem_target_stereographic P _)
    rw [h]
    module
  right_inv' := by
    intro x hx
    have hx' : x ∈ (stereographic' 3 P).source := mem_source_stereographic P (by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hx)
    have h2 : -((2 : ℝ) • -(((2 : ℝ)⁻¹) • (stereographic' 3 P) x)) = (stereographic' 3 P) x := by
      module
    rw [h2]
    exact (stereographic' 3 P).left_inv hx'
  open_source := isOpen_univ
  open_target := isClosed_singleton.isOpen_compl
  contMDiffOn_toFun := by
    have hlin : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun u : E3 => -((2 : ℝ) • u)) :=
      (contDiff_const_smul (2 : ℝ)).neg.contMDiff
    have h := ContMDiffOn.comp_contMDiff (contMDiffOn_stereographic_symm P) hlin
      (fun u => Set.mem_univ u)
    simpa only [Function.comp_def] using h.contMDiffOn
  contMDiffOn_invFun := by
    have hlin : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun v : E3 => -(((2 : ℝ)⁻¹) • v)) :=
      (contDiff_const_smul (((2 : ℝ)⁻¹))).neg.contMDiff
    have h := ContMDiff.comp_contMDiffOn hlin (contMDiffOn_stereographic P)
    simpa only [Function.comp_def] using h

def sphereBallChart (P : S3) : BallChart 3 (𝓡 3) S3 where
  chart := sphereChartPartial P
  closedBall_subset_source := fun x _ => Set.mem_univ x

abbrev sphereAnti (z : Metric.sphere (0 : E3) 1) : Metric.sphere (0 : E3) 1 :=
  DifferentialGeometry.Topology.Manifold.sphereAntipodalDiffeomorph (n := 2) z

end DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SphereUnitFilling

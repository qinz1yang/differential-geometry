module

public import DifferentialGeometry.Analysis.InnerProductSpace.Projection
public import DifferentialGeometry.Geometry.Collapse.Fibration.ModelMarkerPlanes
public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse


section Data

structure StagePlaneData (X H E ι : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S T : Set H) where
  rpre : T → X
  pre : S → X
  ref : S → ι
  model : ι → E → H
  prune : ι → H →L[ℝ] H
  coord : ι → X → E

variable {X H E ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S T : Set H}

def stagePlane (model : ι → E → H) (prune : ι → H →L[ℝ] H) (coord : ι → X → E) (a : ι)
    (q : X) : Submodule ℝ H :=
  LinearMap.range (fderiv ℝ (prune a ∘ model a) (coord a q) : E →ₗ[ℝ] H)

open Classical in
def StagePlaneData.plane (A : StagePlaneData X H E ι S T) (x : H) : Submodule ℝ H :=
  if hx : x ∈ S then stagePlane A.model A.prune A.coord (A.ref ⟨x, hx⟩) (A.pre ⟨x, hx⟩)
  else ⊥

open Classical in
def StagePlaneData.rsel (A : StagePlaneData X H E ι S T) (x₀ : X) (x : H) : X :=
  if hx : x ∈ T then A.rpre ⟨x, hx⟩ else x₀

def StagePlaneData.radius (A : StagePlaneData X H E ι S T) (x₀ : X) (sg : ℝ)
    (ρ : X → ℝ) (x : H) : ℝ :=
  sg * ρ (A.rsel x₀ x)

theorem StagePlaneData.plane_of_mem (A : StagePlaneData X H E ι S T) {x : H}
    (hx : x ∈ S) :
    A.plane x = LinearMap.range (fderiv ℝ (A.prune (A.ref ⟨x, hx⟩) ∘ A.model (A.ref ⟨x, hx⟩))
      (A.coord (A.ref ⟨x, hx⟩) (A.pre ⟨x, hx⟩)) : E →ₗ[ℝ] H) := by
  rw [StagePlaneData.plane, dite_eq_left hx]
  rfl

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem StagePlaneData.rsel_of_mem (A : StagePlaneData X H E ι S T) (x₀ : X) {x : H}
    (hx : x ∈ T) : A.rsel x₀ x = A.rpre ⟨x, hx⟩ := by
  rw [StagePlaneData.rsel, dite_eq_left hx]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem StagePlaneData.radius_of_mem (A : StagePlaneData X H E ι S T) (x₀ : X) (sg : ℝ)
    (ρ : X → ℝ) {x : H} (hx : x ∈ T) : A.radius x₀ sg ρ x = sg * ρ (A.rpre ⟨x, hx⟩) := by
  rw [StagePlaneData.radius, A.rsel_of_mem x₀ hx]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem StagePlaneData.rsel_spec (A : StagePlaneData X H E ι S T) (x₀ : X) (f : X → H)
    (h : ∀ x : T, f (A.rpre x) = x.1) : ∀ x ∈ T, f (A.rsel x₀ x) = x := fun x hx => by
  rw [A.rsel_of_mem x₀ hx]
  exact h ⟨x, hx⟩

theorem stagePlane_eq_range_comp (model : ι → E → H) (prune : ι → H →L[ℝ] H)
    (coord : ι → X → E) (a : ι) (q : X) (hd : DifferentiableAt ℝ (model a) (coord a q)) :
    stagePlane model prune coord a q =
      LinearMap.range ((prune a).comp (fderiv ℝ (model a) (coord a q)) : E →ₗ[ℝ] H) := by
  rw [stagePlane, fderiv_comp (coord a q) (prune a).differentiableAt hd,
    ContinuousLinearMap.fderiv]

end Data

section Blocks

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {X E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stagePlane_le_ker_marker (model : ι → E → DifferentialGeometry.Geometry.Metric.BlockSpace V)
    (prune : ι → DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace V) (coord : ι → X → E) (a : ι) (q : X) (t : κ)
    {c : ℝ} (hd : DifferentiableAt ℝ (prune a ∘ model a) (coord a q))
    (hloc : (fun u => ((prune a ∘ model a) u t).snd) =ᶠ[𝓝 (coord a q)] fun _ => c) :
    stagePlane model prune coord a q ≤
      LinearMap.ker ((blockMarkerCLM (V := V) t : DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace V →ₗ[ℝ] ℝ) :=
  range_fderiv_le_ker_blockMarkerCLM t hd hloc

def blockProjCLM (t : κ) : DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] WithLp 2 (V t × ℝ) :=
  PiLp.proj (𝕜 := ℝ) 2 (fun i => WithLp 2 (V i × ℝ)) t

omit [Fintype κ] in
theorem blockProjCLM_apply (t : κ) (y : DifferentialGeometry.Geometry.Metric.BlockSpace V) : blockProjCLM t y = y t := rfl

theorem stagePlane_le_ker_proj (model : ι → E → DifferentialGeometry.Geometry.Metric.BlockSpace V)
    (prune : ι → DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace V) (coord : ι → X → E) (a : ι) (q : X) (t : κ)
    (hd : DifferentiableAt ℝ (prune a ∘ model a) (coord a q))
    (hloc : (fun u => (prune a ∘ model a) u t) =ᶠ[𝓝 (coord a q)] fun _ => 0) :
    stagePlane model prune coord a q ≤
      LinearMap.ker ((blockProjCLM (V := V) t : DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] WithLp 2 (V t × ℝ)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace V →ₗ[ℝ] WithLp 2 (V t × ℝ)) := by
  rintro _ ⟨h, rfl⟩
  rw [LinearMap.mem_ker]
  have h1 : HasFDerivAt (fun u => blockProjCLM (V := V) t ((prune a ∘ model a) u))
      ((blockProjCLM (V := V) t).comp (fderiv ℝ (prune a ∘ model a) (coord a q)))
      (coord a q) :=
    (blockProjCLM (V := V) t).hasFDerivAt.comp _ hd.hasFDerivAt
  have h2 : HasFDerivAt (fun u => blockProjCLM (V := V) t ((prune a ∘ model a) u))
      (0 : E →L[ℝ] WithLp 2 (V t × ℝ)) (coord a q) :=
    (hasFDerivAt_const (0 : WithLp 2 (V t × ℝ)) (coord a q)).congr_of_eventuallyEq hloc
  have h3 := congrArg (fun L : E →L[ℝ] WithLp 2 (V t × ℝ) => L h) (h1.unique h2)
  simpa using h3

end Blocks

section Ratio

theorem ratio_ge_of_common_point {X : Type*} [MetricSpace X] {ρ : X → ℝ} {Λ Ca Ct : ℝ}
    (hρL : LipschitzWith (Real.toNNReal Λ) ρ) (hΛ : 0 ≤ Λ) {a t q : X} (ha : 0 < ρ a)
    (ht : 0 < ρ t) (hqa : dist q a < Ca * ρ a) (hqt : dist q t < Ct * ρ t)
    (hCa : Λ * Ca ≤ 1 / 200) (hCt : Λ * Ct ≤ 1 / 200) : 99 / 100 * ρ a ≤ ρ t := by
  have h := DifferentialGeometry.Geometry.Neck.StandardCap.ratio_of_common_point hρL hΛ hqa hqt
  have h1 : (1 - 1 / 200) * ρ a ≤ (1 - Λ * Ca) * ρ a :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have h2 : (1 + Λ * Ct) * ρ t ≤ (1 + 1 / 200) * ρ t :=
    mul_le_mul_of_nonneg_right (by linarith) ht.le
  nlinarith

end Ratio

section Gaf03

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

end Gaf03

end DifferentialGeometry.Geometry.Collapse

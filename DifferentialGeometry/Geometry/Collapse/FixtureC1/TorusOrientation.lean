import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusCircleChart
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable (Λ : TorusPeriods)

def e3Orientation : Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
  (Module.finBasis ℝ E3).orientation

def torPiDeriv (z : E3) : E3 ≃L[ℝ] E3 :=
  (torPi_isLocalDiffeomorph Λ).mfderivToContinuousLinearEquiv (by simp) z

theorem torPiDeriv_coe (z : E3) :
    (torPiDeriv Λ z : E3 →L[ℝ] E3) = mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) z :=
  (torPi_isLocalDiffeomorph Λ).mfderivToContinuousLinearEquiv_coe (by simp) z

theorem torPiDeriv_add (z : E3) (n : TorusGroup Λ) :
    torPiDeriv Λ (z + latticeVec Λ n) = torPiDeriv Λ z := by
  apply ContinuousLinearEquiv.coe_inj.mp
  rw [torPiDeriv_coe, torPiDeriv_coe]
  have hcomp : torPi Λ ∘ (fun w : E3 => w + latticeVec Λ n) = torPi Λ := by
    funext w
    exact (torPi_eq_iff_FXC1.mpr ⟨n, rfl⟩).symm
  have hd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) (z + latticeVec Λ n) :=
    ((torPi_isLocalDiffeomorph Λ).contMDiff.mdifferentiable (by simp)) _
  have ht : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun w : E3 => w + latticeVec Λ n) z :=
    (differentiableAt_id.add_const _).mdifferentiableAt
  have h := mfderiv_comp z hd ht
  rw [hcomp] at h
  have hτ : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun w : E3 => w + latticeVec Λ n) z =
      ContinuousLinearMap.id ℝ E3 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id z).add_const _).fderiv
  rw [h, hτ]
  rfl

open scoped Classical in
def torChartDeriv (p : Tor Λ) (z : E3) : E3 ≃L[ℝ] E3 :=
  if hz : torPi Λ z ∈ (chartAt E3 p).source then
    (torPiDeriv Λ z).trans (preferredChartTangentEquiv 𝓘(ℝ, E3) p (torPi Λ z) hz)
  else ContinuousLinearEquiv.refl ℝ E3

theorem torChartDeriv_eq (p : Tor Λ) {z : E3}
    (hz : torPi Λ z ∈ (chartAt E3 p).source) :
    (torChartDeriv Λ p z : E3 →L[ℝ] E3) =
      fderiv ℝ (extChartAt 𝓘(ℝ, E3) p ∘ torPi Λ) z := by
  have hc : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (extChartAt 𝓘(ℝ, E3) p) (torPi Λ z) :=
    mdifferentiableAt_extChartAt hz
  have hpi : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) z :=
    ((contMDiff_torPi Λ) z).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hc hpi
  ext v
  have h1 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (extChartAt 𝓘(ℝ, E3) p ∘ torPi Λ) z v =
      fderiv ℝ (extChartAt 𝓘(ℝ, E3) p ∘ torPi Λ) z v := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← h1, h]
  simp only [torChartDeriv, hz, ↓reduceDIte]
  rfl

theorem isOpen_torChartPre (p : Tor Λ) :
    IsOpen (torPi Λ ⁻¹' (chartAt E3 p).source) :=
  (chartAt E3 p).open_source.preimage (contMDiff_torPi Λ).continuous

theorem continuousOn_torChartDeriv (p : Tor Λ) :
    ContinuousOn (fun z => (torChartDeriv Λ p z : E3 →L[ℝ] E3))
      (torPi Λ ⁻¹' (chartAt E3 p).source) := by
  have hφ : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (extChartAt 𝓘(ℝ, E3) p ∘ torPi Λ)
      (torPi Λ ⁻¹' (chartAt E3 p).source) :=
    (contMDiffOn_extChartAt).comp (contMDiff_torPi Λ).contMDiffOn (fun _ hz => hz)
  have hd := (contMDiffOn_iff_contDiffOn.mp hφ).continuousOn_fderiv_of_isOpen
    (isOpen_torChartPre Λ p) (by simp)
  exact hd.congr fun z hz => torChartDeriv_eq Λ p hz

def torOrientationVal (y : Tor Λ) : Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
  Orientation.map _ (torPiDeriv Λ (torLift Λ y)).toLinearEquiv e3Orientation

theorem torOrientationVal_chart (p : Tor Λ) (z : E3)
    (hz : torPi Λ z ∈ (chartAt E3 p).source) :
    Orientation.map (Fin (Module.finrank ℝ E3))
        (preferredChartTangentEquiv 𝓘(ℝ, E3) p (torPi Λ z) hz).toLinearEquiv
        (torOrientationVal Λ (torPi Λ z)) =
      Orientation.map (Fin (Module.finrank ℝ E3)) (torChartDeriv Λ p z).toLinearEquiv
        e3Orientation := by
  obtain ⟨m, hm⟩ := torPi_eq_iff_FXC1.mp (torPi_torLift Λ (torPi Λ z)).symm
  have hderiv : torPiDeriv Λ (torLift Λ (torPi Λ z)) =
      torPiDeriv Λ z :=
    (congrArg (torPiDeriv Λ) hm).trans (torPiDeriv_add Λ z m)
  rw [torOrientationVal, hderiv,
    DifferentialGeometry.VectorBundle.map_orientation_trans]
  simp only [torChartDeriv, hz, ↓reduceDIte]
  rfl

attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

local instance instDiscreteOrientation :
    DiscreteTopology (Orientation ℝ E3 (Fin (Module.finrank ℝ E3))) := ⟨rfl⟩

def torSmoothOrientation : SmoothOrientation 𝓘(ℝ, E3) (Tor Λ) :=
  ⟨torOrientationVal Λ, fun p => by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨x, hx⟩ := x
    have hxtπ : torPi Λ (torLift Λ x) = x := torPi_torLift Λ x
    have hxO : torLift Λ x ∈ torPi Λ ⁻¹' (chartAt E3 p).source := by
      rw [Set.mem_preimage, hxtπ]
      exact hx
    let o₁ := Orientation.map (Fin (Module.finrank ℝ E3))
      (torChartDeriv Λ p (torLift Λ x)).toLinearEquiv e3Orientation
    have hG := (DifferentialGeometry.VectorBundle.continuousOn_orientation_transport
      (n := Module.finrank ℝ E3) rfl (torChartDeriv Λ p)
      (continuousOn_torChartDeriv Λ p)).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_univ e3Orientation⟩)
    have hGx := (hG.continuousAt ((isOpen_torChartPre Λ p).mem_nhds hxO))
      ((isOpen_discrete {o₁}).mem_nhds rfl)
    have hW : {z | Orientation.map (Fin (Module.finrank ℝ E3))
        (torChartDeriv Λ p z).toLinearEquiv e3Orientation = o₁} ∩
        torPi Λ ⁻¹' (chartAt E3 p).source ∈ 𝓝 (torLift Λ x) :=
      Filter.inter_mem hGx ((isOpen_torChartPre Λ p).mem_nhds hxO)
    have himg := (torPi_isLocalDiffeomorph Λ).isOpenMap.image_mem_nhds hW
    rw [hxtπ] at himg
    filter_upwards [(continuous_subtype_val.tendsto ⟨x, hx⟩) himg] with y hy
    obtain ⟨z, ⟨hzG, hzO⟩, hzy⟩ := hy
    have h1 := torOrientationVal_chart Λ p z hzO
    have h2 := torOrientationVal_chart Λ p (torLift Λ x) hxO
    simp only [hzy, hxtπ] at h1 h2
    rw [h1, h2]
    exact hzG⟩

def torOrientation : ManifoldOrientation 𝓘(ℝ, E3) (Tor Λ) 3 :=
  cast (congrArg (fun n : ℕ => ManifoldOrientation 𝓘(ℝ, E3) (Tor Λ) n)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))
    (exists_manifoldOrientation_eq_of_smoothOrientation 𝓘(ℝ, E3)
      (torSmoothOrientation Λ)).choose

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric
public import DifferentialGeometry.Geometry.Neck.StaticCap
import all Mathlib.Data.Nat.Find
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

@[expose] public section

noncomputable section

open Set Filter

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def SurgeryParamCompat (p : Surgery.Topology.CutoffParameters) (θ : ℝ) : Prop :=
  AntitoneOn p.neckRadius (Ici 0) ∧
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ θ * x → p.delta x * p.neckRadius x ≤ p.neckRadius y

def withRadii (p₀ : Surgery.Topology.CutoffParameters) (δ ρ : ℝ → ℝ) (hδ0 : ∀ t, 0 < δ t)
    (hδ1 : ∀ t, δ t < 1) (hρ : ∀ t, 0 < ρ t) : Surgery.Topology.CutoffParameters :=
  { p₀ with
    delta := δ
    neckRadius := ρ
    delta_pos := fun t _ => hδ0 t
    delta_lt_one := fun t _ => hδ1 t
    neckRadius_pos := fun t _ => hρ t }

def stepIndex (s : ℕ → ℝ) (hunb : ∀ t : ℝ, ∃ j, t ≤ s j) (t : ℝ) : ℕ :=
  by classical exact Nat.find (hunb t)

def CapBirthParamCompat (p : ℕ → Surgery.Topology.CutoffParameters) (thr Qs Cb : ℕ → ℝ) : Prop :=
  ∀ n, AntitoneOn (p n).delta (Ici 0) ∧ AntitoneOn (p n).neckRadius (Ici 0) ∧
    (p n).recenterConstant * (p n).delta (max (thr n) 0) ≤ 1 / 2 ∧
    2 * Qs n * ((p n).delta (max (thr n) 0) ^ 4 * (p n).neckRadius (max (thr n) 0) ^ 2) ≤ Cb n

end DifferentialGeometry.RicciFlow.LongTime

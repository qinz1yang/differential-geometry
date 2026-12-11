-- Modified 2026-04-28: updated internal import paths for project namespace
module

public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.Basics
public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.Profiles
public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.ExactRegularization
public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.RegularizedWitnesses
public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.RegularizedEnergy
public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.WitnessConstruction
public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.PreEstimate

@[expose] public section

/-!
# Moser Iteration Preparation

This module re-exports the cutoff, regularization, witness, and pre-estimate
machinery used in the Moser iteration.
-/

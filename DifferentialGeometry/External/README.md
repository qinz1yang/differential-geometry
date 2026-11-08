# External

Third-party libraries vendored into this project.

## `DeGiorgi/`

- **Source**: https://github.com/scottnarmstrong/DeGiorgi
- **Commit**: `4c1b307`
- **Authors**: Scott Armstrong, Julia Kempe
- **Paper**: arXiv:2604.05984
- **License**: Apache-2.0 (`DeGiorgi/LICENSE`)

Original `LICENSE`, `README.md`, and `CITATION.cff` are preserved unmodified.
Any modifications we make are tracked in `DeGiorgi/MODIFICATIONS.md` per
Apache-2.0 §4(b).

## `Schoenflies/`

- **Source**: https://github.com/alonamaloh/schoenflies-lean
- **Commit**: `05a43d29cde026618777db3d4e4316204ccca237`
- **Author**: Álvaro Begué
- **License**: Apache-2.0 (`Schoenflies/LICENSE`)

The original `LICENSE`, README content (`UPSTREAM_README.md`), and
`formalization.yaml` are preserved. Compatibility changes and the module-path
relocation are recorded in `Schoenflies/MODIFICATIONS.md`.
## `ClassificationOfSurfaces/`

- **Source**: https://github.com/mccorvie/classification-of-surfaces
- **Commit**: `e3c7230fe78d7b056a415d9ecae6f77887046b32`
- **Authors**: ClassificationOfSurfaces contributors
- **License**: Apache-2.0 (`ClassificationOfSurfaces/LICENSE`)

Selected finite planar mesh, line-subdivision, free-triangle and geometric
attachment modules, plus native PrePolygon triangulation and the remaining
closed polygonal region after a geometric one-edge deletion.
The original namespace, README, attribution and documentation are retained.
See `ClassificationOfSurfaces/PORTING.md`, `MODIFICATIONS.md` and `UPSTREAM.patch`
  for scope, exact changes and verification. This port does not include the
  upstream surface-classification or polygonal Jordan development.

## `GraphCoveringTheory/`

- **Source**: GraphCoveringTheory development (Kurosh subgroup theorem), ported for the team Lake library
  ("GC revision197 compatibility port").
- **Commit**: `c918a72c5170503c98fd66a0f3116b7bfcd1250c` (as stated in the file headers)
- **License**: Apache-2.0 (as stated in the file headers). The referenced `LICENSE-GraphCoveringTheory` and
  `docs/geometrization/BASELINE_PROVENANCE.json` are not in this repository (provenance gap reported 2026-11-07).

Modifications made in this project are recorded in `GraphCoveringTheory/MODIFICATIONS.md` and, since 2026-11-07,
by a dated change notice in each modified file.

## `GrushkoNeumannTheorem/`

- **Source**: Marshall Hall / Grushko–Neumann development, ported for the team Lake library (proof bodies and
  declaration names retained), per the file headers; the referenced
  `docs/geometrization/BASELINE_PROVENANCE.json` is not in this repository (provenance gap reported 2026-11-07).

Modifications made in this project are recorded in `GrushkoNeumannTheorem/MODIFICATIONS.md` and, since 2026-11-07,
by a dated change notice in each modified file.

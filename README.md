# Unconditional Lean 4 Verification of the Six-Vertex Airy Line Ensemble Limit

This Lean 4 package (`leanprover/lean4:v4.24.0`, `mathlib` `v4.24.0`) combines:

1. **`SixVertexJams`** (`615` modules, imported by `SixVertexJams.lean`): the complete formalization of *Arctic edge fluctuations of the domain-wall six-vertex model* (Yuchen Liao and Jianan Zhang), covering all admissible six-vertex regimes ($0 < a, b \le c$: disordered, critical $\Delta = -1$, and antiferroelectric) and all four arctic corners.
2. **`AggarwalHuang`** (`2,716` modules, imported by `AggarwalHuang.lean`): the complete unconditional formalization of Theorem 2.9 and Corollary 2.11 of *Strong Characterization for the Airy Line Ensemble* ([Aggarwal and Huang, arXiv:2308.11908v2](https://arxiv.org/abs/2308.11908v2)).

Previously, `SixVertexJams` relied on a single project-level axiom, `SixVertexJams.LineEnsemble.aggarwalHuang_characterization` (`SixVertexJams/AggarwalHuang.lean`), stating the diffusion-one, zero-slope specialization of Aggarwal–Huang Corollary 2.11(2) (Theorem 8.1 of the six-vertex manuscript). In this unified package, `SixVertexJams/AggarwalHuang.lean` imports `AggarwalHuang.CharacterizationCompleted` and proves `aggarwalHuang_characterization` directly as a `theorem` from `AggarwalHuang.sixVertexCharacterization`.

**Status: 100% UNCONDITIONAL (`0 sorry`, `0 admit`, `0 custom axioms`, `0 unsafe`).**
Every theorem in both `SixVertexJams` and `AggarwalHuang` depends exclusively on Lean's three standard logical axioms:
`[propext, Classical.choice, Quot.sound]`.

---

## Main Unconditional Theorems

### Six-Vertex Arctic Airy Line Ensemble Limit & Corollaries (`SixVertexJams`)

- **Theorem 1.2 (Airy line ensemble limit in the manuscript's exact finite path convention, all four corners & all admissible weight regimes $0 < a, b \le c$):**
  - `SixVertexJams.ArcticCorner.tendsto_paperEnsembleLaw` (`SixVertexJams/ArcticAiryLimit.lean`)
  - `SixVertexJams.ArcticCorner.tendsto_ensembleLaw` (`SixVertexJams/ArcticAiryLimit.lean`)
  - `SixVertexJams.LineEnsemble.tendsto_arcticEnsemble` (`SixVertexJams/ArcticAiryLimit.lean`)
- **Corollary 1.3 (One-point GUE Tracy–Widom convergence along the arctic curve):**
  - `SixVertexJams.LineEnsemble.tendsto_normalizedArcticRowLaw_tracyWidom` (`SixVertexJams/ArcticAiryLimit.lean`)
  - `SixVertexJams.LineEnsemble.tracyWidomGUELaw_cdf` (`SixVertexJams/ArcticAiryLimit.lean`, Fredholm-series CDF identification)
- **Theorem 8.1 & Proposition 8.2 (Discharged Aggarwal–Huang characterization & diffusion-two shift classification):**
  - `SixVertexJams.LineEnsemble.aggarwalHuang_characterization` (`SixVertexJams/AggarwalHuang.lean`)
  - `SixVertexJams.LineEnsemble.exists_parabolicAiryShift_of_gibbs` (`SixVertexJams/BrownianEdgeIdentification.lean`)
- **Stationary Airy Law Existence, Uniqueness & Probe Identity (Equation (8.1)):**
  - `SixVertexJams.Airy.exists_stationaryAiryLaw` (`SixVertexJams/StationaryAiryExistence.lean`)
  - `SixVertexJams.Airy.stationaryAiryLaw_unique` (`SixVertexJams/AiryUniqueness.lean`)
  - `SixVertexJams.LineEnsemble.lintegral_stationaryAiryProbe_eq_one` (`SixVertexJams/ArcticAiryLimit.lean`)
- **Companion Six-Vertex Results (Arctic Curve, KPZ Tails, Large Deviations, Izergin–Korepin):**
  - `SixVertexJams.ArcticCorner.interpolatedShape_tendsto_zero` (Corollary 1.3 / Corollary 6.9, uniform convergence to the arctic curve)
  - `SixVertexJams.WindowLowerTail.exists_arctic_row_twoSided_tail` & `exists_arctic_compact_row_moderate_deviation` (Theorem 1.4, two-sided KPZ fluctuation tails and sharp $4/3$ upper tail)
  - `SixVertexJams.ArcticCorner.tendsto_fixedRowLogTail_arcticRate` (Theorem 1.5, fixed-row upper-tail large deviations)
  - `SixVertexJams.Inhomogeneous.partition_eq_izergin` (Izergin–Korepin determinant in all three regimes)

### Aggarwal–Huang Strong Characterization (`AggarwalHuang`)

All exported in `AggarwalHuang/CharacterizationCompleted.lean`:
- **Theorem 2.9:** `AggarwalHuang.strongCharacterization`
- **Corollary 2.11(1) (`σ > 0`):** `AggarwalHuang.characterization_atCurvature`
- **Corollary 2.11(2) (prescribed slope):** `AggarwalHuang.characterization_atSlope`
- **Corollary 2.11(2) (zero slope / tight parabola):** `AggarwalHuang.zeroSlopeCharacterization`
- **Corollary 2.11(2) (`σ > 0` & slope):** `AggarwalHuang.characterization_atCurvatureAndSlope`
- **Six-vertex specialization:** `AggarwalHuang.sixVertexCharacterization`

---

## Build & Verification

With Lean `v4.24.0` managed by Elan:

```sh
lake exe cache get
lake build
```

`lake build` builds both default library targets (`SixVertexJams` and `AggarwalHuang`, covering all `3,333` library modules).

To run the axiom and kernel-environment audits after building:

```sh
# Fast shared-state CollectAxioms check over ALL SixVertexJams + AggarwalHuang declarations
# plus #print axioms on all headline theorems:
lake env lean VerifyUnconditional.lean

# Original 421-target SixVertexJams #print axioms audit:
lake env lean AxiomAudit.lean

# Full 4,906-target AggarwalHuang #print axioms audit:
lake env lean Audit.lean
```

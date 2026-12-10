# weighted-enstrophy-identities

[![certify.yml](https://github.com/BenFrohman/weighted-enstrophy-identities/actions/workflows/certify.yml/badge.svg?branch=main)](https://github.com/BenFrohman/weighted-enstrophy-identities/actions/workflows/certify.yml)

## Current official CI kernel certificate

[certificates/kernel-certificate-run47188263938-d66153ec/](certificates/kernel-certificate-run47188263938-d66153ec/) holds the unmodified CI artifact from [run 47188263938](https://github.com/BenFrohman/weighted-enstrophy-identities/actions/runs/47188263938) on commit `d66153ec` (main), whose Lean sources match this branch. Quoted from its files:
- `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- `Build completed successfully (8273 jobs).`
- `RESULT: 0 hits`
- `AUDIT PASS: 115 theorems in 8 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- `RESULT: 9 of 9 modules replayed through the kernel, 0 failures`

The earlier certificate files in `certificates/` (run 44034090289) are kept unchanged as history.

## Kernel certificate

[certificates/CERTIFICATE.md](certificates/CERTIFICATE.md): commit `57ab6dd`, `leanprover/lean4:v4.30.0-rc1`. `lake build` passes; the sorry/axiom scan finds 0 hits; **101 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`**; 8 of 8 modules replayed through the kernel, 0 failures ([CI run](https://github.com/BenFrohman/weighted-enstrophy-identities/actions/runs/43937829839)).

Lean 4 + Mathlib (`leanprover/lean4:v4.30.0-rc1`, Mathlib `v4.30.0-rc1`) formalization of two
exact balance identities, and related lemmas, for the 3-D incompressible Navier–Stokes vorticity equation on the
torus `T³`, from *An a-posteriori Lyapunov functional approach* by Benjamin Stanley Frohman.
Build: `lake build`, 0 `sorry`; `lake env lean AxiomAudit.lean` reports only `propext`,
`Classical.choice`, `Quot.sound`.

## Setting

Fields `u, ω : T³ → ℝ³` (time-dependent), scalar weight `φ`, with
`div u = 0`, the vorticity equation `∂ₜω + (u·∇)ω = (ω·∇)u + νΔω`, and the weight equation
`∂ₜφ + u·∇φ = |ω|²`. The relation `ω = curl u` is not used by either identity.

## Theorems

**Identity (1)** (`WeightedEnstrophy.enstrophy_identity`, `Trig.enstrophy_identity_T3`).
For the enstrophy `‖ω‖²_{L²} = ∫|ω|²`:
`d/dt (½‖ω‖²_{L²}) = ∫ ωᵢωⱼ∂ⱼuᵢ − ν∫|∇ω|²`
(formalized as `d/dt ∫|ω|² = 2∫ωᵢωⱼ∂ⱼuᵢ − 2ν∫|∇ω|²`). The transport term is
`Σₖ∂ₖ(uₖ|ω|²/2) − (div u)|ω|²/2` and integrates to zero.

**Identity (2)** (`WeightedEnstrophy.weighted_identity`, `Trig.weighted_identity_T3`).
`d/dt ∫|ω|⁴φ = 4∫|ω|²φ ω·(ω·∇)u + 4ν∫|ω|²φ ω·Δω + ∫|ω|⁶`.
The two transport terms combine into `(u·∇)(|ω|⁴φ) = Σₖ∂ₖ(uₖ|ω|⁴φ) − (div u)|ω|⁴φ`, which
integrates to zero. `stretch_eq` identifies `Σᵢⱼ ωᵢωⱼ∂ⱼuᵢ` with `ω·(ω·∇)u`.

Supporting results: the torus divergence lemma `int_adv_eq_zero` (`∫(u·∇)g = 0` when
`div u = 0`), the pointwise identities `adv_eq`, `wLapW_eq` (`ω·Δω = Σₖ∂ₖ(ωᵢ∂ₖωᵢ) − |∇ω|²`),
`two_w_adv`, and the pre-integration forms `dt_vsq_div`, `dt_weighted_div`.

## On what class these are proved

1. **Any periodic differential algebra** (`WeightedEnstrophy/Abstract.lean`): a commutative
   `K`-algebra `A` with three spatial derivations `∂ₖ`, a time derivation `∂ₜ`, a `K`-linear
   integral `I : A → B` and a map `Dₜ : B → B` with `I(∂ₖf) = 0` and `I(∂ₜf) = Dₜ(I f)`.
   Both identities follow from these two properties alone.
2. **Trigonometric polynomials on `T³`** (`WeightedEnstrophy/TrigModel.lean`): finite sums
   `Σₙ fₙ e^{2πi n·x}`, coefficients in any commutative `ℂ`-algebra `R` with a derivation `D`
   (`enstrophy_identity_T3`, `weighted_identity_T3`).
3. **Smooth periodic fields** (`WeightedEnstrophy/Smooth.lean`): `A` is the algebra of real
   `C^∞` functions `f(t,a,b,c)` on `ℝ × ℝ³` that are 1-periodic in each of `a, b, c`, i.e.
   smooth time-dependent fields on `T³ = (ℝ/ℤ)³`. Here `∂ₖ, ∂ₜ` are Fréchet partial derivatives,
   `I f (t) = ∫₀¹∫₀¹∫₀¹ f(t,a,b,c) dc db da` and `Dₜ = d/dt`. Both properties of `I` are proved:
   - `Smooth.int_d`: `∫_{T³} ∂ₖ f = 0` (from `Torus.torusIntegral_deriv_a/b/c`, which hold for
     `C¹` integrands periodic in the differentiated variable);
   - `Smooth.hasDerivAt_I`, `Smooth.int_dt`: `d/dt ∫_{T³} f = ∫_{T³} ∂ₜ f` (from
     `Torus.hasDerivAt_torusIntegral`, which holds when `f` and `∂ₜf` are jointly continuous).

   So `Smooth.enstrophy_identity_smooth` and `Smooth.weighted_identity_smooth` hold for every
   smooth periodic `u, ω, φ` satisfying `div u = 0`, the vorticity equation and the weight
   equation, which enter as hypotheses.

## Further results (`WeightedEnstrophy/Lyapunov.lean`, `WeightedEnstrophy/Fourier/`)

Proved:
- `Fourier.L2_strain_eq`: for `L²(T³)` fields whose Fourier coefficients are those of a
  divergence-free `u`, its vorticity and its strain `S = ½(∇u+∇uᵀ)`,
  `Σᵢⱼ‖Sᵢⱼ‖₂² = ½ Σᵢ‖ωᵢ‖₂²`. `Fourier.L2_strain_le` gives `‖S‖₂ ≤ ‖ω‖₂`.
- `Lyapunov.dS_identity_smooth`: for smooth periodic solutions,
  `d/dt (½‖ω‖²_{L²} − (κ/2)∫|ω|⁴φ) = ∫ωᵢωⱼ∂ⱼuᵢ − ν∫|∇ω|² − (κ/2)(4∫|ω|²φ ωᵢωⱼ∂ⱼuᵢ + 4ν∫|ω|²φ ω·Δω + ∫|ω|⁶)`. This is an
  exact identity. It contains no `‖ω(t)‖_{L∞}`.
- `Lyapunov.le_integral_sq_of_deriv`: if `g(0)=0` and `g'(s) = h(s) ≤ ‖ω(s)‖²_{L∞}` on `[0,t]`
  (`h` and `s ↦ ‖ω(s)‖_{L∞}` continuous), then `g(t) ≤ ∫₀ᵗ ‖ω(s)‖²_{L∞} ds`. Applied to
  `g(s) = φ(s,X(s))` along a particle path, this is the bound `φ ≤ ∫₀ᵗ ‖ω(s)‖²_{L∞} ds`. The chain
  rule along the path is not formalized.
- `Lyapunov.ode_bounded`: when `κ > 0`, every solution of `y' = y²(C − κy)` on `[0,T]` satisfies
  `min(y₀, C/κ, 0) ≤ y(t) ≤ max(y₀, C/κ, 0)`. This needs no assumption on `T`.

The `p = 2` case of `CalderonZygmundLp` (`WeightedEnstrophy/CalderonZygmund.lean`):
- `int_gradU_sq_eq` / `Smooth.int_gradU_sq_eq_smooth`: for smooth periodic divergence-free `u`
  with `ω = curl u`, `∫_{T³} Σᵢⱼ(∂ⱼuᵢ)² = ∫_{T³} |ω|²` (pointwise identity `gradU_sq_eq` plus
  integration by parts; `Smooth.D_comm`: the derivatives commute).
- `Lyapunov.calderonZygmundLp_two : CalderonZygmundLp 2`, with constant `C = 1`:
  `∫_{T³} |∂ⱼuᵢ(t,·)|² ≤ ∫_{T³} |ω(t,·)|²` for every `t, i, j`.
- `Lyapunov.cz_hypotheses_nonvacuous`: `u = (sin 2πb, 0, 0)` satisfies the hypotheses and has
  `∂₁u₀ ≠ 0`.

Stated as `Prop` definitions and not proved (apart from the `p = 2` case above). No theorem
assumes them as a hypothesis:
- `CalderonZygmundLp p` for `p ≠ 2`: `∫|∂ⱼuᵢ|^p ≤ C∫|ω|^p` on smooth periodic divergence-free
  fields. This is the classical theorem for `1 < p < ∞` (`Lᵖ` boundedness of the Riesz
  transforms on `T³`), and only `p = 2` is formalized here. The `L∞` version is false and is not
  stated.
- `WeightedToSupReduction κ ν`: a bound on `½‖ω‖²_{L²} − (κ/2)∫|ω|⁴φ` over `[0,T)` would force a bound on `‖ω‖²_{L∞}` over the same `[0,T)`, with a constant that may depend on `T`.
- `PhiSupControl ν`: for each horizon `T`, a bound on `|φ|` over `[0,T)`; the bound may depend on `T`.

The repository contains no regularity theorem for Navier–Stokes. The absorption step that uses
an `L∞` Calderón–Zygmund bound, the reduction from `½‖ω‖²_{L²} − (κ/2)∫|ω|⁴φ` to `‖ω‖_{L∞}`, and the bootstrap are not proved.

## Layout

- `WeightedEnstrophy/Abstract.lean`, `TrigModel.lean`, `TorusCalculus.lean`, `Smooth.lean`,
  `Lyapunov.lean`, `Fourier/Basic.lean`, `Fourier/Strain.lean`, `CalderonZygmund.lean`
- `AxiomAudit.lean`: kernel axiom audit
- `paper/main.tex`: step-by-step derivations
- `ip_pipeline/seal_and_verify.py`, `audit/`, `PROVENANCE_MERKLE_ROOT.json`: Titan-Audit,
  SealGuard and Sentinel-Gate certificates over git-tracked files

License: Apache-2.0. © 2026 Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718).

## Copyright, license and scope

Copyright 2026 Benjamin Stanley Frohman (ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)). Licensed under the Apache License, Version 2.0; see `LICENSE` and `NOTICE`.

What is proved vs. conditional: The balance identities are proved for the class stated in "On what class these are proved"; any remaining assumptions are named `Prop`s passed explicitly. Every hypothesis is a named `Prop` passed as an explicit argument. Nothing in this repository claims to solve the Clay Millennium problem or global regularity for unmodified 3D Navier–Stokes.

## Citation

Cite this work with [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button).

## Zenodo records: current versions

Zenodo records cited above or linking to this repository, with their concept DOI and the current version on Zenodo. Version DOIs cited elsewhere in this README for a specific earlier version are left as they were.

- Enstrophy and Weighted-Enstrophy Balance Identities on T3: a Lean 4 Formalization: concept DOI (all versions) [10.5281/zenodo.23905373](https://doi.org/10.5281/zenodo.23905373); current version v1.0.1.1 (2026-11-02) [10.5281/zenodo.23905392](https://doi.org/10.5281/zenodo.23905392).

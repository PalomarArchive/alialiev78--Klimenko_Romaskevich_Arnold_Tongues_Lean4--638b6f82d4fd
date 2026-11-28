# Asymptotic Properties of Arnold Tongues and Josephson Effect — Lean 4 Formalization

A. Klimenko and O. Romaskevich, *Asymptotic properties of Arnold tongues and Josephson effect*, *Moscow Mathematical Journal* 14(2), 367–384 (2014). [arXiv v3](https://arxiv.org/abs/1305.6746v3) · [DOI](https://doi.org/10.17323/1609-4514-2014-14-2-367-384)

**Formalization author and maintainer** Ali Aliev (`alialiev78`).

**AI contribution** OpenAI Chat GPT performed the AI-assisted proof development, local verification, and archive preparation.

## Scope

The project formalizes rotation numbers, Arnold tongue boundaries, and Bessel asymptotics for the Josephson equation. The correspondence uses arXiv:1305.6746v3.

- Theorems 1 and 2 are proved, including the rotation-number estimate and the Bessel approximation for both boundaries under cosine forcing.
- Theorem 3 is proved with a Lipschitz response (f) to obtain a single-valued flow.
- Theorem 4’s printed damping-uniform estimate fails on the class of real-analytic forcings with fixed admissibility bounds. The selected statement explicitly requires `AnalyticAt ℝ g t` at every real `t`. The corrected logarithmic contribution to the normalized bias error is `K₃ log(b/μ)/(bμ)`.
- The phase in (10) is corrected. The stationary-phase expansion in (28) is proved at differentiable zeros and extended to one-sided slopes.
- A single selected theorem gives one slowly oscillating Lipschitz forcing with exact Bessel limit ranges, modulated tongue widths, exact endpoint and width limit sets, and a unique transverse coincidence in every sufficiently late phase cell. At late coincidences the width opens linearly. Uniqueness and transversality also hold for cosine forcing.

The project uses 133 Lean files. The comparison selects 36 statements, and the axiom audit covers 135 declarations. The statement correspondence is recorded in `formalization.yaml`.

## Build

Use the toolchain in `lean-toolchain` and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake build Axioms
```

Project code is [MIT-licensed](LICENSE). [Citation metadata](CITATION.cff)

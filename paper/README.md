# 002 · Proof guide and local check

[Read the guide](guide.pdf) · [LaTeX source](guide.tex) · [Component diagram](components.svg) · [Local log](verification.txt)

The guide, source and log match [v1](https://github.com/spikeyang1030-maker/Loop-Connectivity/releases/tag/v1). The diagram illustrates the connected-component test for one time and budget.

Rebuild the guide here with Tectonic 0.17.0.

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic guide.tex
```

The log records a local rebuild using an existing mathlib cache. Its 47 file hashes use paths relative to the repository root. See the [Lean source map](../Loops/) and [verification instructions](../README.md#reproduce). The check does not include project 001.

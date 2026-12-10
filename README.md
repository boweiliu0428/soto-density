# Rare flips and a density that never settles

**Bowei Liu** · Department of Physics, Princeton University, Princeton, New Jersey 08544, USA

Start with an infinite row of fair coin tosses and update each bit by the same local rule. Can the chance of a bit flipping on the next step tend to zero while the chance of seeing a one keeps drifting? Yes. A theorem from 2013 gives a binary cellular automaton for which every number from 0 to 1/2 is a limit point of that density.

The note explains why this is a counterexample to the finite-radius conjecture of Fukś and Gómez Soto, including their allowance for complex exponential sums. [Read the note (PDF)](soto-note.pdf) · [LaTeX source](soto-note.tex)

The Lean proof starts with one explicit input from the 2013 paper, the existence of a rule with the specified limit laws. It checks the deduction from that input, including the equality between the flip probability and the fraction of finite input words on which two successive updates disagree. [Final theorem](SotoDensity/Conjecture.lean) · [Proof inventory](SotoDensity/PROGRESS.md) · [Verification record](verification.txt)

## Reproduce

The verification uses Lean 4.36.0 and mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a Lake workspace with this pin, copy `SotoDensity.lean` and `SotoDensity/` to its root and add this target to `lakefile.toml`.

```toml
[[lean_lib]]
name = "SotoDensity"
leanOptions = { warningAsError = true }
```

After copying `Audit.lean` and `tools/` alongside the library, run

```sh
lake build SotoDensity
lake env lean Audit.lean
lake env python -B tools/replay.py
python -B tools/crosscheck.py
```

The kernel replay driver uses Lean’s checking API on each compiled module in a fresh process. The independent finite checks use only the Python standard library.

## Sources

The conjecture allows complex bases of modulus at most one. The paper’s examples concern elementary rules, and the deduction applies to its general finite-radius wording. [Fukś and Gómez Soto, Conjecture 1](https://doi.org/10.25088/ComplexSystems.23.1.1)

The binary-alphabet realization used here is Corollary 8 of the February 2013 version. [Hellouin de Menibus and Sablik, p. 36](https://arxiv.org/pdf/1301.1998v2#page=36)

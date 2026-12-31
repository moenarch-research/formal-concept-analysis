# formal-concept-analysis

[![CI](https://github.com/moenarch-research/formal-concept-analysis/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/formal-concept-analysis/actions/workflows/ci.yml)

Attribute implications, the Duquenne–Guigues base, next closure and scaling for formal contexts, in Lean 4 on top of Mathlib’s `Order.Concept`.

**[Tour with examples](https://moenarch-research.github.io/formal-concept-analysis/)** · [all definitions and theorems](https://moenarch-research.github.io/formal-concept-analysis/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`FormalConceptAnalysis.BasicTheorem`](FormalConceptAnalysis/BasicTheorem.lean) | the basic theorem on concept lattices: which complete lattices are isomorphic to the concept lattice of a given relation |
| [`FormalConceptAnalysis.Implication`](FormalConceptAnalysis/Implication.lean) | attribute implications and when they hold; the Armstrong rules are sound and complete; the intents are the models of the implications that hold; computed closure under a list of implications |
| [`FormalConceptAnalysis.Base`](FormalConceptAnalysis/Base.lean) | pseudo-intents and the Duquenne–Guigues base, for any closure operator on finite sets: it is complete, no complete set of implications has fewer members, and it can be computed |
| [`FormalConceptAnalysis.NextClosure`](FormalConceptAnalysis/NextClosure.lean) | the lectic order; Ganter’s next closure step; the list of all closed sets, in particular of all intents |
| [`FormalConceptAnalysis.Scaling`](FormalConceptAnalysis/Scaling.lean) | many-valued contexts and their conceptual scaling; functional dependencies of tables as attribute implications |

For example:

```lean
theorem nonempty_conceptIso_iff :
    Nonempty (L ≃o Concept α β r) ↔ ∃ (γ : α → L) (μ : β → L),
      SupDense (range γ) ∧ InfDense (range μ) ∧ ∀ a b, r a b ↔ γ a ≤ μ b

theorem derives_iff_follows {L : Set (Implication β)} {i : Implication β} :
    Derives L i ↔ Follows L i

theorem encard_stemBase_le [DecidableEq β] (hL : Axiomatizes c L) :
    (stemBase c).encard ≤ L.encard

theorem mem_closedSets : A ∈ closedSets c ↔ c.IsClosed A
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "FormalConceptAnalysis"
git = "https://github.com/moenarch-research/formal-concept-analysis"
rev = "v0.1.0"
```

Then `import FormalConceptAnalysis`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Implications have finite premises and conclusions. The set of attributes may be infinite in the theorem on the Armstrong rules. The theorem that the intents are the models, next closure and the computed base need finitely many attributes. For the base and next closure of a context, the set of objects has to be finite as well. The basic theorem has no finiteness condition.

Mathlib has the concept lattice as a complete lattice, with formulas for suprema and infima. It also has the isomorphism between a complete lattice and the concept lattice of its own order (`DedekindCut.principalIso`). This library adds the criterion for a given relation.

The base is computed by going through all sets of attributes by size. Ganter’s algorithm, which finds the pseudo-intents with next closure, is not formalised. Nothing is proved about running times. The computations are meant for small examples.

Many-valued contexts have a value for each object and attribute. Missing values are not covered. Attribute exploration, association rules, and fuzzy contexts are not covered either.

## Related work

* [tomhanika/leanFCA](https://github.com/tomhanika/leanFCA) is a larger library on the same subject, also on top of Mathlib’s `Order.Concept`. It has the basic theorem, Armstrong’s rules, the canonical base with its minimality, NextClosure, and many-valued contexts with functional dependencies. It computes the base with the lectic order, which is not done here. It goes on to reduced contexts, bonds, scale measures and association rules.
* [Lv-00-ANI/Fate-world-prediction](https://github.com/Lv-00-ANI/Fate-world-prediction) proves inside another project that the Duquenne–Guigues base is complete and has no redundant member.

The two libraries were written independently. Here the base is treated for any closure operator on finite sets, of which the closure of a context is one case.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests go through all contexts with two and with three attributes, up to repeated rows. They compare the listed intents with the intersections of rows, check that the computed base is complete, and look for smaller sets of implications. The cases with two attributes are checked by Lean’s kernel. The cases with three attributes use `#guard`, so they are evaluated and not checked by the kernel. The example of living beings and water by Ganter and Wille, with its 19 concepts, is checked by the kernel.

## References

* B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*, Springer (1999)
* R. Wille, *Restructuring lattice theory: an approach based on hierarchies of concepts*, in: Ordered Sets (1982)
* J.-L. Guigues and V. Duquenne, *Familles minimales d’implications informatives résultant d’un tableau de données binaires*, Mathématiques et sciences humaines 95 (1986)
* B. Ganter, *Two basic algorithms in concept analysis*, in: Formal Concept Analysis, ICFCA 2010, Lecture Notes in Computer Science 5986 (2010)
* W. W. Armstrong, *Dependency structures of data base relationships*, in: Information Processing 74 (1974)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)

/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalConceptAnalysis
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# A table with crosses

Which things belong together, and what do they have in common? Here are five vehicles and four
properties.

| | wheels | engine | flies | floats |
| --- | --- | --- | --- | --- |
| bicycle | × | | | |
| car | × | × | | |
| aeroplane | × | × | × | |
| rowing boat | | | | × |
| ferry | | × | | × |

Two kinds of knowledge are hidden in such a table. One is a system of **concepts**, such as
"vehicles with wheels" or "vehicles with an engine", ordered from general to special. The other is a
set of **rules**, such as "everything that flies has wheels". *Formal concept analysis* finds both,
and it finds all of them.

A table of this kind is called a **formal context**. In Lean it is a relation between objects and
attributes. We number the vehicles from 0 to 4 and the properties from 0 to 3.
-/

namespace FormalConceptAnalysisTest.Tour

open FormalConceptAnalysis Order

abbrev wheels : Fin 4 := 0
abbrev engine : Fin 4 := 1
abbrev flies : Fin 4 := 2
abbrev floats : Fin 4 := 3

/-- The rows of the table. -/
def rows : Fin 5 → Finset (Fin 4) :=
  ![{wheels}, {wheels, engine}, {wheels, engine, flies}, {floats}, {engine, floats}]

/-- Vehicle `v` has property `p`. -/
def vehicles (v : Fin 5) (p : Fin 4) : Prop := p ∈ rows v

instance : DecidableRel vehicles := fun v p =>
  inferInstanceAs (Decidable (p ∈ rows v))

/-!
# A concept is a group that fits its description

Take the bicycle, the car and the aeroplane. What they share is wheels, and nothing else. In the
other direction, the vehicles with wheels are exactly these three. The group and the description
determine each other, and such a pair is a **concept**.

The bicycle and the car alone are not the group of a concept. They too share only wheels, but the
aeroplane has wheels as well.

Mathlib, Lean's library of mathematics, already defines concepts and their order. This library adds
a way to list them. `intents` computes the descriptions of all concepts:
-/

/-- Print a set of properties in words. -/
def words (s : Finset (Fin 4)) : List String :=
  ((List.finRange 4).filter (· ∈ s)).map !["wheels", "engine", "flies", "floats"]

/--
info: []
[floats]
[engine]
[engine, floats]
[wheels]
[wheels, engine]
[wheels, engine, flies]
[wheels, engine, flies, floats]
-/
#guard_msgs in
#eval for s in intents vehicles do IO.println (words s)

/-!
There are eight. The first describes all five vehicles, because no property is common to all. The
last is the description of the empty group: no vehicle has all four properties. That these are all
the concepts is a theorem, `card_concept`:
-/

example : Nat.card (Concept (Fin 5) (Fin 4) vehicles) = 8 := by
  rw [card_concept]
  decide +kernel

/-!
In the picture, a line leads from a more general concept down to a more special one. Going down, the
descriptions get longer and the groups get smaller.

![The eight concepts as a diagram, from all five vehicles at the top to none](docs/lattice.svg)

"Wheels, engine" lies below both "wheels" and "engine". Mathlib proves that the concepts of any
table form a **complete lattice**: any collection of them has a most special concept above it and a
most general one below it.

# Rules that the table obeys

"Everything that flies has wheels and an engine" is true in this table, since only the aeroplane
flies. "Everything with an engine has wheels" is false, because of the ferry. Such rules are called
**implications**. The library writes `⟨A, B⟩` for "whatever has all properties in `A` has all
properties in `B`", and `Holds` for "true in this table".
-/

example : Holds vehicles ⟨{flies}, {wheels, engine}⟩ := by decide +kernel

example : ¬ Holds vehicles ⟨{engine}, {wheels}⟩ := by decide +kernel

/-- No vehicle here has wheels and floats. So this rule has no exception, whatever it concludes. -/
example : Holds vehicles ⟨{wheels, floats}, {engine, flies}⟩ := by decide +kernel

/-!
Rules can be derived from other rules. Three steps are enough, known as **Armstrong's rules**:

* what you have, you have: `A → B` if `B` is part of `A`;
* you may add the same properties on both sides;
* from `A → B` and `B → C` follows `A → C`.

`Derives L i` says that these steps lead from the rules in `L` to the rule `i`. They never lead to
something wrong, and they miss nothing: whatever is true in every table that obeys `L` can be
derived. A table with a single row is enough to refute the others.
-/

example {β : Type} [DecidableEq β] {L : Set (Implication β)} {i : Implication β} :
    Derives L i ↔ ∀ r : Unit → β → Prop, (∀ j ∈ L, Holds r j) → Holds r i :=
  derives_iff_forall_context

/-!
# The shortest list of rules

A table obeys many rules, and most of them are repetitions of others. Is there a short list from
which all of them can be derived? For a finite table, Guigues and Duquenne found a list that is as
short as possible. It is made of rules `A → B`, where `B` is everything that `A` implies in the
table, and `A` runs through certain sets of properties, the **pseudo-closed** ones. For our table
the library computes two of them:
-/

example : pseudoClosedSets (attributeClosure vehicles) =
    {{flies}, {wheels, floats}} := by
  decide +kernel

/-- What flies has wheels and an engine. -/
example : attributeClosure vehicles {flies} = {wheels, engine, flies} := by
  decide +kernel

/-- What has wheels and floats has everything. That means here: there is no such vehicle. -/
example : attributeClosure vehicles {wheels, floats} =
    {wheels, engine, flies, floats} := by
  decide +kernel

/-!
So two sentences contain all rules of the table. The first theorem says that nothing is missing and
nothing wrong is added. The second says that no other complete list is shorter.
-/

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (r : α → β → Prop) [DecidableRel r]
    (i : Implication β) :
    Derives (stemBase (attributeClosure r)) i ↔ Holds r i :=
  axiomatizes_attributeClosure.mp axiomatizes_stemBase i

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (r : α → β → Prop) [DecidableRel r]
    (L : Set (Implication β)) (h : ∀ i, Derives L i ↔ Holds r i) :
    (stemBase (attributeClosure r)).encard ≤ L.encard :=
  encard_stemBase_le (axiomatizes_attributeClosure.mpr h)

/-!
# One balloon spoils it

The rules are true of the table, not of the world. Add a hot-air balloon. It flies, without wheels
and without an engine that drives it.
-/

/-- The same vehicles, and the balloon as number 5. -/
def withBalloon (v : Fin 6) (p : Fin 4) : Prop :=
  p ∈ (Fin.snoc rows {flies} : Fin 6 → Finset (Fin 4)) v

instance : DecidableRel withBalloon := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

example : ¬ Holds withBalloon ⟨{flies}, {wheels, engine}⟩ := by decide +kernel

/-- Now the shortest list has four rules instead of two. -/
example : pseudoClosedSets (attributeClosure withBalloon) =
    {{engine, flies}, {wheels, flies}, {wheels, floats}, {flies, floats}} := by
  decide +kernel

/-!
The simple rule about flying has broken into special cases: what flies and has an engine has wheels,
what flies and has wheels has an engine, and nothing flies and floats. A seaplane would change the
list again.

The same method answers a question about databases. If the customer number determines the city, and
the city determines the tax rate, then the number determines the tax rate. Such **functional
dependencies** between the columns of a table obey Armstrong's rules as well, and here too the
rules miss nothing. The theorem is `derives_iff_forall_table`.
-/

end FormalConceptAnalysisTest.Tour

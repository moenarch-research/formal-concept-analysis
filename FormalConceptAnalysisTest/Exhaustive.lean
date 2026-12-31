/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalConceptAnalysis

/-! Exhaustive checks on small contexts.

A context without repeated rows is given by the list of its rows. There are 16 such contexts with
two attributes and 256 with three. The checks with two attributes are run by Lean's kernel. The
checks with three attributes use `#guard`: they are evaluated by Lean's interpreter and are not
kernel-checked proofs. -/

namespace FormalConceptAnalysisTest

open FormalConceptAnalysis

variable {n : ℕ}

/-- All subsets of `Fin n`, as a list. -/
def allSets (n : ℕ) : List (Finset (Fin n)) := (List.finRange n).sublists.map List.toFinset

/-- The context whose objects are the positions in a list of rows. -/
def ofRows (F : List (Finset (Fin n))) : Fin F.length → Fin n → Prop := fun a b => b ∈ F.get a

instance (F : List (Finset (Fin n))) : DecidableRel (ofRows F) := fun a b =>
  inferInstanceAs (Decidable (b ∈ F.get a))

/-- The closure operator of this context. -/
abbrev cl (F : List (Finset (Fin n))) := attributeClosure (ofRows F)

/-- The intersections of rows, found without the closure operator. -/
def meets (F : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (F.sublists.map fun S => S.foldr (· ∩ ·) Finset.univ).toFinset

/-- The algorithm lists the intersections of rows, and no other sets. -/
def ListsMeets (F : List (Finset (Fin n))) : Prop :=
  (intents (ofRows F)).toFinset = meets F ∧ (intents (ofRows F)).length = (meets F).card

/-- The closure computed from the base is the closure of the context. -/
def BaseComplete (F : List (Finset (Fin n))) : Prop :=
  let L := ((allSets n).filter (· ∈ pseudoClosedSets (cl F))).map fun P => ⟨P, cl F P⟩
  ∀ A ∈ allSets n, closeUnder L A = cl F A

/-- No smaller set of implications describes the context, by testing all sets of implications of the
form `A → c A` with one member less. Every implication that holds follows from one of this form. -/
def NoSmallerBase (F : List (Finset (Fin n))) : Prop :=
  (pseudoClosedSets (cl F)).card = 0 ∨
    ∀ S ∈ (allSets n).sublistsLen ((pseudoClosedSets (cl F)).card - 1),
      ∃ A ∈ allSets n, closeUnder (S.map fun P => ⟨P, cl F P⟩) A ≠ cl F A

instance : DecidablePred (ListsMeets (n := n)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred (BaseComplete (n := n)) := fun F =>
  inferInstanceAs (Decidable (∀ A ∈ allSets n, closeUnder (_ : List _) A = cl F A))
instance : DecidablePred (NoSmallerBase (n := n)) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-! ### Two attributes, checked by the kernel -/

example : (allSets 2).sublists.length = 16 := by decide +kernel

example : ∀ F ∈ (allSets 2).sublists, ListsMeets F ∧ BaseComplete F ∧ NoSmallerBase F := by
  decide +kernel

/-! ### Three attributes, evaluated -/

#guard (allSets 3).sublists.length = 256
#guard ∀ F ∈ (allSets 3).sublists, ListsMeets F
#guard ∀ F ∈ (allSets 3).sublists, BaseComplete F
#guard ∀ F ∈ (allSets 3).sublists, NoSmallerBase F

/-- The different systems of intents of contexts with three attributes. -/
def systems : List (List (Finset (Fin 3))) :=
  ((allSets 3).sublists.map fun F => intents (ofRows F)).dedup

/-! There are 61 closure systems on three points. A separate program counted 1, 19, 33 and 8 of them
with 0, 1, 2 and 3 pseudo-closed sets. -/

#guard systems.length = 61
#guard (List.range 5).map (fun k => systems.countP fun F =>
  (pseudoClosedSets (cl F)).card = k) = [1, 19, 33, 8, 0]

/-! ### Functional dependencies

A table satisfies `A → B` iff the columns `A` contain as many different rows as the columns
`A ∪ B`. -/

/-- The number of different rows, if one looks at the columns in `A` only. -/
def rowsOn {k n : ℕ} (t : Fin k → Fin n → Fin 2) (A : Finset (Fin n)) : ℕ :=
  (Finset.univ.image fun g => (A.filter fun m => t g m = 0)).card

instance {k n : ℕ} (t : Fin k → Fin n → Fin 2) : DecidableRel (agreement (W := fun _ => Fin 2) t) :=
  fun p m => inferInstanceAs (Decidable (t p.1 m = t p.2 m))

/-- A dependency is an implication of the context of pairs of rows, and it can be read off the
numbers of different rows. All tables with two rows and two columns. -/
example : ∀ t : Fin 2 → Fin 2 → Fin 2, ∀ A B : Finset (Fin 2),
    (Holds (agreement (W := fun _ => Fin 2) t) ⟨A, B⟩ ↔ rowsOn t A = rowsOn t (A ∪ B)) ∧
      (Satisfies (W := fun _ => Fin 2) t ⟨A, B⟩ ↔ rowsOn t A = rowsOn t (A ∪ B)) := by
  decide +kernel

-- All 512 tables with three rows and three columns.
#guard ∀ t : Fin 3 → Fin 3 → Fin 2, ∀ A B : Finset (Fin 3),
  (Holds (agreement (W := fun _ => Fin 2) t) ⟨A, B⟩ ↔ rowsOn t A = rowsOn t (A ∪ B))

end FormalConceptAnalysisTest

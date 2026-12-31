/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalConceptAnalysis
import Mathlib.Data.Fin.VecNotation

/-! Worked examples. The computed ones are closed with `decide`, so Lean's kernel checks them.-/

namespace FormalConceptAnalysisTest

open FormalConceptAnalysis Order Set

/-! ### Living beings and water

The context of Ganter and Wille with eight living beings and nine attributes. -/

/-- The objects are 0 leech, 1 bream, 2 frog, 3 dog, 4 spike-weed, 5 reed, 6 bean, 7 maize. The
attributes are 0 needs water to live, 1 lives in water, 2 lives on land, 3 needs chlorophyll,
4 two seed leaves, 5 one seed leaf, 6 can move around, 7 has limbs, 8 suckles its offspring. -/
def livingRows : Fin 8 → Finset (Fin 9) :=
  ![{0, 1, 6}, {0, 1, 6, 7}, {0, 1, 2, 6, 7}, {0, 2, 6, 7, 8},
    {0, 1, 3, 5}, {0, 1, 2, 3, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}]

/-- The context of living beings. -/
def living (g : Fin 8) (m : Fin 9) : Prop := m ∈ livingRows g

instance : DecidableRel living := fun g m => inferInstanceAs (Decidable (m ∈ livingRows g))

/-- The algorithm lists 19 intents. -/
theorem length_intents_living : (intents living).length = 19 := by decide +kernel

/-- So the context has 19 concepts. -/
example : Nat.card (Concept (Fin 8) (Fin 9) living) = 19 := by
  rw [card_concept, length_intents_living]

/-- The first and the last intents in the lectic order. -/
example : (intents living).take 4 = [{0}, {0, 6}, {0, 6, 7}, {0, 3}] ∧
    (intents living).getLast? = some Finset.univ := by decide +kernel

/-- All beings here need water, and what has limbs can move around. -/
example : Holds living ⟨∅, {0}⟩ ∧ Holds living ⟨{7}, {6}⟩ := by decide +kernel

/-- What needs chlorophyll need not have one seed leaf, but if it also lives in water it does. -/
example : ¬ Holds living ⟨{3}, {5}⟩ ∧ Holds living ⟨{1, 3}, {5}⟩ := by decide +kernel

/-- The concept of the beings that live in water and on land: the frog and the reed. -/
example : attributeClosure living {1, 2} = {0, 1, 2} ∧
    (Finset.univ.filter fun g => ∀ m ∈ ({0, 1, 2} : Finset (Fin 9)), living g m) = {2, 5} := by
  decide +kernel

/-- The ten pseudo-intents. The same ten were found by a separate program. -/
theorem pseudoClosedSets_living : pseudoClosedSets (attributeClosure living) =
    {∅, {0, 4}, {0, 5}, {0, 7}, {0, 8}, {0, 1, 3}, {0, 2, 6}, {0, 3, 6}, {0, 2, 3, 4, 5},
      {0, 1, 2, 6, 7, 8}} := by decide +kernel

/-- So every complete set of implications for the living beings has at least ten members. -/
example {L : Finset (Implication (Fin 9))} (h : ∀ i, Derives (L : Set _) i ↔ Holds living i) :
    10 ≤ L.card := by
  have := card_stemBaseFinset_le (axiomatizes_attributeClosure.mpr h)
  rwa [card_stemBaseFinset, pseudoClosedSets_living, show Finset.card _ = 10 by decide] at this

/-! ### Numbers -/

/-- The numbers from 1 to 10 with the attributes even, odd, prime and square. -/
def numbers (n : Fin 10) (m : Fin 4) : Prop :=
  (n + 1 : ℕ) ∈ (![[2, 4, 6, 8, 10], [1, 3, 5, 7, 9], [2, 3, 5, 7], [1, 4, 9]] m : List ℕ)

instance : DecidableRel numbers := fun n _ =>
  inferInstanceAs (Decidable ((n + 1 : ℕ) ∈ (_ : List ℕ)))

/-- No number is both even and odd, and no prime is a square, so these pairs imply everything. -/
example : Holds numbers ⟨{0, 1}, Finset.univ⟩ ∧ Holds numbers ⟨{2, 3}, Finset.univ⟩ ∧
    ¬ Holds numbers ⟨{2}, {1}⟩ := by decide +kernel

/-! ### Standard scales -/

/-- The contranominal scale `≠` on three points has all eight subsets as intents, so it has no
implications beyond the trivial ones, and its base is empty. -/
example : (intents fun a b : Fin 3 => a ≠ b).length = 8 ∧
    stemBaseFinset (attributeClosure fun a b : Fin 3 => a ≠ b) = ∅ := by decide +kernel

/-- The order on four points has a chain of four concepts. -/
example : intents (fun a b : Fin 4 => a ≤ b) = [{3}, {2, 3}, {1, 2, 3}, Finset.univ] := by
  decide +kernel

/-- The nominal scale on three points: top, bottom and one concept for each value. -/
example : intents (nominalScale (Fin 3)) = [∅, {2}, {1}, {0}, Finset.univ] := by
  decide +kernel

/-- In the ordinal scale, "at least 2" implies "at least 1", but not conversely. -/
example : Holds (ordinalScale (Fin 3)) ⟨{2}, {1}⟩ ∧ ¬ Holds (ordinalScale (Fin 3)) ⟨{1}, {2}⟩ := by
  decide +kernel

/-- In the interordinal scale "at least 2" and "at most 1" exclude each other. -/
example : Holds (interordinalScale (Fin 3)) ⟨{.inl 2, .inr 1}, Finset.univ⟩ := by decide +kernel

/-- Scaling a table with a grade (0 to 2) and a pass mark (0 or 1). In the derived context a grade
of at least 2 implies a pass. -/
example : let t : Fin 4 → Fin 2 → Fin 3 := ![![0, 0], ![1, 0], ![1, 1], ![2, 1]]
    let r := derived t fun _ => ordinalScale (Fin 3)
    Holds r ⟨{⟨0, 2⟩}, {⟨1, 1⟩}⟩ ∧ ¬ Holds r ⟨{⟨0, 1⟩}, {⟨1, 1⟩}⟩ := by decide +kernel

/-! ### The basic theorem -/

/-- The power set of `α` is the concept lattice of `≠` on `α`. -/
example (α : Type) : Nonempty (Set α ≃o Concept α α (· ≠ ·)) := by
  refine nonempty_conceptIso_iff.mpr ⟨fun a => {a}, fun b => {b}ᶜ, fun x => ?_, fun x => ?_,
    fun a b => by simp [eq_comm]⟩
  · refine ⟨(fun a => {a}) '' x, image_subset_range _ _, ?_⟩
    simp [sSup_image]
  · refine ⟨(fun b => {b}ᶜ) '' xᶜ, image_subset_range _ _, ?_⟩
    ext b
    simp only [sInf_image, iInf_eq_iInter, mem_iInter, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => by_contra fun hb => h b hb rfl, fun h c hc hbc => hc (hbc ▸ h)⟩

/-- A complete lattice is the concept lattice of its own order. -/
example (L : Type) [CompleteLattice L] : Nonempty (L ≃o Concept L L (· ≤ ·)) :=
  nonempty_conceptIso_iff.mpr ⟨id, id, fun x => ⟨{x}, by simp, by simp⟩,
    fun x => ⟨{x}, by simp, by simp⟩, fun _ _ => Iff.rfl⟩

/-! ### Armstrong's rules -/

/-- A derivation with the rules: from `0 → 1` and `1, 2 → 3` infer `0, 2 → 3`. -/
example : Derives {⟨{0}, {1}⟩, ⟨{1, 2}, {3}⟩} (⟨{0, 2}, {3}⟩ : Implication (Fin 4)) :=
  Derives.pseudotrans (A := {0}) (B := {1}) (C := {2}) (.ax (.inl rfl)) (.ax (.inr rfl))

/-- The same by the closure algorithm, and an implication that cannot be derived. -/
example : let L : List (Implication (Fin 4)) := [⟨{1, 2}, {3}⟩, ⟨{0}, {1}⟩]
    Derives {j | j ∈ L} ⟨{0, 2}, {3}⟩ ∧ ¬ Derives {j | j ∈ L} ⟨{0}, {3}⟩ := by
  decide +kernel

/-! ### Functional dependencies -/

/-- Four addresses with street (0), city (1) and postcode (2). -/
def addresses : Fin 4 → Fin 3 → ℕ := ![![1, 1, 10], ![1, 2, 20], ![2, 1, 10], ![3, 1, 11]]

/-- The postcode determines the city. Neither the city nor the street determines the postcode, but
both together do. -/
example : Satisfies addresses ⟨{2}, {1}⟩ ∧ ¬ Satisfies addresses ⟨{1}, {2}⟩ ∧
    ¬ Satisfies addresses ⟨{0}, {2}⟩ ∧ Satisfies addresses ⟨{0, 1}, {2}⟩ := by
  decide +kernel

end FormalConceptAnalysisTest

/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FormalConceptAnalysis
import Mathlib.Data.Fin.VecNotation

/-! Sanity checks: every central definition has an instance and a non-instance, the hypotheses of
the main theorems can be met, and those that look superfluous are not. -/

namespace FormalConceptAnalysisTest

open FormalConceptAnalysis Order Set

/-! ### Implications and models -/

example : Respects ({0, 1} : Set ℕ) ⟨{0}, {1}⟩ := by simp [Respects]
example : ¬ Respects ({0} : Set ℕ) ⟨{0}, {1}⟩ := by simp [Respects]
example : Respects (∅ : Set ℕ) ⟨{0}, {1}⟩ := by simp [Respects]
example : Models {⟨{0}, {1}⟩, ⟨{1}, {2}⟩} ({1, 2} : Set ℕ) := by simp [Models, Respects]
example : ¬ Models {⟨{0}, {1}⟩, ⟨{1}, {2}⟩} ({0, 1} : Set ℕ) := by simp [Models, Respects]

/-- An implication with an empty premise says that all objects have the conclusion. -/
example {α β : Type} (r : α → β → Prop) (b : β) : Holds r ⟨∅, {b}⟩ ↔ ∀ a, r a b := by
  simp [Holds, Respects]

/-- In a context without objects every implication holds. -/
example {β : Type} (r : Empty → β → Prop) (i : Implication β) : Holds r i := fun a => a.elim

/-- Not every implication can be derived, even from an infinite set. -/
example : ¬ Derives {i | i.conclusion ⊆ {0}} (⟨∅, {1}⟩ : Implication ℕ) := fun h => by
  have := h.follows {0} (fun i hi _ => by
    rw [← Finset.coe_singleton, Finset.coe_subset]; exact hi) (by simp)
  simp at this

/-- Each rule is needed. Without augmentation, for example, only these implications come from
`0 → 1`: those with conclusion inside the premise, and those from a superset of `{0}` to a subset of
`{1}`. In particular `0 → 0, 1` is missing. -/
example : ∃ D : Implication ℕ → Prop, D ⟨{0}, {1}⟩ ∧ (∀ A B, B ⊆ A → D ⟨A, B⟩) ∧
    (∀ A B C, D ⟨A, B⟩ → D ⟨B, C⟩ → D ⟨A, C⟩) ∧ ¬ D ⟨{0}, {0, 1}⟩ := by
  refine ⟨fun i => i.conclusion ⊆ i.premise ∨ (0 ∈ i.premise ∧ i.conclusion ⊆ {1}),
    .inr ⟨by simp, by simp⟩, fun _ _ h => .inl h, ?_, by decide⟩
  rintro A B C (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
  · exact .inl (k.trans h)
  · exact .inr ⟨h k, k'⟩
  · exact .inr ⟨h, k.trans h'⟩
  · simpa using h' k

/-! ### Intents and models of the theory -/

/-- The context with objects `n : ℕ`, where `n` has the attributes below `n`, and with one more
attribute that no object has. -/
def segments : ℕ → Option ℕ → Prop
  | n, some m => m < n
  | _, none => False

/-- `isIntent_iff_models` needs finitely many attributes. The set of all numbers respects every
implication of `segments`, but no object has all of them, so its closure is everything. -/
example : Models (theoryOf segments) {b | b ≠ none} ∧ ¬ IsIntent segments {b | b ≠ none} := by
  constructor
  · intro i hi hA b hb hb'
    subst hb'
    -- An object with all attributes in the premise exists, and it lacks `none`.
    refine hi ((i.premise.sup fun b => b.getD 0) + 1) (fun b hb => ?_) hb
    cases b with
    | none => exact absurd rfl (hA hb)
    | some m => exact Nat.lt_succ_of_le (Finset.le_sup (f := fun b : Option ℕ => b.getD 0) hb)
  · intro h
    have : (none : Option ℕ) ∈ {b : Option ℕ | b ≠ none} := by
      rw [← h.eq]
      intro n hn
      exact absurd (hn (show (some n : Option ℕ) ≠ none by simp)) (lt_irrefl n)
    exact this rfl

/-! ### Pseudo-closed sets and the base -/

/-- The closure operator of the implications `0 → 1` and `1 → 2` on three attributes. -/
def chain : ClosureOperator (Finset (Fin 3)) := implicationClosure [⟨{0}, {1}⟩, ⟨{1}, {2}⟩]

example : chain {0} = Finset.univ ∧ chain {1} = {1, 2} ∧ chain {2} = {2} := by decide +kernel

/-- `{0, 2}` is not closed, but it does not contain the closure of `{0}`. -/
example : IsPseudoClosed chain {0} ∧ IsPseudoClosed chain {1} ∧ ¬ IsPseudoClosed chain {2} ∧
    ¬ IsPseudoClosed chain {0, 2} := by decide +kernel

/-- The given implications describe `chain`, so the hypothesis of the minimality theorem can be
met. One implication alone does not. -/
example : Axiomatizes chain ({⟨{0}, {1}⟩, ⟨{1}, {2}⟩} : Set (Implication (Fin 3))) ∧
    ¬ Axiomatizes chain ({⟨{0}, {1}⟩} : Set (Implication (Fin 3))) := by
  constructor
  · intro i
    rw [show ({⟨{0}, {1}⟩, ⟨{1}, {2}⟩} : Set (Implication (Fin 3))) =
      {j | j ∈ [⟨{0}, {1}⟩, ⟨{1}, {2}⟩]} by ext; simp]
    exact derives_iff_subset_closeUnder
  · intro h
    have h' := (h ⟨{1}, {2}⟩).mpr (by decide +kernel)
    simpa [Respects] using h'.follows {1} (by simp [Models, Respects])

/-- A base that is not the smallest possible: three implications where two are enough. -/
example : (stemBaseFinset chain).card = 2 ∧
    Axiomatizes chain ({j | j ∈ [⟨{0}, {1}⟩, ⟨{1}, {2}⟩, ⟨{0}, {2}⟩]} : Set _) := by
  refine ⟨by decide +kernel, fun i => ?_⟩
  rw [derives_iff_subset_closeUnder]
  have h : ∀ A : Finset (Fin 3),
      closeUnder [⟨{0}, {1}⟩, ⟨{1}, {2}⟩, ⟨{0}, {2}⟩] A = chain A := by decide +kernel
  rw [h]

/-- The closure operator that has only closed sets has no pseudo-closed sets, and its base is
empty. -/
example (P : Finset ℕ) : ¬ IsPseudoClosed (ClosureOperator.id (Finset ℕ)) P := fun h =>
  h.not_isClosed (by rw [ClosureOperator.isClosed_iff]; rfl)

/-- For infinitely many attributes the base can be infinite. Here `c A` adds `2n + 1` for each
`2n` in `A`, and every `{2n}` is pseudo-closed. -/
example : ∃ c : ClosureOperator (Finset ℕ), (stemBase c).Infinite := by
  let f : Finset ℕ → Finset ℕ := fun A => A ∪ (A.filter (· % 2 = 0)).image (· + 1)
  have hf : ∀ A x, x ∈ f A ↔ x ∈ A ∨ ∃ y ∈ A, y % 2 = 0 ∧ y + 1 = x := by
    simp [f, and_assoc]
  let c : ClosureOperator (Finset ℕ) := .mk' f
    (fun A B h x hx => by rw [hf] at hx ⊢; grind)
    (fun A x hx => by rw [hf]; exact .inl hx)
    (fun A x hx => by simp only [hf] at hx ⊢; grind)
  refine ⟨c, ?_⟩
  have hinj : Function.Injective fun n : ℕ => (⟨{2 * n}, c {2 * n}⟩ : Implication ℕ) := by
    intro m n h
    simpa using congrArg Implication.premise h
  refine (infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨{2 * n}, isPseudoClosed_iff.mpr ⟨fun h => ?_, fun Q hQ hQ' => ?_⟩, rfl⟩
  · have h' : 2 * n + 1 ∈ c {2 * n} := (hf _ _).mpr (.inr ⟨2 * n, by simp, by simp, rfl⟩)
    rw [show c {2 * n} = {2 * n} from (c.isClosed_iff).mp h] at h'
    simp at h'
  · have : Q = ∅ := by
      rcases Finset.subset_singleton_iff.mp hQ.subset with h | h
      · exact h
      · exact absurd h (Finset.ssubset_iff_subset_ne.mp hQ).2
    subst this
    exact absurd ((c.isClosed_iff).mpr rfl) hQ'.not_isClosed

/-! ### The lectic order -/

/-- The least attribute counts most, so `{2} < {1} < {1, 2} < {0}`. -/
example : LecticLT ({2} : Finset (Fin 3)) {1} ∧ LecticLT ({1} : Finset (Fin 3)) {1, 2} ∧
    LecticLT ({1, 2} : Finset (Fin 3)) {0} ∧ ¬ LecticLT ({0} : Finset (Fin 3)) {1, 2} := by
  decide +kernel

/-- One step of the algorithm for `chain`, and its end. -/
example : nextClosure chain {2} = some {1, 2} ∧ nextClosure chain Finset.univ = none ∧
    closedSets chain = [∅, {2}, {1, 2}, Finset.univ] := by decide +kernel

/-- The step also works from a set that is not closed. -/
example : nextClosure chain {0, 2} = some Finset.univ := by decide +kernel

/-! ### Dense sets -/

example : SupDense (univ : Set (Set ℕ)) := fun x => ⟨{x}, subset_univ _, by simp⟩

/-- The singletons are not infimum-dense in the power set of a set with three elements. -/
example : ¬ InfDense (range fun n : Fin 3 => ({n} : Set (Fin 3))) := fun h => by
  obtain ⟨T, hT, he⟩ := h {0, 1}
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by rw [← he]; simp
    simp at this
  · obtain ⟨n, rfl⟩ := hT hs
    have hsub : ({0, 1} : Set (Fin 3)) ⊆ {n} := he ▸ sInf_le hs
    have h₀ : (0 : Fin 3) = n := hsub (by simp)
    have h₁ : (1 : Fin 3) = n := hsub (by simp)
    exact absurd (h₀.trans h₁.symm) (by decide)

/-- Not every complete lattice belongs to a given context: a context without objects has only one
concept. -/
example : ¬ Nonempty (Prop ≃o Concept Empty ℕ fun _ _ => True) := by
  rintro ⟨e⟩
  have h : Subsingleton (Concept Empty ℕ fun _ _ => True) :=
    ⟨fun c d => Concept.ext (Subsingleton.elim _ _)⟩
  exact absurd (e.injective (Subsingleton.elim (e True) (e False))) (by simp)

/-! ### Tables -/

/-- An implication of the scale carries over. The derived context can satisfy more, if a value does
not occur in the table. -/
example : let t : Unit → Unit → Fin 3 := fun _ _ => 0
    Holds (derived t fun _ => nominalScale (Fin 3)) (.scaled () ⟨{1}, {2}⟩) ∧
      ¬ Holds (nominalScale (Fin 3)) ⟨{1}, {2}⟩ := by
  refine ⟨holds_derived_iff.mpr fun _ => ?_, fun h => ?_⟩
  · simp [Respects, nominalScale]
  · simpa [Respects, nominalScale] using h 1

/-- A table with one row satisfies every functional dependency. -/
example (t : Unit → ℕ → ℕ) (i : Implication ℕ) : Satisfies t i := fun _ _ _ _ _ => rfl

/-- Two rows of a table and what they agree on: the first and the last column. -/
example : let t : Fin 2 → Fin 3 → ℕ := ![![1, 2, 3], ![1, 5, 3]]
    (∀ m, agreement t (0, 1) m ↔ m ≠ 1) ∧ ∀ m, agreement t (0, 0) m := by
  simp only [agreement]
  decide

/-! ### The context of the models -/

/-- The implication `0 → 1` has the models `∅`, `{1}` and `{0, 1}`. They are the intents of the
context of its models, and `{0}` is not one. -/
example : let r := modelContext {(⟨{0}, {1}⟩ : Implication (Fin 2))}
    IsIntent r ∅ ∧ IsIntent r {1} ∧ IsIntent r {0, 1} ∧ ¬ IsIntent r {0} := by
  intro r
  simp only [r, isIntent_modelContext]
  simp [Models, Respects]

/-- In this context `0 → 1` holds, and `1 → 0` does not: the model `{1}` is an object with the
attribute 1 and without the attribute 0. -/
example : let r := modelContext {(⟨{0}, {1}⟩ : Implication (Fin 2))}
    Holds r ⟨{0}, {1}⟩ ∧ ¬ Holds r ⟨{1}, {0}⟩ := by
  refine ⟨fun T => T.2 _ rfl, fun h => ?_⟩
  simpa [Respects, modelContext] using h ⟨{1}, by simp [Models, Respects]⟩

/-- With `0 → 1` and `1 → 2` everything can be derived from 0, and 1 and 2 can be derived
from 1. -/
example : let L : Set (Implication (Fin 3)) := {j | j ∈ [⟨{0}, {1}⟩, ⟨{1}, {2}⟩]}
    derivable L {0} = univ ∧ derivable L {1} = {1, 2} ∧ derivable L ∅ = ∅ := by
  intro L
  have h (A : Finset (Fin 3)) : derivable L A = closeUnder [⟨{0}, {1}⟩, ⟨{1}, {2}⟩] A := by
    ext b
    change Derives L ⟨A, {b}⟩ ↔ _
    simpa using derives_iff_subset_closeUnder (i := ⟨A, {b}⟩)
  simp only [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [show closeUnder [⟨{0}, {1}⟩, ⟨{1}, {2}⟩] {0} = (Finset.univ : Finset (Fin 3)) by decide]
    simp
  · rw [show closeUnder [⟨{0}, {1}⟩, ⟨{1}, {2}⟩] {1} = ({1, 2} : Finset (Fin 3)) by decide]
    simp
  · rw [show closeUnder [⟨{0}, {1}⟩, ⟨{1}, {2}⟩] ∅ = (∅ : Finset (Fin 3)) by decide]
    simp

/-! ### The isomorphism of the basic theorem -/

section

variable {α : Type}

theorem singles_dense : SupDense (range fun a : α => ({a} : Set α)) := fun x =>
  ⟨(fun a => {a}) '' x, image_subset_range _ _, by simp [sSup_image]⟩

theorem others_dense : InfDense (range fun b : α => ({b}ᶜ : Set α)) := fun x =>
  ⟨(fun b => {b}ᶜ) '' xᶜ, image_subset_range _ _, by
    ext b
    simp only [sInf_image, iInf_eq_iInter, mem_iInter, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => by_contra fun hb => h b hb rfl, fun h c hc hbc => hc (hbc ▸ h)⟩⟩

theorem ne_iff (a b : α) : a ≠ b ↔ ({a} : Set α) ≤ {b}ᶜ := by
  simpa using not_congr eq_comm

/-- For the context `≠` the concept of a set consists of its members as objects and its non-members
as attributes. -/
example (x : Set α) : (conceptOf singles_dense others_dense ne_iff x).extent = x ∧
    (conceptOf singles_dense others_dense ne_iff x).intent = xᶜ := by
  constructor <;> ext a <;> simp [conceptOf, subset_compl_singleton_iff]

/-- The isomorphism leads from a set with one member to the concept of this object, and back. -/
example (a : α) : let e := conceptIso singles_dense others_dense (ne_iff (α := α))
    e {a} = Concept.ofObject (· ≠ ·) a ∧ e.symm (Concept.ofObject (· ≠ ·) a) = {a} := by
  intro e
  have h : e {a} = Concept.ofObject (· ≠ ·) a := by
    refine Concept.ext' ?_
    ext b
    simpa [e, intent_conceptIso] using not_congr eq_comm
  exact ⟨h, by rw [← h, e.symm_apply_apply]⟩

end

end FormalConceptAnalysisTest

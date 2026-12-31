/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalConceptAnalysis.Base
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

/-!
# Ganter's next closure algorithm

For a finite, linearly ordered set of attributes, the lectic order compares two sets by the least
attribute in which they differ: the set that contains it is the larger one. The next closure
algorithm finds, for a given set, the next closed set in this order. Starting from the least closed
set, it lists all closed sets, each once, without storing the list.

* `LecticLT`: the lectic order, a strict linear order that extends proper inclusion.
* `nextClosure_eq_some_iff`: `nextClosure c A` is the least closed set that is greater than `A`.
* `nextClosure_eq_none_iff`: there is none iff the algorithm stops.
* `mem_closedSets`: the algorithm lists exactly the closed sets.
* `pairwise_closedSets`: the list is strictly increasing, so nothing is listed twice.
* `mem_intents`: for a context, the algorithm lists the intents.

## References

* B. Ganter, *Two basic algorithms in concept analysis*, in: Formal Concept Analysis, ICFCA 2010,
  Lecture Notes in Computer Science 5986 (2010)
* B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*, Springer (1999)
-/

@[expose] public section

namespace FormalConceptAnalysis

open Order

universe u v

variable {α : Type u} {β : Type v} [LinearOrder β] {A B C : Finset β} {i : β}

/-- `LecticAt i A B`: the least element in which `A` and `B` differ is `i`, and `i` is in `B`. -/
def LecticAt (i : β) (A B : Finset β) : Prop :=
  i ∉ A ∧ i ∈ B ∧ ∀ j < i, j ∈ A ↔ j ∈ B

/-- The lectic order: `A` is less than `B` if the least element in which they differ is in `B`. -/
def LecticLT (A B : Finset β) : Prop :=
  ∃ i, LecticAt i A B

/-- The lectic order is irreflexive. -/
theorem lecticLT_irrefl (A : Finset β) : ¬ LecticLT A A := fun ⟨_, h₁, h₂, _⟩ => h₁ h₂

/-- The lectic order is transitive. -/
theorem LecticLT.trans (h₁ : LecticLT A B) (h₂ : LecticLT B C) : LecticLT A C := by
  obtain ⟨i, hi, hi', hi''⟩ := h₁
  obtain ⟨k, hk, hk', hk''⟩ := h₂
  rcases lt_trichotomy i k with h | rfl | h
  · exact ⟨i, hi, (hk'' i h).mp hi', fun j hj => (hi'' j hj).trans (hk'' j (hj.trans h))⟩
  · exact absurd hi' hk
  · exact ⟨k, fun hA => hk ((hi'' k h).mp hA), hk',
      fun j hj => (hi'' j (hj.trans h)).trans (hk'' j hj)⟩

/-- Two sets are equal or comparable in the lectic order. -/
theorem lecticLT_trichotomy (A B : Finset β) : LecticLT A B ∨ A = B ∨ LecticLT B A := by
  by_cases h : A = B
  · exact .inr (.inl h)
  have hne : ((A \ B) ∪ (B \ A)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h'
    rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h'
    exact h (h'.1.antisymm h'.2)
  set i := ((A \ B) ∪ (B \ A)).min' hne with hi
  have hmin : ∀ j < i, (j ∈ A ↔ j ∈ B) := by
    intro j hj
    by_contra hne'
    refine absurd (Finset.min'_le _ j ?_) (not_le.mpr hj)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hmem := Finset.min'_mem _ hne
  rw [← hi, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hmem
  rcases hmem with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inr (.inr ⟨i, h₂, h₁, fun j hj => (hmin j hj).symm⟩)
  · exact .inl ⟨i, h₂, h₁, hmin⟩

/-- The lectic order is asymmetric. -/
theorem LecticLT.asymm (h : LecticLT A B) : ¬ LecticLT B A := fun h' =>
  lecticLT_irrefl A (h.trans h')

/-- The lectic order extends proper inclusion. -/
theorem lecticLT_of_ssubset (h : A ⊂ B) : LecticLT A B := by
  rcases lecticLT_trichotomy A B with h' | rfl | ⟨i, hi, hi', -⟩
  · exact h'
  · exact absurd rfl (Finset.ssubset_iff_subset_ne.mp h).2
  · exact absurd (h.subset hi') hi

/-- The lectic order is Mathlib's colexicographic order for the reversed order of attributes. -/
theorem lecticLT_iff_toColex_lt :
    LecticLT A B ↔
      toColex (A.map OrderDual.toDual.toEmbedding) <
      toColex (B.map OrderDual.toDual.toEmbedding) := by
  rw [Finset.Colex.lt_iff_exists_filter_lt]
  simp only [LecticLT, LecticAt, Finset.ext_iff, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_map_equiv, OrderDual.exists, OrderDual.forall, OrderDual.toDual_lt_toDual]
  refine exists_congr fun i => ?_
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₂, h₁⟩, fun j => and_congr_left (h₃ j)⟩
  · rintro ⟨⟨h₂, h₁⟩, h₃⟩
    exact ⟨h₁, h₂, fun j hj => by simpa [hj] using h₃ j⟩

instance [Fintype β] : DecidableRel (LecticAt (β := β) i) := fun A B =>
  inferInstanceAs (Decidable (i ∉ A ∧ i ∈ B ∧ ∀ j < i, j ∈ A ↔ j ∈ B))

instance [Fintype β] : DecidableRel (LecticLT (β := β)) := fun A B =>
  inferInstanceAs (Decidable (∃ i, LecticAt i A B))

/-! ### One step -/

variable (c : ClosureOperator (Finset β))

/-- Ganter's `A ⊕ i`: the closure of the elements of `A` below `i` together with `i`. -/
def addClosure (A : Finset β) (i : β) : Finset β :=
  c (insert i (A.filter (· < i)))

variable {c}

theorem isClosed_addClosure : c.IsClosed (addClosure c A i) :=
  c.isClosed_closure _

/-- If `B` is closed and first differs from `A` at `i`, then it contains `A ⊕ i`. -/
theorem LecticAt.addClosure_subset (hB : c.IsClosed B) (h : LecticAt i A B) :
    addClosure c A i ⊆ B := by
  refine hB.closure_le_iff.mpr (Finset.insert_subset h.2.1 fun j hj => ?_)
  rw [Finset.mem_filter] at hj
  exact (h.2.2 j hj.2).mp hj.1

/-- `A ⊕ i` first differs from `A` at `i` if this holds for any closed set. -/
theorem LecticAt.addClosure (hB : c.IsClosed B) (h : LecticAt i A B) :
    LecticAt i A (addClosure c A i) := by
  have hsub : insert i (A.filter (· < i)) ⊆ FormalConceptAnalysis.addClosure c A i :=
    c.le_closure _
  refine ⟨h.1, hsub (Finset.mem_insert_self _ _), fun j hj => ⟨fun hA => ?_, fun hj' => ?_⟩⟩
  · exact hsub (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA, hj⟩))
  · exact (h.2.2 j hj).mpr (h.addClosure_subset hB hj')

variable [Fintype β]

variable (c) in
/-- The attributes `i` for which `A ⊕ i` first differs from `A` at `i`. -/
def candidates (A : Finset β) : Finset β :=
  Finset.univ.filter fun i => LecticAt i A (addClosure c A i)

variable (c) in
/-- The next closed set after `A` in the lectic order: `A ⊕ i` for the greatest candidate `i`. -/
def nextClosure (A : Finset β) : Option (Finset β) :=
  (candidates c A).max.map (addClosure c A)

theorem mem_candidates_of_lecticAt (hB : c.IsClosed B) (h : LecticAt i A B) :
    i ∈ candidates c A :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.addClosure hB⟩

/-- The algorithm stops iff no closed set is greater than `A`. -/
theorem nextClosure_eq_none_iff :
    nextClosure c A = none ↔ ∀ B, c.IsClosed B → ¬ LecticLT A B := by
  have h : nextClosure c A = none ↔ candidates c A = ∅ := by
    rw [← Finset.max_eq_bot]
    exact Option.map_eq_none_iff
  rw [h]
  refine ⟨fun h B hB ⟨i, hi⟩ => ?_, fun h => Finset.eq_empty_of_forall_notMem fun i hi => ?_⟩
  · exact Finset.notMem_empty i (h ▸ mem_candidates_of_lecticAt hB hi)
  · exact h _ isClosed_addClosure ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- What the algorithm returns is closed, greater than `A`, and least with this property. -/
theorem nextClosure_spec (h : nextClosure c A = some C) :
    c.IsClosed C ∧ LecticLT A C ∧
      ∀ B, c.IsClosed B → LecticLT A B → B = C ∨ LecticLT C B := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have hi' : LecticAt i A (addClosure c A i) := (Finset.mem_filter.mp (Finset.mem_of_max hi)).2
  refine ⟨isClosed_addClosure, ⟨i, hi'⟩, fun B hB ⟨k, hk⟩ => ?_⟩
  rcases (Finset.le_max_of_eq (mem_candidates_of_lecticAt hB hk) hi).lt_or_eq with hki | rfl
  · -- `B` first differs from `A` before `i`, where `A ⊕ i` still agrees with `A`.
    exact .inr ⟨k, fun h' => hk.1 ((hi'.2.2 k hki).mpr h'), hk.2.1, fun j hj =>
      (hi'.2.2 j (hj.trans hki)).symm.trans (hk.2.2 j hj)⟩
  · by_cases he : B = addClosure c A k
    · exact .inl he
    · exact .inr (lecticLT_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hk.addClosure_subset hB, Ne.symm he⟩))

/-- **Correctness of one step**: `nextClosure c A` is the least closed set that is greater than `A`
in the lectic order. -/
theorem nextClosure_eq_some_iff :
    nextClosure c A = some C ↔ c.IsClosed C ∧ LecticLT A C ∧
      ∀ B, c.IsClosed B → LecticLT A B → B = C ∨ LecticLT C B := by
  refine ⟨nextClosure_spec, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  cases h : nextClosure c A with
  | none => exact absurd h₂ (nextClosure_eq_none_iff.mp h C h₁)
  | some D =>
    obtain ⟨h₁', h₂', h₃'⟩ := nextClosure_spec h
    rcases h₃ D h₁' h₂' with rfl | hlt
    · rfl
    · rcases h₃' C h₁ h₂ with rfl | hlt'
      · rfl
      · exact absurd hlt' hlt.asymm

/-! ### The whole list -/

variable (c) in
/-- The closed set `A` and those that follow it, at most `n + 1` sets in all. -/
def closedSetsFrom : ℕ → Finset β → List (Finset β)
  | 0, A => [A]
  | n + 1, A => A :: match nextClosure c A with
    | none => []
    | some B => closedSetsFrom n B

variable (c) in
/-- All closed sets in the lectic order, listed by the next closure algorithm. The bound on the
number of steps is the number of subsets. -/
def closedSets : List (Finset β) :=
  closedSetsFrom c (2 ^ Fintype.card β) (c ∅)

theorem le_of_mem_closedSetsFrom {n : ℕ} (h : B ∈ closedSetsFrom c n A) :
    B = A ∨ LecticLT A B := by
  induction n generalizing A with
  | zero => exact .inl (List.mem_singleton.mp h)
  | succ n ih =>
    rw [closedSetsFrom] at h
    rcases List.mem_cons.mp h with h | h
    · exact .inl h
    · cases hn : nextClosure c A with
      | none => rw [hn] at h; simp at h
      | some C =>
        rw [hn] at h
        have hC := (nextClosure_spec hn).2.1
        rcases ih h with rfl | hB
        · exact .inr hC
        · exact .inr (hC.trans hB)

theorem isClosed_of_mem_closedSetsFrom {n : ℕ} (hA : c.IsClosed A)
    (h : B ∈ closedSetsFrom c n A) : c.IsClosed B := by
  induction n generalizing A with
  | zero => exact List.mem_singleton.mp h ▸ hA
  | succ n ih =>
    rw [closedSetsFrom] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact hA
    · cases hn : nextClosure c A with
      | none => rw [hn] at h; simp at h
      | some C =>
        rw [hn] at h
        exact ih (nextClosure_spec hn).1 h

theorem pairwise_closedSetsFrom (n : ℕ) (A : Finset β) :
    (closedSetsFrom c n A).Pairwise LecticLT := by
  induction n generalizing A with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih =>
    rw [closedSetsFrom]
    cases hn : nextClosure c A with
    | none => exact List.pairwise_singleton _ _
    | some C =>
      refine List.pairwise_cons.mpr ⟨fun B hB => ?_, ih C⟩
      have hC := (nextClosure_spec hn).2.1
      rcases le_of_mem_closedSetsFrom hB with rfl | hB
      · exact hC
      · exact hC.trans hB

/-- With enough steps, every closed set that is at least `A` is listed. -/
theorem mem_closedSetsFrom {n : ℕ} (hn : (Finset.univ.filter fun B => LecticLT A B).card ≤ n)
    (hB : c.IsClosed B) (hAB : B = A ∨ LecticLT A B) : B ∈ closedSetsFrom c n A := by
  induction n generalizing A with
  | zero =>
    rcases hAB with rfl | h
    · exact List.mem_singleton_self _
    · rw [Nat.le_zero, Finset.card_eq_zero] at hn
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ B, h⟩) (hn ▸ Finset.notMem_empty B)
  | succ n ih =>
    rw [closedSetsFrom]
    rcases hAB with rfl | h
    · exact List.mem_cons_self
    · cases hC : nextClosure c A with
      | none => exact absurd h (nextClosure_eq_none_iff.mp hC B hB)
      | some C =>
        obtain ⟨-, h₂, h₃⟩ := nextClosure_spec hC
        refine List.mem_cons_of_mem _ (ih (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hn)) (h₃ B hB h))
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun D hD => ?_, fun he => ?_⟩)
        · rw [Finset.mem_filter] at hD ⊢
          exact ⟨hD.1, h₂.trans hD.2⟩
        · have : C ∈ Finset.univ.filter fun B => LecticLT A B := by simp [h₂]
          rw [← he, Finset.mem_filter] at this
          exact lecticLT_irrefl C this.2

/-- **Correctness of the next closure algorithm**: it lists exactly the closed sets. -/
@[simp]
theorem mem_closedSets : A ∈ closedSets c ↔ c.IsClosed A := by
  refine ⟨isClosed_of_mem_closedSetsFrom (c.isClosed_closure _), fun h => ?_⟩
  refine mem_closedSetsFrom ?_ h ?_
  · exact (Finset.card_le_univ _).trans (Fintype.card_finset).le
  · have hsub : c ∅ ⊆ A := h.closure_le_iff.mpr (Finset.empty_subset A)
    by_cases he : A = c ∅
    · exact .inl he
    · exact .inr (lecticLT_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm he⟩))

/-- The list is strictly increasing in the lectic order. -/
theorem pairwise_closedSets : (closedSets c).Pairwise LecticLT :=
  pairwise_closedSetsFrom _ _

/-- The algorithm lists no set twice. -/
theorem nodup_closedSets : (closedSets c).Nodup :=
  pairwise_closedSets.imp (S := (· ≠ ·)) fun h he => lecticLT_irrefl _ (he ▸ h)

/-! ### Contexts -/

section

variable (r : α → β → Prop) [Fintype α] [DecidableRel r]

/-- All intents of a finite context in the lectic order. -/
def intents : List (Finset β) :=
  closedSets (attributeClosure r)

/-- The algorithm lists exactly the intents of the context. -/
@[simp]
theorem mem_intents {r : α → β → Prop} [DecidableRel r] :
    A ∈ intents r ↔ IsIntent r (A : Set β) := by
  rw [intents, mem_closedSets, isClosed_attributeClosure]

/-- A finite context has as many concepts as the algorithm lists intents. -/
theorem card_concept : Nat.card (Concept α β r) = (intents r).length := by
  have hnodup : (intents r).Nodup := nodup_closedSets
  rw [← List.toFinset_card_of_nodup hnodup, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun d => ⟨d.intent.toFinite.toFinset, ?_⟩)
    ⟨fun d e h => ?_, fun A => ?_⟩)
  · exact List.mem_toFinset.mpr (mem_intents.mpr (by simp))
  · exact Concept.ext' (by simpa using congrArg Subtype.val h)
  · refine ⟨.ofIsIntent r A.1 (mem_intents.mp (List.mem_toFinset.mp A.2)), Subtype.ext ?_⟩
    simp

end

end FormalConceptAnalysis

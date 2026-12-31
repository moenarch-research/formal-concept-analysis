/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Concept

/-!
# Attribute implications and Armstrong's rules

An implication `A → B` between finite sets of attributes holds in a context if every object that has
all attributes in `A` has all attributes in `B`. This file relates three readings of "`i` follows
from `L`": derivability by Armstrong's rules, truth in all sets of attributes that respect `L`, and
truth in all contexts in which `L` holds.

* `holds_iff`: `A → B` holds in a context iff `B` is contained in the closure of `A`.
* `derives_iff_follows`: Armstrong's rules are sound and complete.
* `derives_iff_forall_context`: the same with contexts instead of sets of attributes.
* `isIntent_iff_models`: for finitely many attributes, the intents are the sets that respect all
  implications of the context.
* `isIntent_modelContext`: every set of implications is the description of some context.
* `derives_iff_subset_closeUnder`: a closure algorithm that decides derivability from a list.

Premises and conclusions are finite, but the set of attributes and the set `L` may be infinite.

## References

* W. W. Armstrong, *Dependency structures of data base relationships*, in: Information Processing 74
  (1974)
* B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*, Springer (1999)
-/

@[expose] public section

namespace FormalConceptAnalysis

open Set Order

universe u v

/-- An implication between two finite sets of attributes. -/
@[ext]
structure Implication (β : Type v) where
  /-- The attributes on the left. -/
  premise : Finset β
  /-- The attributes on the right. -/
  conclusion : Finset β
  deriving DecidableEq

variable {α : Type u} {β : Type v}

/-- A set of attributes `T` respects `A → B` if `A ⊆ T` implies `B ⊆ T`. -/
def Respects (T : Set β) (i : Implication β) : Prop :=
  ↑i.premise ⊆ T → ↑i.conclusion ⊆ T

/-- `T` is a model of a set of implications if it respects each of them. -/
def Models (L : Set (Implication β)) (T : Set β) : Prop :=
  ∀ i ∈ L, Respects T i

/-- An implication holds in the context `r` if the attributes of each object respect it. -/
def Holds (r : α → β → Prop) (i : Implication β) : Prop :=
  ∀ a, Respects {b | r a b} i

/-- The implication `i` follows from `L` if every model of `L` respects `i`. -/
def Follows (L : Set (Implication β)) (i : Implication β) : Prop :=
  ∀ T, Models L T → Respects T i

/-- The set of all implications that hold in a context. -/
def theoryOf (r : α → β → Prop) : Set (Implication β) :=
  {i | Holds r i}

/-- An implication holds in a context iff its conclusion lies in the closure of its premise. -/
theorem holds_iff {r : α → β → Prop} {i : Implication β} :
    Holds r i ↔ ↑i.conclusion ⊆ intentClosure r ↑i.premise :=
  ⟨fun h _ hb a ha => h a (fun _ hc => ha hc) hb, fun h _ ha _ hb => h hb fun _ hc => ha hc⟩

/-- The same with extents: every object with all attributes in `A` has all attributes in `B`. -/
theorem holds_iff_lowerPolar {r : α → β → Prop} {i : Implication β} :
    Holds r i ↔ lowerPolar r ↑i.premise ⊆ lowerPolar r ↑i.conclusion := by
  rw [holds_iff, ← subset_upperPolar_iff_subset_lowerPolar]
  rfl

/-- Every intent respects the implications that hold in the context. -/
theorem models_theoryOf_of_isIntent {r : α → β → Prop} {T : Set β} (h : IsIntent r T) :
    Models (theoryOf r) T := fun _ hi hT _ hb =>
  h.upperPolar_lowerPolar_subset hT (holds_iff.mp hi hb)

/-- For finitely many attributes, a set of attributes is an intent iff it respects every implication
that holds in the context. -/
theorem isIntent_iff_models [Finite β] {r : α → β → Prop} {T : Set β} :
    IsIntent r T ↔ Models (theoryOf r) T := by
  refine ⟨models_theoryOf_of_isIntent, fun h => isIntent_iff.mpr ?_⟩
  refine subset_antisymm ?_ (subset_upperPolar_lowerPolar r T)
  have hT := T.toFinite
  have hC := (upperPolar r (lowerPolar r T)).toFinite
  have key := h ⟨hT.toFinset, hC.toFinset⟩ (holds_iff.mpr (by simp))
  simpa [Respects] using key

/-! ### Every theory describes a context -/

/-- The context whose objects are the models of `L`, each with its own elements as attributes. -/
def modelContext (L : Set (Implication β)) : {T // Models L T} → β → Prop :=
  fun T b => b ∈ T.1

/-- The models of `L` are closed under arbitrary intersections. -/
theorem Models.sInter {L : Set (Implication β)} {S : Set (Set β)} (h : ∀ T ∈ S, Models L T) :
    Models L (⋂₀ S) := fun i hi hA => subset_sInter fun T hT =>
  h T hT i hi (hA.trans (sInter_subset_of_mem hT))

/-- The intents of `modelContext L` are exactly the models of `L`. -/
theorem isIntent_modelContext {L : Set (Implication β)} {T : Set β} :
    IsIntent (modelContext L) T ↔ Models L T := by
  constructor
  · rintro ⟨S, rfl⟩
    have h : upperPolar (modelContext L) S = ⋂₀ (Subtype.val '' S) := by
      ext b
      simp [mem_upperPolar_iff, modelContext]
    rw [h]
    refine Models.sInter ?_
    rintro _ ⟨T, -, rfl⟩
    exact T.2
  · intro h
    exact ⟨{⟨T, h⟩}, by ext b; simp [modelContext]⟩

/-- The implications of `modelContext L` are exactly those that follow from `L`. -/
theorem holds_modelContext {L : Set (Implication β)} {i : Implication β} :
    Holds (modelContext L) i ↔ Follows L i :=
  ⟨fun h T hT => h ⟨T, hT⟩, fun h T => h T.1 T.2⟩

/-! ### Armstrong's rules -/

variable [DecidableEq β]

/-- Derivability by Armstrong's rules, in the form that is usual today: reflexivity, augmentation
and transitivity. -/
inductive Derives (L : Set (Implication β)) : Implication β → Prop
  /-- The members of `L` are given. -/
  | ax {i : Implication β} : i ∈ L → Derives L i
  /-- Reflexivity: `A → B` for `B ⊆ A`. -/
  | refl {A B : Finset β} : B ⊆ A → Derives L ⟨A, B⟩
  /-- Augmentation: from `A → B` infer `A ∪ C → B ∪ C`. -/
  | augment {A B : Finset β} (C : Finset β) : Derives L ⟨A, B⟩ → Derives L ⟨A ∪ C, B ∪ C⟩
  /-- Transitivity: from `A → B` and `B → C` infer `A → C`. -/
  | trans {A B C : Finset β} : Derives L ⟨A, B⟩ → Derives L ⟨B, C⟩ → Derives L ⟨A, C⟩

namespace Derives

variable {L L' : Set (Implication β)} {A B C : Finset β}

/-- The union rule. -/
theorem union (h₁ : Derives L ⟨A, B⟩) (h₂ : Derives L ⟨A, C⟩) : Derives L ⟨A, B ∪ C⟩ := by
  have h₃ := h₁.augment A
  have h₄ := h₂.augment B
  rw [Finset.union_self] at h₃
  rw [Finset.union_comm A B, Finset.union_comm C B] at h₄
  exact h₃.trans h₄

/-- The decomposition rule. -/
theorem mono_right (h : Derives L ⟨A, B⟩) (hC : C ⊆ B) : Derives L ⟨A, C⟩ :=
  h.trans (.refl hC)

/-- The premise can be enlarged. -/
theorem mono_left (h : Derives L ⟨A, B⟩) (hC : A ⊆ C) : Derives L ⟨C, B⟩ :=
  (Derives.refl hC).trans h

/-- The pseudotransitivity rule. -/
theorem pseudotrans {D : Finset β} (h₁ : Derives L ⟨A, B⟩) (h₂ : Derives L ⟨B ∪ C, D⟩) :
    Derives L ⟨A ∪ C, D⟩ :=
  (h₁.augment C).trans h₂

/-- An implication can be derived one attribute at a time. -/
theorem of_forall_singleton (h : ∀ b ∈ B, Derives L ⟨A, {b}⟩) : Derives L ⟨A, B⟩ := by
  induction B using Finset.induction_on with
  | empty => exact .refl (Finset.empty_subset _)
  | insert b B _ ih =>
    rw [Finset.insert_eq]
    exact (h b (by simp)).union (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

/-- Derivability is transitive in the set of assumptions. -/
theorem of_forall {i : Implication β} (h : Derives L i) (hL : ∀ j ∈ L, Derives L' j) :
    Derives L' i := by
  induction h with
  | ax h => exact hL _ h
  | refl h => exact .refl h
  | augment C _ ih => exact ih.augment C
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Armstrong's rules are sound. -/
theorem follows {i : Implication β} (h : Derives L i) : Follows L i := by
  intro T hT
  induction h with
  | ax h => exact hT _ h
  | refl h => exact fun hA => (Finset.coe_subset.mpr h).trans hA
  | augment C _ ih =>
    intro hA
    rw [Finset.coe_union, union_subset_iff] at hA ⊢
    exact ⟨ih hA.1, hA.2⟩
  | trans _ _ ih₁ ih₂ => exact fun hA => ih₂ (ih₁ hA)

end Derives

/-- The attributes that can be derived from `A`. -/
def derivable (L : Set (Implication β)) (A : Finset β) : Set β :=
  {b | Derives L ⟨A, {b}⟩}

/-- The attributes that can be derived from `A` form a model. -/
theorem models_derivable (L : Set (Implication β)) (A : Finset β) :
    Models L (derivable L A) := fun i hi hA b hb => by
  have h : Derives L ⟨A, i.premise⟩ := .of_forall_singleton fun c hc => hA hc
  exact (h.trans (.ax hi)).mono_right (Finset.singleton_subset_iff.mpr hb)

/-- Everything in `A` can be derived from `A`. -/
theorem subset_derivable (L : Set (Implication β)) (A : Finset β) : ↑A ⊆ derivable L A :=
  fun _ hb => .refl (Finset.singleton_subset_iff.mpr hb)

/-- **Armstrong's rules are sound and complete**: `i` can be derived from `L` iff every set of
attributes that respects `L` respects `i`. -/
theorem derives_iff_follows {L : Set (Implication β)} {i : Implication β} :
    Derives L i ↔ Follows L i :=
  ⟨Derives.follows, fun h =>
    .of_forall_singleton fun _ hb => h _ (models_derivable L i.premise) (subset_derivable L _) hb⟩

/-- Armstrong's rules are sound for contexts. -/
theorem Derives.holds {L : Set (Implication β)} {i : Implication β} (h : Derives L i)
    {r : α → β → Prop} (hL : ∀ j ∈ L, Holds r j) : Holds r i :=
  fun a => h.follows _ fun j hj => hL j hj a

/-- Armstrong's rules are complete for contexts: `i` can be derived from `L` iff it holds in every
context in which `L` holds. Contexts with a single object are enough. -/
theorem derives_iff_forall_context {L : Set (Implication β)} {i : Implication β} :
    Derives L i ↔ ∀ r : Unit → β → Prop, (∀ j ∈ L, Holds r j) → Holds r i :=
  ⟨fun h _ hL => h.holds hL, fun h => derives_iff_follows.mpr fun T hT =>
    h (fun _ b => b ∈ T) (fun j hj _ => hT j hj) ()⟩

/-- The implications of a context are closed under Armstrong's rules. -/
theorem derives_theoryOf {r : α → β → Prop} {i : Implication β} :
    Derives (theoryOf r) i ↔ Holds r i :=
  ⟨fun h => h.holds fun _ hj => hj, fun h => .ax h⟩

/-! ### Computing closures -/

/-- Use one implication on a set of attributes. -/
def fire (A : Finset β) (i : Implication β) : Finset β :=
  if i.premise ⊆ A then A ∪ i.conclusion else A

/-- Use each implication of a list once, in the order of the list. -/
def closeStep (L : List (Implication β)) (A : Finset β) : Finset β :=
  L.foldl fire A

/-- The closure of `A` under a list of implications. As many rounds as there are implications are
enough. -/
def closeUnder (L : List (Implication β)) (A : Finset β) : Finset β :=
  (closeStep L)^[L.length] A

theorem subset_fire (A : Finset β) (i : Implication β) : A ⊆ fire A i := by
  unfold fire
  split
  · exact Finset.subset_union_left
  · exact subset_rfl

theorem subset_closeStep (L : List (Implication β)) (A : Finset β) : A ⊆ closeStep L A := by
  induction L generalizing A with
  | nil => exact subset_rfl
  | cons i L ih => exact (subset_fire A i).trans (ih _)

/-- After one round, the conclusion of each implication whose premise was there is there. -/
theorem conclusion_subset_closeStep {L : List (Implication β)} {A : Finset β} {i : Implication β}
    (hi : i ∈ L) (hA : i.premise ⊆ A) : i.conclusion ⊆ closeStep L A := by
  induction L generalizing A with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · refine subset_trans ?_ (subset_closeStep L _)
      rw [fire, ite_eq_left hA]
      exact Finset.subset_union_right
    · exact ih hi (hA.trans (subset_fire A j))

/-- One round adds nothing to a subset of a model that is not in the model. -/
theorem closeStep_subset {L : List (Implication β)} {A : Finset β} {T : Set β}
    (hT : Models {i | i ∈ L} T) (hA : ↑A ⊆ T) : ↑(closeStep L A) ⊆ T := by
  induction L generalizing A with
  | nil => exact hA
  | cons i L ih =>
    refine ih (fun j hj => hT j (List.mem_cons_of_mem _ hj)) ?_
    unfold fire
    split
    · rename_i h
      rw [Finset.coe_union]
      exact union_subset hA (hT i (by simp) ((Finset.coe_subset.mpr h).trans hA))
    · exact hA

/-- If a round changes nothing, the set is a model. -/
theorem models_of_closeStep_eq {L : List (Implication β)} {A : Finset β} (h : closeStep L A = A) :
    Models {i | i ∈ L} (A : Set β) := fun i hi hA => by
  have := conclusion_subset_closeStep hi (Finset.coe_subset.mp hA)
  rw [h] at this
  exact Finset.coe_subset.mpr this

/-- If a round changes the set, it brings in the whole conclusion of an implication for the first
time. -/
theorem exists_new_of_closeStep_ne {L : List (Implication β)} {A : Finset β}
    (h : closeStep L A ≠ A) : ∃ i ∈ L, ¬ i.conclusion ⊆ A ∧ i.conclusion ⊆ closeStep L A := by
  induction L with
  | nil => exact absurd rfl h
  | cons i L ih =>
    by_cases hf : fire A i = A
    · have hs : closeStep (i :: L) A = closeStep L A := congrArg (L.foldl fire) hf
      rw [hs] at h ⊢
      obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩
    · refine ⟨i, by simp, ?_⟩
      unfold fire at hf
      split at hf
      · rename_i hp
        exact ⟨fun hc => hf (Finset.union_eq_left.mpr hc),
          conclusion_subset_closeStep (by simp) hp⟩
      · exact absurd rfl hf

/-- The result of the closure algorithm is a model. -/
theorem models_closeUnder (L : List (Implication β)) (A : Finset β) :
    Models {i | i ∈ L} (closeUnder L A : Set β) := by
  refine models_of_closeStep_eq ?_
  -- After `n` rounds, a further round changes nothing or `n` implications have been used up.
  have key : ∀ n, closeStep L ((closeStep L)^[n] A) = (closeStep L)^[n] A ∨
      n ≤ (L.toFinset.filter fun i => i.conclusion ⊆ (closeStep L)^[n] A).card := by
    intro n
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set B := (closeStep L)^[n] A
      by_cases hB : closeStep L B = B
      · exact .inl (by rw [hB, hB])
      · refine .inr (Nat.succ_le_of_lt ((ih.resolve_left hB).trans_lt (Finset.card_lt_card ?_)))
        obtain ⟨i, hi, h₁, h₂⟩ := exists_new_of_closeStep_ne hB
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun he => h₁ ?_⟩
        · rw [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hj.2.trans (subset_closeStep L B)⟩
        · have : i ∈ L.toFinset.filter fun i => i.conclusion ⊆ closeStep L B := by simp [hi, h₂]
          rw [← he, Finset.mem_filter] at this
          exact this.2
  rcases key L.length with h | h
  · exact h
  · set B := (closeStep L)^[L.length] A
    by_contra hB
    obtain ⟨i, hi, h₁, -⟩ := exists_new_of_closeStep_ne hB
    have he := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      ((List.toFinset_card_le L).trans h)
    have : i ∈ L.toFinset := by simpa using hi
    rw [← he, Finset.mem_filter] at this
    exact h₁ this.2

/-- The algorithm only adds attributes. -/
theorem subset_closeUnder (L : List (Implication β)) (A : Finset β) : A ⊆ closeUnder L A := by
  unfold closeUnder
  generalize L.length = n
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_closeStep L _)

/-- `closeUnder L A` is the least model of `L` that contains `A`. -/
theorem closeUnder_subset {L : List (Implication β)} {A : Finset β} {T : Set β}
    (hT : Models {i | i ∈ L} T) (hA : ↑A ⊆ T) : ↑(closeUnder L A) ⊆ T := by
  unfold closeUnder
  generalize L.length = n
  induction n with
  | zero => exact hA
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact closeStep_subset hT ih

/-- The closure under a list of implications, as a closure operator. -/
def implicationClosure (L : List (Implication β)) : ClosureOperator (Finset β) :=
  .mk' (closeUnder L)
    (fun _ B hAB => Finset.coe_subset.mp <| closeUnder_subset (models_closeUnder L B)
      (Finset.coe_subset.mpr (hAB.trans (subset_closeUnder L B))))
    (subset_closeUnder L)
    fun A => Finset.coe_subset.mp <| closeUnder_subset (models_closeUnder L A) subset_rfl

@[simp]
theorem implicationClosure_apply (L : List (Implication β)) (A : Finset β) :
    implicationClosure L A = closeUnder L A :=
  rfl

/-- `A → B` can be derived from a list of implications iff `B` is contained in the computed closure
of `A`. -/
theorem derives_iff_subset_closeUnder {L : List (Implication β)} {i : Implication β} :
    Derives {j | j ∈ L} i ↔ i.conclusion ⊆ closeUnder L i.premise := by
  refine ⟨fun h => ?_, fun h => derives_iff_follows.mpr fun T hT hA => ?_⟩
  · exact Finset.coe_subset.mp <| h.follows _ (models_closeUnder L _)
      (Finset.coe_subset.mpr (subset_closeUnder L _))
  · exact (Finset.coe_subset.mpr h).trans (closeUnder_subset hT hA)

instance (L : List (Implication β)) : DecidablePred (Derives {j | j ∈ L}) := fun _ =>
  decidable_of_iff _ derives_iff_subset_closeUnder.symm

end FormalConceptAnalysis

/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalConceptAnalysis.Implication
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WellFounded

/-!
# Pseudo-intents and the Duquenne–Guigues base

The implications of a context are usually too many to list. A set of implications from which exactly
the others can be derived describes them all. The Duquenne–Guigues base, also called the canonical
base or stem base, is such a set with the least possible number of members.

Everything is done for a closure operator `c` on the finite subsets of a type `β`. For a finite
context, `attributeClosure r` is such an operator, and its closed sets are the intents.

* `IsPseudoClosed`: a set `P` is pseudo-closed if it is not closed and contains the closure of every
  pseudo-closed set that is a proper subset of `P`. For a context these are the pseudo-intents.
* `stemBase`: the implications `P → c P` for the pseudo-closed sets `P`.
* `axiomatizes_stemBase`: exactly the implications `A → B` with `B ⊆ c A` can be derived from it.
* `encard_stemBase_le`: no set of implications with this property has fewer members.
* `not_axiomatizes_of_ssubset`: no proper subset of the base has this property.
* `mem_pseudoClosedSets`: a computation of all pseudo-closed sets, for finitely many attributes.

## References

* J.-L. Guigues and V. Duquenne, *Familles minimales d'implications informatives résultant d'un
  tableau de données binaires*, Mathématiques et sciences humaines 95 (1986)
* B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*, Springer (1999)
-/

@[expose] public section

namespace FormalConceptAnalysis

open Set Order

universe u v

variable {α : Type u} {β : Type v}

/-! ### The closure operator of a finite context -/

section

variable (r : α → β → Prop) [Fintype α] [Fintype β] [DecidableRel r]

/-- The attributes shared by all objects that have every attribute in `A`. -/
def commonAttributes (A : Finset β) : Finset β :=
  Finset.univ.filter fun b => ∀ a, (∀ b' ∈ A, r a b') → r a b

theorem coe_commonAttributes (A : Finset β) :
    (commonAttributes r A : Set β) = intentClosure r ↑A := by
  ext b
  simp [commonAttributes, mem_upperPolar_iff, mem_lowerPolar_iff]

/-- The closure operator of a finite context, on finite sets of attributes. It computes Mathlib's
`intentClosure`. -/
def attributeClosure : ClosureOperator (Finset β) :=
  .mk' (commonAttributes r)
    (fun A B h => by
      rw [← Finset.coe_subset, coe_commonAttributes, coe_commonAttributes]
      exact (intentClosure r).monotone (Finset.coe_subset.mpr h))
    (fun A => by
      rw [← Finset.coe_subset, coe_commonAttributes]
      exact (intentClosure r).le_closure _)
    fun A => by
      rw [← Finset.coe_subset, coe_commonAttributes, coe_commonAttributes]
      exact ((intentClosure r).idempotent _).le

@[simp]
theorem coe_attributeClosure (A : Finset β) :
    (attributeClosure r A : Set β) = upperPolar r (lowerPolar r ↑A) :=
  coe_commonAttributes r A

/-- The closed sets of `attributeClosure r` are the intents of the context. -/
theorem isClosed_attributeClosure {A : Finset β} :
    (attributeClosure r).IsClosed A ↔ IsIntent r (A : Set β) := by
  rw [ClosureOperator.isClosed_iff, isIntent_iff, ← coe_attributeClosure, Finset.coe_inj]
  rfl

/-- An implication holds in a finite context iff its conclusion lies in the computed closure of its
premise. -/
theorem holds_iff_subset_attributeClosure {i : Implication β} :
    Holds r i ↔ i.conclusion ⊆ attributeClosure r i.premise := by
  rw [← Finset.coe_subset, coe_attributeClosure]
  exact holds_iff

instance [DecidableEq β] : DecidablePred (Holds r) := fun _ =>
  decidable_of_iff _ (holds_iff_subset_attributeClosure r).symm

end

/-! ### Sets of implications that describe a closure operator -/

variable (c : ClosureOperator (Finset β)) {L : Set (Implication β)} {A P Q T : Finset β}

/-- The set `L` describes the closure operator `c`: exactly the implications `A → B` with `B ⊆ c A`
can be derived from `L`. For a context this says that `L` holds and is complete, see
`axiomatizes_attributeClosure`. -/
def Axiomatizes [DecidableEq β] (L : Set (Implication β)) : Prop :=
  ∀ i, Derives L i ↔ i.conclusion ⊆ c i.premise

/-- `L` describes a context iff exactly the implications that hold in the context can be derived
from `L`. -/
theorem axiomatizes_attributeClosure [DecidableEq β] [Fintype α] [Fintype β] {r : α → β → Prop}
    [DecidableRel r] :
    Axiomatizes (attributeClosure r) L ↔ ∀ i, Derives L i ↔ Holds r i := by
  simp only [Axiomatizes, holds_iff_subset_attributeClosure]

variable {c}

/-- `L` describes `c` iff the finite models of `L` are the closed sets. -/
theorem axiomatizes_iff_models [DecidableEq β] :
    Axiomatizes c L ↔ ∀ T : Finset β, Models L ↑T ↔ c.IsClosed T := by
  constructor
  · intro h T
    rw [c.isClosed_iff_closure_le]
    refine ⟨fun hT => ?_, fun hT i hi hA => ?_⟩
    · exact Finset.coe_subset.mp
        (((h ⟨T, c T⟩).mpr subset_rfl).follows T hT (subset_refl (T : Set β)))
    · exact Finset.coe_subset.mpr
        (((h i).mp (.ax hi)).trans ((c.monotone (Finset.coe_subset.mp hA)).trans hT))
  · intro h i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · exact Finset.coe_subset.mp (hi.follows _ ((h _).mpr (c.isClosed_closure _))
        (Finset.coe_subset.mpr (c.le_closure _)))
    · classical
      -- The derivable attributes in `c A` form a finite model, so they are all of `c A`.
      let T := (c i.premise).filter (· ∈ derivable L i.premise)
      have hT : Models L (T : Set β) := by
        intro j hj hA b hb
        have hA' : (j.premise : Set β) ⊆ c i.premise ∩ derivable L i.premise :=
          fun x hx => by simpa [T] using hA hx
        have h₁ := (h _).mpr (c.isClosed_closure i.premise) j hj (hA'.trans inter_subset_left) hb
        have h₂ := models_derivable L i.premise j hj (hA'.trans inter_subset_right) hb
        simpa [T] using ⟨h₁, h₂⟩
      have hsub : i.premise ⊆ T := fun b hb => by
        simpa [T] using ⟨c.le_closure _ hb, subset_derivable L _ hb⟩
      have hcT : c i.premise ⊆ T := ((h T).mp hT).closure_le_iff.mpr hsub
      refine .of_forall_singleton fun b hb => ?_
      have := hcT (hi hb)
      simp only [T, Finset.mem_filter] at this
      exact this.2

/-! ### Pseudo-closed sets -/

variable (c) in
/-- `P` is pseudo-closed if it is not closed and contains the closure of each pseudo-closed set that
is a proper subset of `P`. The definition is by recursion on the size of `P`. -/
def IsPseudoClosed (P : Finset β) : Prop :=
  ¬ c.IsClosed P ∧ ∀ Q, ∀ _ : Q ⊂ P, IsPseudoClosed Q → c Q ⊆ P
termination_by P.card
decreasing_by exact Finset.card_lt_card ‹_›

/-- `P` is pseudo-closed iff it is not closed and contains the closure of each pseudo-closed proper
subset. -/
theorem isPseudoClosed_iff :
    IsPseudoClosed c P ↔ ¬ c.IsClosed P ∧ ∀ Q ⊂ P, IsPseudoClosed c Q → c Q ⊆ P := by
  rw [IsPseudoClosed]

/-- A pseudo-closed set is not closed. -/
theorem IsPseudoClosed.not_isClosed (h : IsPseudoClosed c P) : ¬ c.IsClosed P :=
  (isPseudoClosed_iff.mp h).1

/-- A pseudo-closed set contains the closure of each pseudo-closed proper subset. -/
theorem IsPseudoClosed.closure_subset (hP : IsPseudoClosed c P) (hQ : IsPseudoClosed c Q)
    (h : Q ⊂ P) : c Q ⊆ P :=
  (isPseudoClosed_iff.mp hP).2 Q h hQ

variable (c) in
/-- The Duquenne–Guigues base: the implications `P → c P` for the pseudo-closed sets `P`. Some
authors write `P → c P \ P`, which says the same. -/
def stemBase : Set (Implication β) :=
  (fun P => ⟨P, c P⟩) '' {P | IsPseudoClosed c P}

theorem models_stemBase_iff_forall {T : Set β} :
    Models (stemBase c) T ↔ ∀ P, IsPseudoClosed c P → ↑P ⊆ T → ↑(c P) ⊆ T := by
  simp [Models, stemBase, Respects]

/-- A finite set is a model of the base iff it is closed. -/
theorem models_stemBase : Models (stemBase c) ↑T ↔ c.IsClosed T := by
  rw [models_stemBase_iff_forall]
  constructor
  · intro h
    by_contra hT
    have hP : IsPseudoClosed c T := isPseudoClosed_iff.mpr ⟨hT, fun Q hQ hQ' =>
      Finset.coe_subset.mp (h Q hQ' (Finset.coe_subset.mpr hQ.subset))⟩
    exact hT (c.isClosed_iff_closure_le.mpr (Finset.coe_subset.mp (h T hP subset_rfl)))
  · intro h P _ hP
    exact Finset.coe_subset.mpr (h.closure_le_iff.mpr (Finset.coe_subset.mp hP))

/-- **The Duquenne–Guigues base is complete**: exactly the implications `A → B` with `B ⊆ c A` can
be derived from it. -/
theorem axiomatizes_stemBase [DecidableEq β] : Axiomatizes c (stemBase c) :=
  axiomatizes_iff_models.mpr fun _ => models_stemBase

/-- If two pseudo-closed sets are not comparable, their intersection is closed. -/
theorem IsPseudoClosed.isClosed_inter [DecidableEq β] (hP : IsPseudoClosed c P)
    (hQ : IsPseudoClosed c Q) (h₁ : ¬ P ⊆ Q) (h₂ : ¬ Q ⊆ P) : c.IsClosed (P ∩ Q) := by
  rw [← models_stemBase, models_stemBase_iff_forall]
  intro R hR hsub
  obtain ⟨hRP, hRQ⟩ := Finset.subset_inter_iff.mp (Finset.coe_subset.mp hsub)
  refine Finset.coe_subset.mpr (Finset.subset_inter ?_ ?_)
  · refine hP.closure_subset hR (Finset.ssubset_iff_subset_ne.mpr ⟨hRP, ?_⟩)
    rintro rfl
    exact h₁ hRQ
  · refine hQ.closure_subset hR (Finset.ssubset_iff_subset_ne.mpr ⟨hRQ, ?_⟩)
    rintro rfl
    exact h₂ hRP

/-- The sets that are closed or pseudo-closed are closed under intersection. -/
theorem isClosed_or_isPseudoClosed_inter [DecidableEq β]
    (hP : c.IsClosed P ∨ IsPseudoClosed c P) (hQ : c.IsClosed Q ∨ IsPseudoClosed c Q) :
    c.IsClosed (P ∩ Q) ∨ IsPseudoClosed c (P ∩ Q) := by
  by_cases h : c.IsClosed (P ∩ Q)
  · exact .inl h
  refine .inr (isPseudoClosed_iff.mpr ⟨h, fun R hR hR' => ?_⟩)
  have key : ∀ S, c.IsClosed S ∨ IsPseudoClosed c S → P ∩ Q ⊆ S → c R ⊆ S := by
    rintro S (hS | hS) hsub
    · exact hS.closure_le_iff.mpr (hR.subset.trans hsub)
    · exact hS.closure_subset hR' (hR.trans_subset hsub)
  exact Finset.subset_inter (key P hP Finset.inter_subset_left)
    (key Q hQ Finset.inter_subset_right)

/-- If `L` describes `c`, then each pseudo-closed set `P` breaks some implication of `L`. -/
theorem IsPseudoClosed.exists_mem [DecidableEq β] (hP : IsPseudoClosed c P)
    (hL : Axiomatizes c L) : ∃ i ∈ L, i.premise ⊆ P ∧ ¬ i.conclusion ⊆ P := by
  have h : ¬ Models L (P : Set β) := fun h =>
    hP.not_isClosed ((axiomatizes_iff_models.mp hL P).mp h)
  simpa [Models, Respects] using h

/-- Two different pseudo-closed sets break different implications of `L`. -/
theorem IsPseudoClosed.eq_of_breaks [DecidableEq β] (hP : IsPseudoClosed c P)
    (hQ : IsPseudoClosed c Q) {i : Implication β} (hi : i.conclusion ⊆ c i.premise)
    (hP₁ : i.premise ⊆ P) (hP₂ : ¬ i.conclusion ⊆ P) (hQ₁ : i.premise ⊆ Q)
    (hQ₂ : ¬ i.conclusion ⊆ Q) : P = Q := by
  -- A smaller pseudo-closed set `P` would give `i.conclusion ⊆ c P ⊆ Q`.
  have key : ∀ {P Q : Finset β}, IsPseudoClosed c P → IsPseudoClosed c Q → i.premise ⊆ P →
      ¬ i.conclusion ⊆ Q → P ⊆ Q → P = Q := by
    intro P Q hP hQ hP₁ hQ₂ h
    by_contra hne
    exact hQ₂ (hi.trans ((c.monotone hP₁).trans
      (hQ.closure_subset hP (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩))))
  by_cases h₁ : P ⊆ Q
  · exact key hP hQ hP₁ hQ₂ h₁
  by_cases h₂ : Q ⊆ P
  · exact (key hQ hP hQ₁ hP₂ h₂).symm
  have h := (hP.isClosed_inter hQ h₁ h₂).closure_le_iff.mpr (Finset.subset_inter hP₁ hQ₁)
  exact absurd (hi.trans (h.trans Finset.inter_subset_left)) hP₂

/-- The base has as many members as there are pseudo-closed sets. -/
theorem encard_stemBase : (stemBase c).encard = {P | IsPseudoClosed c P}.encard :=
  Function.Injective.encard_image (fun _ _ h => congrArg Implication.premise h) _

/-- **The Duquenne–Guigues base has least size**: a set of implications that describes `c` has at
least as many members. Sizes are counted in `ℕ∞`, so infinite sizes are not told apart. If the base
is infinite, the theorem says that `L` is infinite. -/
theorem encard_stemBase_le [DecidableEq β] (hL : Axiomatizes c L) :
    (stemBase c).encard ≤ L.encard := by
  classical
  have : Nonempty (Implication β) := ⟨⟨∅, ∅⟩⟩
  rw [encard_stemBase]
  choose! f hf using fun P (hP : IsPseudoClosed c P) => hP.exists_mem hL
  refine encard_le_encard_of_injOn (f := f) (fun P hP => (hf P hP).1) fun P hP Q hQ h => ?_
  have h₁ := hf P hP
  have h₂ := hf Q hQ
  rw [← h] at h₂
  exact IsPseudoClosed.eq_of_breaks hP hQ ((hL _).mp (.ax h₁.1)) h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2

/-- No implication of the Duquenne–Guigues base can be left out. -/
theorem not_axiomatizes_of_ssubset [DecidableEq β] (h : L ⊂ stemBase c) : ¬ Axiomatizes c L := by
  intro hL
  obtain ⟨hsub, hne⟩ := ssubset_iff_subset_ne.mp h
  refine hne (subset_antisymm hsub ?_)
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨i, hi, h₁, h₂⟩ := hP.exists_mem hL
  obtain ⟨Q, hQ, rfl⟩ := hsub hi
  have hQ' : ¬ c Q ⊆ Q := fun h' => hQ.not_isClosed (c.isClosed_iff_closure_le.mpr h')
  rwa [IsPseudoClosed.eq_of_breaks hP hQ subset_rfl h₁ h₂ subset_rfl hQ']

/-! ### Computing the base -/

section

variable [Fintype β] [DecidableEq β]

variable (c) in
/-- The pseudo-closed sets with fewer than `n` elements, computed by size. -/
def pseudoClosedBelow : ℕ → Finset (Finset β)
  | 0 => ∅
  | n + 1 => pseudoClosedBelow n ∪ (Finset.univ.powersetCard n).filter fun P =>
      c P ≠ P ∧ ∀ Q ∈ pseudoClosedBelow n, Q ⊆ P → c Q ⊆ P

theorem mem_pseudoClosedBelow {n : ℕ} :
    P ∈ pseudoClosedBelow c n ↔ P.card < n ∧ IsPseudoClosed c P := by
  induction n generalizing P with
  | zero => simp [pseudoClosedBelow]
  | succ n ih =>
    have key : P.card = n → ((c P ≠ P ∧ ∀ Q ∈ pseudoClosedBelow c n, Q ⊆ P → c Q ⊆ P) ↔
        IsPseudoClosed c P) := by
      intro hP
      rw [isPseudoClosed_iff, c.isClosed_iff]
      refine and_congr Iff.rfl ⟨fun h Q hQ hQ' => ?_, fun h Q hQ hsub => ?_⟩
      · exact h Q (ih.mpr ⟨hP ▸ Finset.card_lt_card hQ, hQ'⟩) hQ.subset
      · obtain ⟨hcard, hQ'⟩ := ih.mp hQ
        refine h Q (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩) hQ'
        rintro rfl
        exact hcard.ne hP
    rw [pseudoClosedBelow, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard, ih]
    constructor
    · rintro (⟨h, hP⟩ | ⟨⟨-, h⟩, hP⟩)
      · exact ⟨h.trans n.lt_succ_self, hP⟩
      · exact ⟨h ▸ n.lt_succ_self, (key h).mp hP⟩
    · rintro ⟨h, hP⟩
      rcases (Nat.lt_succ_iff.mp h).lt_or_eq with h | h
      · exact .inl ⟨h, hP⟩
      · exact .inr ⟨⟨Finset.subset_univ _, h⟩, (key h).mpr hP⟩

variable (c) in
/-- All pseudo-closed sets. -/
def pseudoClosedSets : Finset (Finset β) :=
  pseudoClosedBelow c (Fintype.card β + 1)

/-- The computed set contains exactly the pseudo-closed sets. -/
@[simp]
theorem mem_pseudoClosedSets : P ∈ pseudoClosedSets c ↔ IsPseudoClosed c P := by
  rw [pseudoClosedSets, mem_pseudoClosedBelow]
  exact and_iff_right (Nat.lt_succ_of_le P.card_le_univ)

instance : DecidablePred (IsPseudoClosed c) := fun _ => decidable_of_iff _ mem_pseudoClosedSets

variable (c) in
/-- The Duquenne–Guigues base as a computed finite set. -/
def stemBaseFinset : Finset (Implication β) :=
  (pseudoClosedSets c).image fun P => ⟨P, c P⟩

@[simp]
theorem coe_stemBaseFinset : (stemBaseFinset c : Set (Implication β)) = stemBase c := by
  ext i
  simp [stemBaseFinset, stemBase]

/-- The computed base has as many members as there are pseudo-closed sets. -/
theorem card_stemBaseFinset : (stemBaseFinset c).card = (pseudoClosedSets c).card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg Implication.premise h

/-- The computed base is not larger than any finite set of implications that describes `c`. -/
theorem card_stemBaseFinset_le {L : Finset (Implication β)} (hL : Axiomatizes c ↑L) :
    (stemBaseFinset c).card ≤ L.card := by
  have h := encard_stemBase_le hL
  rw [← coe_stemBaseFinset, encard_coe_eq_coe_finsetCard, encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end

end FormalConceptAnalysis

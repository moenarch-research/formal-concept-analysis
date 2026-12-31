/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Order.Concept

/-!
# The basic theorem on concept lattices

Mathlib proves that the concepts of a relation form a complete lattice (`Concept`), and that every
complete lattice is isomorphic to the concept lattice of its own order (`DedekindCut.principalIso`).
This file adds the remaining part of the basic theorem, which says exactly which complete lattices
are isomorphic to the concept lattice of a given context: those with a supremum-dense image of the
objects and an infimum-dense image of the attributes that together represent the relation.

As in Mathlib, a formal context is a relation `r : α → β → Prop` between objects and attributes.

* `biSup_ofObject`, `biInf_ofAttribute`: every concept is a supremum of object concepts and an
  infimum of attribute concepts.
* `conceptIso`: the isomorphism given by two such maps.
* `nonempty_conceptIso_iff`: the basic theorem.

## References

* R. Wille, *Restructuring lattice theory: an approach based on hierarchies of concepts*, in:
  Ordered Sets (1982)
* B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*, Springer (1999)
-/

@[expose] public section

namespace FormalConceptAnalysis

open Set Concept

universe u v w

variable {α : Type u} {β : Type v} {L : Type w} [CompleteLattice L]

/-- A set `S` is supremum-dense if every element is the supremum of a subset of `S`. -/
def SupDense (S : Set L) : Prop :=
  ∀ x, ∃ T ⊆ S, sSup T = x

/-- A set `S` is infimum-dense if every element is the infimum of a subset of `S`. -/
def InfDense (S : Set L) : Prop :=
  ∀ x, ∃ T ⊆ S, sInf T = x

/-- For a supremum-dense family, `x ≤ y` can be tested on the members of the family. -/
theorem SupDense.le_iff {γ : α → L} (h : SupDense (range γ)) {x y : L} :
    x ≤ y ↔ ∀ a, γ a ≤ x → γ a ≤ y := by
  refine ⟨fun hxy a ha => ha.trans hxy, fun hxy => ?_⟩
  obtain ⟨T, hT, rfl⟩ := h x
  refine sSup_le fun z hz => ?_
  obtain ⟨a, rfl⟩ := hT hz
  exact hxy a (le_sSup hz)

/-- For an infimum-dense family, `x ≤ y` can be tested on the members of the family. -/
theorem InfDense.le_iff {μ : β → L} (h : InfDense (range μ)) {x y : L} :
    x ≤ y ↔ ∀ b, y ≤ μ b → x ≤ μ b := by
  refine ⟨fun hxy b hb => hxy.trans hb, fun hxy => ?_⟩
  obtain ⟨T, hT, rfl⟩ := h y
  refine le_sInf fun z hz => ?_
  obtain ⟨b, rfl⟩ := hT hz
  exact hxy b (sInf_le hz)

variable {r : α → β → Prop}

/-- Every concept is the supremum of the concepts of its objects. -/
theorem biSup_ofObject (c : Concept α β r) : ⨆ a ∈ c.extent, ofObject r a = c := by
  refine le_antisymm (iSup₂_le fun a ha => by simpa using ha) fun a ha => ?_
  have h : ofObject r a ≤ ⨆ a ∈ c.extent, ofObject r a :=
    le_iSup₂ (f := fun a (_ : a ∈ c.extent) => ofObject r a) a ha
  simpa using h

/-- Every concept is the infimum of the concepts of its attributes. -/
theorem biInf_ofAttribute (c : Concept α β r) : ⨅ b ∈ c.intent, ofAttribute r b = c := by
  refine le_antisymm (intent_subset_intent_iff.mp fun b hb => ?_)
    (le_iInf₂ fun b hb => by simpa using hb)
  have h : ⨅ b ∈ c.intent, ofAttribute r b ≤ ofAttribute r b :=
    iInf₂_le (f := fun b (_ : b ∈ c.intent) => ofAttribute r b) b hb
  simpa using h

/-- The concepts of the objects are supremum-dense. -/
theorem supDense_ofObject (r : α → β → Prop) : SupDense (range (ofObject r)) := fun c =>
  ⟨ofObject r '' c.extent, image_subset_range _ _, by rw [sSup_image, biSup_ofObject]⟩

/-- The concepts of the attributes are infimum-dense. -/
theorem infDense_ofAttribute (r : α → β → Prop) : InfDense (range (ofAttribute r)) := fun c =>
  ⟨ofAttribute r '' c.intent, image_subset_range _ _, by rw [sInf_image, biInf_ofAttribute]⟩

section

variable {γ : α → L} {μ : β → L}

/-- The concept of an element `x` of `L`: the objects below `x` and the attributes above `x`. -/
def conceptOf (hγ : SupDense (range γ)) (hμ : InfDense (range μ))
    (h : ∀ a b, r a b ↔ γ a ≤ μ b) (x : L) : Concept α β r where
  extent := {a | γ a ≤ x}
  intent := {b | x ≤ μ b}
  upperPolar_extent := by
    ext b
    simp only [mem_upperPolar_iff, mem_ofPred_eq, h]
    exact hγ.le_iff.symm
  lowerPolar_intent := by
    ext a
    simp only [mem_lowerPolar_iff, mem_ofPred_eq, h]
    exact hμ.le_iff.symm

/-- Two maps with dense images that represent `r` give an isomorphism with the concept lattice. -/
noncomputable def conceptIso (hγ : SupDense (range γ)) (hμ : InfDense (range μ))
    (h : ∀ a b, r a b ↔ γ a ≤ μ b) : L ≃o Concept α β r :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (conceptOf hγ hμ h) fun _ _ => hγ.le_iff.symm) fun c => by
      refine ⟨⨆ a ∈ c.extent, γ a, Concept.ext (subset_antisymm (fun a ha => ?_) fun a ha => ?_)⟩
      · rw [← c.lowerPolar_intent]
        refine fun b hb => (h a b).mpr (le_trans ha (iSup₂_le fun a' ha' => ?_))
        exact (h a' b).mp (rel_extent_intent ha' hb)
      · exact le_iSup₂ (f := fun a (_ : a ∈ c.extent) => γ a) a ha

/-- The objects of the concept of `x` are those below `x`. -/
theorem extent_conceptIso (hγ : SupDense (range γ)) (hμ : InfDense (range μ))
    (h : ∀ a b, r a b ↔ γ a ≤ μ b) (x : L) : (conceptIso hγ hμ h x).extent = {a | γ a ≤ x} :=
  rfl

/-- The attributes of the concept of `x` are those above `x`. -/
theorem intent_conceptIso (hγ : SupDense (range γ)) (hμ : InfDense (range μ))
    (h : ∀ a b, r a b ↔ γ a ≤ μ b) (x : L) : (conceptIso hγ hμ h x).intent = {b | x ≤ μ b} :=
  rfl

end

/-- **The basic theorem on concept lattices.** A complete lattice `L` is isomorphic to the concept
lattice of `r` iff there are maps `γ` from the objects and `μ` from the attributes to `L` such that
the image of `γ` is supremum-dense, the image of `μ` is infimum-dense, and `r a b` holds iff
`γ a ≤ μ b`. -/
theorem nonempty_conceptIso_iff :
    Nonempty (L ≃o Concept α β r) ↔ ∃ (γ : α → L) (μ : β → L),
      SupDense (range γ) ∧ InfDense (range μ) ∧ ∀ a b, r a b ↔ γ a ≤ μ b := by
  refine ⟨fun ⟨e⟩ => ⟨fun a => e.symm (ofObject r a), fun b => e.symm (ofAttribute r b),
    fun x => ?_, fun x => ?_, fun a b => ?_⟩, fun ⟨_, _, hγ, hμ, h⟩ => ⟨conceptIso hγ hμ h⟩⟩
  · refine ⟨(fun a => e.symm (ofObject r a)) '' (e x).extent, image_subset_range _ _, ?_⟩
    rw [sSup_image, ← e.symm.map_iSup₂, biSup_ofObject, e.symm_apply_apply]
  · refine ⟨(fun b => e.symm (ofAttribute r b)) '' (e x).intent, image_subset_range _ _, ?_⟩
    rw [sInf_image, ← e.symm.map_iInf₂, biInf_ofAttribute, e.symm_apply_apply]
  · rw [e.symm.le_iff_le, ofObject_le_ofAttribute_iff]

end FormalConceptAnalysis

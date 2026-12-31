/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FormalConceptAnalysis.Implication
public import Mathlib.Data.Finset.Sigma

/-!
# Many-valued contexts: conceptual scaling and functional dependencies

A many-valued context, or data table, gives each object `g` and attribute `m` a value `t g m`. Here
every value is present. There are two ways to use the theory of implications for such a table.

*Scaling* turns the table into a context. For each attribute `m` one chooses a scale, which is a
context whose objects are the values of `m`. An object of the derived context has the attribute
`(m, n)` if its value for `m` has the attribute `n` in the scale.

*Functional dependencies* are statements of the form "the values for `A` determine the values for
`B`". They are the implications of the context whose objects are pairs of rows, and Armstrong's
rules were first stated for them.

* `Holds.derived`, `holds_derived_iff`: implications of a scale carry over to the derived context.
* `satisfies_iff_holds`: functional dependencies are the implications of `agreement t`.
* `derives_iff_forall_table`: Armstrong's rules are sound and complete for functional dependencies.
  Tables with two rows and two values are enough.

## References

* W. W. Armstrong, *Dependency structures of data base relationships*, in: Information Processing 74
  (1974)
* B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*, Springer (1999)
-/

@[expose] public section

namespace FormalConceptAnalysis

open Set

universe u v w x

variable {G : Type u} {M : Type v} {W : M → Type w} {N : M → Type x}

/-! ### Plain scaling -/

/-- The context derived from the table `t` by the scales `S`. -/
def derived (t : G → ∀ m, W m) (S : ∀ m, W m → N m → Prop) : G → (Σ m, N m) → Prop :=
  fun g n => S n.1 (t g n.1) n.2

/-- The nominal scale: a value has only itself as attribute. -/
def nominalScale (V : Type w) : V → V → Prop :=
  fun v n => v = n

/-- The ordinal scale: the attribute `n` means "at least `n`". -/
def ordinalScale (V : Type w) [LE V] : V → V → Prop :=
  fun v n => n ≤ v

/-- The interordinal scale: the attributes mean "at least `n`" and "at most `n`". -/
def interordinalScale (V : Type w) [LE V] : V → V ⊕ V → Prop :=
  fun v => Sum.elim (· ≤ v) (v ≤ ·)

instance (V : Type w) [DecidableEq V] : DecidableRel (nominalScale V) := fun v n =>
  inferInstanceAs (Decidable (v = n))

instance (V : Type w) [LE V] [DecidableLE V] : DecidableRel (ordinalScale V) := fun v n =>
  inferInstanceAs (Decidable (n ≤ v))

instance (V : Type w) [LE V] [DecidableLE V] : DecidableRel (interordinalScale V)
  | v, .inl n => inferInstanceAs (Decidable (n ≤ v))
  | v, .inr n => inferInstanceAs (Decidable (v ≤ n))

instance (t : G → ∀ m, W m) (S : ∀ m, W m → N m → Prop) [∀ m, DecidableRel (S m)] :
    DecidableRel (derived t S) := fun g n => inferInstanceAs (Decidable (S n.1 (t g n.1) n.2))

/-- An implication of the scale of `m`, as an implication of the derived context. -/
def Implication.scaled (m : M) (i : Implication (N m)) : Implication (Σ m, N m) :=
  ⟨i.premise.map (.sigmaMk m), i.conclusion.map (.sigmaMk m)⟩

/-- An implication between attributes of one scale holds in the derived context iff it is respected
by all values that occur in the table. -/
theorem holds_derived_iff {t : G → ∀ m, W m} {S : ∀ m, W m → N m → Prop} {m : M}
    {i : Implication (N m)} :
    Holds (derived t S) (i.scaled m) ↔ ∀ g, Respects {n | S m (t g m) n} i := by
  simp [Holds, Respects, Implication.scaled, derived]

/-- The implications of a scale hold in the derived context. -/
theorem Holds.derived {t : G → ∀ m, W m} {S : ∀ m, W m → N m → Prop} {m : M}
    {i : Implication (N m)} (h : Holds (S m) i) :
    Holds (FormalConceptAnalysis.derived t S) (i.scaled m) :=
  holds_derived_iff.mpr fun g => h (t g m)

/-! ### Functional dependencies -/

/-- The table `t` satisfies the functional dependency `A → B` if any two rows with the same values
for `A` have the same values for `B`. -/
def Satisfies (t : G → ∀ m, W m) (i : Implication M) : Prop :=
  ∀ g h, (∀ m ∈ i.premise, t g m = t h m) → ∀ m ∈ i.conclusion, t g m = t h m

instance [Fintype G] [∀ m, DecidableEq (W m)] (t : G → ∀ m, W m) :
    DecidablePred (Satisfies t) := fun i =>
  inferInstanceAs (Decidable (∀ g h, (∀ m ∈ i.premise, t g m = t h m) →
    ∀ m ∈ i.conclusion, t g m = t h m))

/-- The context of pairs of rows, where a pair has the attribute `m` if both rows have the same
value for `m`. -/
def agreement (t : G → ∀ m, W m) : G × G → M → Prop :=
  fun p m => t p.1 m = t p.2 m

/-- The functional dependencies of a table are the implications of the context of pairs of rows. -/
theorem satisfies_iff_holds {t : G → ∀ m, W m} {i : Implication M} :
    Satisfies t i ↔ Holds (agreement t) i :=
  ⟨fun h p => h p.1 p.2, fun h g g' => h (g, g')⟩

variable [DecidableEq M]

/-- Armstrong's rules are sound for functional dependencies. -/
theorem Derives.satisfies {L : Set (Implication M)} {i : Implication M} (h : Derives L i)
    {t : G → ∀ m, W m} (hL : ∀ j ∈ L, Satisfies t j) : Satisfies t i :=
  satisfies_iff_holds.mpr (h.holds fun j hj => satisfies_iff_holds.mp (hL j hj))

/-- **Armstrong's theorem**: a functional dependency can be derived from `L` iff every table that
satisfies `L` satisfies it. Tables with two rows and truth values as entries are enough. -/
theorem derives_iff_forall_table {L : Set (Implication M)} {i : Implication M} :
    Derives L i ↔ ∀ t : Bool → M → Bool, (∀ j ∈ L, Satisfies t j) → Satisfies t i := by
  classical
  refine ⟨fun h _ hL => h.satisfies hL, fun h => derives_iff_follows.mpr fun T hT => ?_⟩
  -- The two rows agree exactly on `T`.
  let t : Bool → M → Bool := fun g m => g || decide (m ∈ T)
  have key : ∀ j, Satisfies t j ↔ Respects T j := by
    intro j
    simp only [Satisfies, Respects, Bool.forall_bool, t]
    simp [subset_def]
  exact (key i).mp (h t fun j hj => (key j).mpr (hT j hj))

end FormalConceptAnalysis

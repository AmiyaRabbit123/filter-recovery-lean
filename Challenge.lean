module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Left-quotient semifilters: Guo and Wang, questions 2 and 3 (2009, p. 62)

Words include the empty list. The classification is for finite alphabets,
possibly empty. The two color claims specify their own alphabet scopes.
We assume neither decidable membership nor proper filters.
The auxiliary proofs here only construct the equivalence and the trivial family.
-/

namespace Prodinger

/-- An arbitrary language over the alphabet `X`. -/
abbrev Lang (X : Type) := Set (List X)

variable {X : Type}

/-- Left quotient by a word `u`. -/
def leftQ (u : List X) (A : Lang X) : Lang X := {z | u ++ z ∈ A}

/-- The book's star operation: words where membership in `A` and `B` agrees. -/
def agree (A B : Lang X) : Lang X := {z | z ∈ A ↔ z ∈ B}

@[simp] theorem agree_self (A : Lang X) : agree A A = Set.univ := by
  ext z
  simp [agree]

@[simp] theorem agree_univ (A : Lang X) : agree A Set.univ = A := by
  ext z
  simp [agree]

theorem agree_comm (A B : Lang X) : agree A B = agree B A := by
  ext z
  exact iff_comm

theorem agree_assoc (A B C : Lang X) : agree (agree A B) C = agree A (agree B C) := by
  ext z
  change ((z ∈ A ↔ z ∈ B) ↔ z ∈ C) ↔ (z ∈ A ↔ (z ∈ B ↔ z ∈ C))
  tauto

@[simp] theorem agree_cancel (A B : Lang X) : agree (agree A B) B = A := by
  rw [agree_assoc, agree_self, agree_univ]

/-- A family containing the full language and closed under agreement and left quotients. -/
structure Semi (X : Type) where
  sets : Set (Lang X)
  full : Set.univ ∈ sets
  combine : ∀ {A B}, A ∈ sets → B ∈ sets → agree A B ∈ sets
  divide : ∀ (u : List X) {A}, A ∈ sets → leftQ u A ∈ sets

/-- Lengths `n` for which the integer part of `n * sqrt 2` is even. -/
def evenBeatty : Set ℕ := {n | ⌊(n : ℝ) * √2⌋ % 2 = 0}

namespace Semi

variable (L : Semi X) {A B C : Lang X}

/-- Two languages agree modulo `L` when their agreement set belongs to `L`. -/
def EqMod (A B : Lang X) : Prop := agree A B ∈ L.sets

theorem same (A : Lang X) : L.EqMod A A := by
  simpa [EqMod] using L.full

theorem flip (h : L.EqMod A B) : L.EqMod B A := by
  rwa [EqMod, agree_comm]

theorem chain (h : L.EqMod A B) (k : L.EqMod B C) : L.EqMod A C := by
  have t := L.combine h k
  rw [← agree_assoc, agree_cancel] at t
  exact t

/-- Prefixes are equivalent when their left quotients of `T` agree modulo `L`. -/
def right (T : Lang X) : Setoid (List X) where
  r u v := L.EqMod (leftQ u T) (leftQ v T)
  iseqv := ⟨fun _ => L.same _, fun h => L.flip h, fun h k => L.chain h k⟩

/-- Languages for which this right congruence has finite index. -/
def R : Set (Lang X) := {T | Finite (Quotient (L.right T))}

/-- Each member of `L` starts in some finite table inside `L`. Its single-letter
transitions need only match the left quotients modulo `K`. -/
def Test (L K : Semi X) : Prop :=
  ∀ T ∈ L.sets, ∃ s : Set (Lang X), s.Finite ∧ T ∈ s ∧ s ⊆ L.sets ∧
    ∀ A ∈ s, ∀ a : X, ∃ B ∈ s, agree (leftQ [a] A) B ∈ K.sets

/-- The family consisting of the full language alone. -/
def trivialSemi (X : Type) : Semi X where
  sets := {Set.univ}
  full := rfl
  combine := by
    intro A B hA hB
    rw [Set.mem_singleton_iff] at hA hB ⊢
    rw [hA, hB, agree_self]
  divide := by
    intro u A hA
    rw [Set.mem_singleton_iff] at hA ⊢
    rw [hA]
    rfl

/-- Regularity by finite Nerode index: agreement on every continuation. -/
def Regular (X : Type) : Set (Lang X) := (trivialSemi X).R

/-- Beyond one depth, every left quotient of `A` belongs to `L`. -/
def Tail (L : Semi X) (A : Lang X) : Prop :=
  ∃ n : ℕ, ∀ u : List X, n ≤ u.length → leftQ u A ∈ L.sets

/-- Ordinary filters are additionally closed under supersets and binary intersections. -/
def Ordinary (L : Semi X) : Prop :=
  (∀ {A B : Lang X}, A ∈ L.sets → A ⊆ B → B ∈ L.sets) ∧
  (∀ {A B : Lang X}, A ∈ L.sets → B ∈ L.sets → A ∩ B ∈ L.sets)

/-! A length coloring works uniformly iff every positive step has a bound on
how many steps it takes to see a different color, independent of the start. -/

/-- Sufficiency for every alphabet, without a finiteness assumption. -/
theorem color_tail (L : Semi X) (ho : L.Ordinary) (A : Lang X) (C : Set ℕ)
    (hc : ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ n : ℕ, ∃ k : ℕ, k ≤ K ∧ ¬ (n ∈ C ↔ n + k*d ∈ C))
    (ha : A ∈ L.R) (hb : A ∪ {w : List X | w.length ∈ C} ∈ L.R) : L.Tail A := by
  sorry

/-- Necessity already follows if the implication works for all unary instances. -/
theorem color_tail_converse (C : Set ℕ)
    (test : ∀ L : Semi Unit, L.Ordinary → ∀ A : Lang Unit,
      A ∈ L.R → A ∪ {w : List Unit | w.length ∈ C} ∈ L.R → L.Tail A) :
    ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ n : ℕ, ∃ k : ℕ, k ≤ K ∧ ¬ (n ∈ C ↔ n + k*d ∈ C) := by
  sorry

section Semifilters

variable {L} (K : Semi X) [Finite X]

/-- Inclusion can be tested just on the original members of `L`. -/
theorem transfer : L.R ⊆ K.R ↔ L.sets ⊆ K.R := by
  sorry

/-- Question 3: equality is exactly the two directional table tests. -/
theorem question3 : L.R = K.R ↔ L.Test K ∧ K.Test L := by
  sorry

/-- Question 2: the class is precisely the regular languages iff all members are regular. -/
theorem question2 (L : Semi X) : L.R = Regular X ↔ L.sets ⊆ Regular X := by
  sorry

end Semifilters

section Filters

variable [Finite X] {L K : Semi X}

/-- A fixed length mask reduces tail membership to two finite-index tests. -/
theorem two_language_test (P : Semi X) (hp : P.Ordinary) (A : Lang X) :
    P.Tail A ↔ A ∈ P.R ∧ A ∪ {w : List X | w.length ∈ evenBeatty} ∈ P.R := by
  sorry

/-- Tail membership means that every superlanguage has finite index. -/
theorem recovery (ho : L.Ordinary) (A : Lang X) :
    L.Tail A ↔ ∀ B : Lang X, A ⊆ B → B ∈ L.R := by
  sorry

/-- Inclusion amounts to testing `K.Tail` on each member of `L`. -/
theorem ordinary_transfer (hL : L.Ordinary) (hK : K.Ordinary) :
    L.R ⊆ K.R ↔ ∀ A ∈ L.sets, K.Tail A := by
  sorry

/-- Question 3: the two directional tail tests characterize equality. -/
theorem question3_ordinary (hL : L.Ordinary) (hK : K.Ordinary) :
    L.R = K.R ↔ (∀ A ∈ L.sets, K.Tail A) ∧ (∀ B ∈ K.sets, L.Tail B) := by
  sorry

/-- Equivalently, two ordinary filters give the same class iff their tails coincide. -/
theorem canonical_iff (hL : L.Ordinary) (hK : K.Ordinary) :
    L.R = K.R ↔ L.Tail = K.Tail := by
  sorry

/-- Question 2: for ordinary filters the exact condition is cofiniteness of every member. -/
theorem question2_ordinary (hL : L.Ordinary) :
    L.R = Regular X ↔ ∀ A ∈ L.sets, (Aᶜ : Set (List X)).Finite := by
  sorry

end Filters
end Semi
end Prodinger

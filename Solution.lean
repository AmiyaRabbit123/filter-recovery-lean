module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Left-quotient semifilters and finite-index right congruences

Guo and Wang, 10000 Selected Problems in Sciences: Mathematics (2009),
pp. 61-63, questions 2 and 3. A word is a list; `agree` is the operation
denoted by a star in the question. No decidability of a language is assumed.
-/

namespace Prodinger

abbrev Lang (X : Type) := Set (List X)

variable {X : Type}

def leftQ (u : List X) (A : Lang X) : Lang X := {z | u ++ z ∈ A}

def agree (A B : Lang X) : Lang X := {z | z ∈ A ↔ z ∈ B}

@[simp] theorem leftQ_nil (A : Lang X) : leftQ [] A = A := rfl

theorem leftQ_append (u v : List X) (A : Lang X) :
    leftQ (u ++ v) A = leftQ v (leftQ u A) := by
  ext z
  simp [leftQ]

theorem leftQ_agree (u : List X) (A B : Lang X) :
    leftQ u (agree A B) = agree (leftQ u A) (leftQ u B) := rfl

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

theorem agree_swap (A B C : Lang X) : agree (agree A B) C = agree (agree A C) B := by
  rw [agree_assoc, agree_comm B C, ← agree_assoc]

structure Semi (X : Type) where
  sets : Set (Lang X)
  full : Set.univ ∈ sets
  combine : ∀ {A B}, A ∈ sets → B ∈ sets → agree A B ∈ sets
  divide : ∀ (u : List X) {A}, A ∈ sets → leftQ u A ∈ sets

namespace Semi

variable (L : Semi X) {A B C D : Lang X}

def EqMod (A B : Lang X) : Prop := agree A B ∈ L.sets

theorem same (A : Lang X) : L.EqMod A A := by
  simpa [EqMod] using L.full

theorem flip (h : L.EqMod A B) : L.EqMod B A := by
  rwa [EqMod, agree_comm]

theorem chain (h : L.EqMod A B) (k : L.EqMod B C) : L.EqMod A C := by
  have t := L.combine h k
  rw [← agree_assoc, agree_cancel] at t
  exact t

theorem shift (u : List X) (h : L.EqMod A B) : L.EqMod (leftQ u A) (leftQ u B) :=
  L.divide u h

theorem pair (h : L.EqMod A B) (k : L.EqMod C D) :
    L.EqMod (agree A C) (agree B D) := by
  have t := L.combine h k
  rw [← agree_assoc, agree_swap A B C, agree_assoc (agree A C)] at t
  exact t

/-- The book's right congruence: its agreement set is exactly G_T(u,v). -/
def right (T : Lang X) : Setoid (List X) where
  r u v := L.EqMod (leftQ u T) (leftQ v T)
  iseqv := ⟨fun _ => L.same _, fun h => L.flip h, fun h k => L.chain h k⟩

theorem right_stable {T : Lang X} {u v : List X} (h : (L.right T).r u v) (w : List X) :
    (L.right T).r (u ++ w) (v ++ w) := by
  change L.EqMod (leftQ (u ++ w) T) (leftQ (v ++ w) T)
  rw [leftQ_append, leftQ_append]
  exact L.shift w h

def R : Set (Lang X) := {T | Finite (Quotient (L.right T))}

theorem representatives {T : Lang X} (h : T ∈ L.R) :
    ∃ s : Set (Lang X), s.Finite ∧ T ∈ s ∧ s ⊆ Set.range (fun u => leftQ u T) ∧
      ∀ u, ∃ A ∈ s, L.EqMod (leftQ u T) A := by
  let _ : Finite (Quotient (L.right T)) := h
  let f := fun q : Quotient (L.right T) => leftQ q.out T
  refine ⟨insert T (Set.range f), (Set.finite_range f).insert T, Set.mem_insert _ _, ?_, ?_⟩
  · intro A hA
    rcases hA with rfl | ⟨q, rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨q.out, rfl⟩
  · intro u
    let q := Quotient.mk (L.right T) u
    exact ⟨f q, Set.mem_insert_of_mem _ (Set.mem_range_self q),
      Quotient.exact (s := L.right T) q.out_eq.symm⟩

theorem of_cover {T : Lang X} {s : Set (Lang X)} (hs : s.Finite)
    (h : ∀ u, ∃ A ∈ s, L.EqMod (leftQ u T) A) : T ∈ L.R := by
  let _ := hs.fintype
  have pick (q : Quotient (L.right T)) : ∃ A : s, L.EqMod (leftQ q.out T) A.val := by
    obtain ⟨A, hA, he⟩ := h q.out
    exact ⟨⟨A, hA⟩, he⟩
  let f := fun q => (pick q).choose
  apply Finite.of_injective f
  intro p q hpq
  have hp : L.EqMod (leftQ p.out T) (f p).val := (pick p).choose_spec
  rw [hpq] at hp
  have e : (L.right T).r p.out q.out := L.chain hp (L.flip (pick q).choose_spec)
  exact p.out_eq.symm.trans ((Quotient.sound e).trans q.out_eq)

theorem members : L.sets ⊆ L.R := by
  intro T hT
  apply L.of_cover (Set.finite_singleton Set.univ)
  intro u
  exact ⟨Set.univ, rfl, by simpa [EqMod] using L.divide u hT⟩

/-- A finite set of generators has a finite closure under agreement.
In the insertion step the closure grows by at most a factor of two. -/
theorem finite_hull {s : Set (Lang X)} (hs : s.Finite) :
    ∃ t : Set (Lang X), t.Finite ∧ Set.univ ∈ t ∧
      ∀ B ∈ t, ∀ E ∈ s, agree B E ∈ t := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨{Set.univ}, Set.finite_singleton _, rfl, by simp⟩
  | @insert A s _ _ ih =>
    obtain ⟨t, ht, hu, h⟩ := ih
    refine ⟨t ∪ ((fun B => agree B A) '' t), ht.union (ht.image _), Or.inl hu, ?_⟩
    intro B hB E hE
    rcases hB with hB | ⟨C, hC, rfl⟩ <;> rcases hE with rfl | hE
    · exact Or.inr ⟨B, hB, rfl⟩
    · exact Or.inl (h B hB E hE)
    · rw [agree_cancel]
      exact Or.inl hC
    · rw [agree_swap]
      exact Or.inr ⟨_, h C hC E hE, rfl⟩

variable {L} (K : Semi X)

/-- One finite transition table per member; the test does not refer to R. -/
def Test (L K : Semi X) : Prop :=
  ∀ T ∈ L.sets, ∃ s : Set (Lang X), s.Finite ∧ T ∈ s ∧ s ⊆ L.sets ∧
    ∀ A ∈ s, ∀ a : X, ∃ B ∈ s, agree (leftQ [a] A) B ∈ K.sets

theorem test_iff : L.Test K ↔ L.sets ⊆ K.R := by
  constructor
  · intro h T hT
    obtain ⟨s, hs, ht, _, step⟩ := h T hT
    apply K.of_cover hs
    suffices ∀ u, ∀ A ∈ s, ∃ B ∈ s, K.EqMod (leftQ u A) B from fun u => this u T ht
    intro u
    induction u with
    | nil => exact fun A hA => ⟨A, hA, K.same A⟩
    | cons a u ih =>
      intro A hA
      obtain ⟨B, hB, e⟩ := step A hA a
      obtain ⟨C, hC, f⟩ := ih B hB
      exact ⟨C, hC, K.chain (K.shift u e) f⟩
  · intro h T hT
    obtain ⟨s, hs, ht, sub, cover⟩ := K.representatives (h hT)
    refine ⟨s, hs, ht, ?_, ?_⟩
    · intro A hA
      obtain ⟨u, rfl⟩ := sub hA
      exact L.divide u hT
    · intro A hA a
      obtain ⟨u, rfl⟩ := sub hA
      simpa only [leftQ_append, EqMod] using cover (u ++ [a])

section Transfer

variable [Finite X]

/-- The one-letter errors have a common finite set of representatives
for all their left quotients modulo K. -/
theorem error_cover (incl : L.sets ⊆ K.R) {T : Lang X} (hT : T ∈ L.R) :
    ∃ s t : Set (Lang X), s.Finite ∧ t.Finite ∧ T ∈ s ∧
    ∀ A ∈ s, ∀ a : X, ∃ B ∈ s, ∀ u, ∃ E ∈ t,
      K.EqMod (leftQ u (agree (leftQ [a] A) B)) E := by
  obtain ⟨s, hs, ht, sub, cover⟩ := L.representatives hT
  let _ := hs.fintype
  have step (p : s × X) : ∃ B ∈ s, L.EqMod (leftQ [p.2] p.1.val) B := by
    obtain ⟨u, hu⟩ := sub p.1.property
    rw [← hu, ← leftQ_append]
    exact cover _
  let next := fun p => (step p).choose
  let err := fun p : s × X => agree (leftQ [p.2] p.1.val) (next p)
  have good (p : s × X) : err p ∈ K.R := incl (step p).choose_spec.2
  let reps := fun p => (K.representatives (good p)).choose
  refine ⟨s, ⋃ p, reps p, hs, Set.finite_iUnion (fun p =>
    (K.representatives (good p)).choose_spec.1), ht, ?_⟩
  intro A hA a
  let p : s × X := (⟨A, hA⟩, a)
  refine ⟨next p, (step p).choose_spec.1, ?_⟩
  intro u
  obtain ⟨E, he, eq⟩ := (K.representatives (good p)).choose_spec.2.2.2 u
  exact ⟨E, Set.mem_iUnion.mpr ⟨p, he⟩, eq⟩

/-- The inclusion theorem. Induction removes the first letter, so the
remaining suffix acts on the one-letter error before it is accumulated. -/
theorem transfer : L.R ⊆ K.R ↔ L.sets ⊆ K.R := by
  refine ⟨fun h => Set.Subset.trans L.members h, ?_⟩
  intro incl T hT
  obtain ⟨s, t, hs, ht, hstart, step⟩ := error_cover (L := L) K incl hT
  obtain ⟨v, hv, hu, close⟩ := finite_hull ht
  have lift (u : List X) (A : Lang X) (hA : A ∈ s) :
      ∃ B ∈ s, ∃ F ∈ v, K.EqMod (leftQ u A) (agree B F) := by
    induction u generalizing A with
    | nil => exact ⟨A, hA, Set.univ, hu, by rw [agree_univ]; exact K.same A⟩
    | cons a u ih =>
      obtain ⟨B, hB, errors⟩ := step A hA a
      obtain ⟨E, hE, he⟩ := errors u
      obtain ⟨C, hC, F, hF, hf⟩ := ih B hB
      refine ⟨C, hC, agree F E, close F hF E hE, ?_⟩
      have h := K.pair hf he
      rw [leftQ_agree, agree_comm (leftQ u B), agree_cancel, agree_assoc] at h
      exact h
  apply K.of_cover ((hs.prod hv).image (fun p => agree p.1 p.2))
  intro u
  obtain ⟨B, hB, F, hF, e⟩ := lift u T hstart
  exact ⟨agree B F, ⟨(B, F), ⟨hB, hF⟩, rfl⟩, e⟩

/-- Question 3, semifilters: a test solely in terms of membership and finite tables. -/
theorem question3 : L.R = K.R ↔ L.Test K ∧ K.Test L := by
  rw [Set.Subset.antisymm_iff, transfer, transfer L, test_iff, test_iff]

end Transfer

/-- The smallest semifilter; its right congruence is ordinary Nerode equivalence. -/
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

def Regular (X : Type) : Set (Lang X) := (trivialSemi X).R

theorem nerode (T : Lang X) (u v : List X) :
    ((trivialSemi X).right T).r u v ↔ ∀ z, (u ++ z ∈ T ↔ v ++ z ∈ T) := by
  change agree (leftQ u T) (leftQ v T) = Set.univ ↔ _
  exact Set.eq_univ_iff_forall

theorem regular_subset [Finite X] (L : Semi X) : Regular X ⊆ L.R := by
  apply (transfer (L := trivialSemi X) L).mpr
  intro A hA
  have e : A = Set.univ := hA
  exact L.members (e.symm ▸ L.full)

/-- Question 2 for all left-quotient semifilters. -/
theorem question2 [Finite X] (L : Semi X) : L.R = Regular X ↔ L.sets ⊆ Regular X := by
  exact ⟨fun h => h ▸ L.members,
    fun h => Set.Subset.antisymm ((transfer (trivialSemi X)).mpr h) (regular_subset L)⟩

end Semi
end Prodinger

namespace Prodinger

private theorem sqrt_two_step_ne_int {d : ℕ} (hd : 0 < d) (m : ℤ) :
    (d : ℝ) * √2 ≠ (m : ℝ) := by
  intro h
  have hs : (d : ℝ) ^ 2 * 2 = (m : ℝ) ^ 2 := by
    rw [← h, mul_pow, Real.sq_sqrt (by norm_num)]
  have hz : (d : ℤ) ^ 2 * 2 = m ^ 2 := by exact_mod_cast hs
  have hn : d ^ 2 * 2 = m.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hz
  -- The exponent of 2 is odd on the left and even on the right.
  have hv := congrArg (fun t : ℕ => t.factorization 2) hn
  simp only [Nat.factorization_mul (pow_ne_zero 2 hd.ne') two_ne_zero, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul] at hv
  omega

-- Equal colors force every increment to be the even one of the two possible values.
private theorem floor_run {x y : ℝ} {K : ℕ}
    (h : ∀ k : ℕ, k ≤ K → (⌊y⌋ % 2 = 0 ↔ ⌊y + k * x⌋ % 2 = 0)) :
    ⌊y + K * x⌋ = ⌊y⌋ + (K : ℤ) * (⌊x⌋ + ⌊x⌋ % 2) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have prev := ih fun i hi => h i (hi.trans (Nat.le_succ k))
    have parity := (h k (Nat.le_succ k)).symm.trans (h _ le_rfl)
    have step : y + (k.succ : ℝ) * x = y + k * x + x := by
      rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
    rw [step] at parity ⊢
    rw [Nat.cast_succ, add_mul, one_mul]
    have dichotomy := Int.floor_add_eq_or (y + k * x) x
    omega

private theorem floor_parity_changes (x : ℝ) (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    ∃ K : ℕ, ∀ y : ℝ, ∃ k : ℕ, k ≤ K ∧ ¬ (⌊y⌋ % 2 = 0 ↔ ⌊y + k * x⌋ % 2 = 0) := by
  let m := ⌊x⌋ + ⌊x⌋ % 2
  obtain ⟨K, hK⟩ := Archimedean.arch (1 : ℝ) (abs_pos.mpr (sub_ne_zero.mpr (hx m)))
  rw [nsmul_eq_mul, ← abs_of_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K), ← abs_mul] at hK
  refine ⟨K, fun y => ?_⟩
  by_contra! h
  have heq : (⌊y + K * x⌋ : ℝ) = (⌊y⌋ : ℝ) + K * (m : ℝ) := by
    exact_mod_cast floor_run h
  apply (not_lt_of_ge hK)
  rw [mul_sub]
  refine abs_lt.mpr ⟨?_, ?_⟩
  · linarith only [heq, Int.lt_floor_add_one y, Int.floor_le (y + K * x)]
  · linarith only [heq, Int.floor_le y, Int.lt_floor_add_one (y + K * x)]

def evenBeatty : Set ℕ := {n | ⌊(n : ℝ) * √2⌋ % 2 = 0}

theorem universal_coloring : ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ n : ℕ,
    ∃ k : ℕ, k ≤ K ∧ ¬ (n ∈ evenBeatty ↔ n + k * d ∈ evenBeatty) := by
  intro d hd
  obtain ⟨K, hK⟩ := floor_parity_changes ((d : ℝ) * √2) (sqrt_two_step_ne_int hd)
  refine ⟨K, fun n => ?_⟩
  obtain ⟨k, hk, hdiff⟩ := hK ((n : ℝ) * √2)
  refine ⟨k, hk, ?_⟩
  simpa only [evenBeatty, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc]
    using hdiff

end Prodinger

namespace Prodinger.Semi

variable {X : Type}

def Tail (L : Semi X) (A : Lang X) : Prop :=
  ∃ n : ℕ, ∀ u : List X, n ≤ u.length → leftQ u A ∈ L.sets

private theorem finite_short_words [Finite X] (n : ℕ) :
    {u : List X | u.length < n}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := Set.finite_iUnion fun a : X => ih.image (List.cons a)
    apply (hs.insert []).subset
    intro u hu
    cases u with
    | nil => exact Set.mem_insert _ _
    | cons a u =>
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨a, u, Nat.lt_of_succ_lt_succ hu, rfl⟩)

theorem tail_mem [Finite X] (L : Semi X) (A : Lang X) (h : L.Tail A) : A ∈ L.R := by
  obtain ⟨n, hn⟩ := h
  have hs := (finite_short_words (X := X) n).image (fun u => leftQ u A)
  apply L.of_cover (hs.insert Set.univ)
  intro u
  rcases lt_or_ge u.length n with hu | hu
  · exact ⟨leftQ u A, Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩, L.same _⟩
  · exact ⟨Set.univ, Set.mem_insert _ _, by simpa [EqMod] using hn u hu⟩

theorem tail_trivial [Finite X] (L : Semi X) (hL : L.sets = {Set.univ}) (A : Lang X) :
    L.Tail A ↔ (Aᶜ : Set (List X)).Finite := by
  simp only [Tail, hL, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn⟩
    apply (finite_short_words (X := X) n).subset
    intro u hu
    apply Nat.lt_of_not_ge
    intro hnu
    have he : [] ∈ leftQ u A := by rw [hn u hnu]; exact Set.mem_univ _
    exact hu (by simpa [leftQ] using he)
  · intro h
    obtain ⟨n, hn⟩ := (h.image List.length).bddAbove
    refine ⟨n + 1, fun u hu => Set.eq_univ_of_forall fun v => ?_⟩
    change u ++ v ∈ A
    by_contra hv
    have hle : (u ++ v).length ≤ n := hn ⟨u ++ v, hv, rfl⟩
    rw [List.length_append] at hle
    exact Nat.not_le_of_gt hu (Nat.le_trans (Nat.le_add_right _ _) hle)

end Prodinger.Semi

namespace Prodinger.Semi

variable {X : Type}

def Ordinary (L : Semi X) : Prop :=
  (∀ {A B : Lang X}, A ∈ L.sets → A ⊆ B → B ∈ L.sets) ∧
  (∀ {A B : Lang X}, A ∈ L.sets → B ∈ L.sets → A ∩ B ∈ L.sets)

/-- A sufficiently long word has two nested prefixes in the same state. -/
private theorem color_prefix_loop {Y : Type} [Finite Y] (f : List X → Y) :
    ∃ n : ℕ, ∀ w : List X, n ≤ w.length →
      ∃ u v t : List X, 0 < v.length ∧ w = u ++ (v ++ t) ∧ f u = f (u ++ v) := by
  let _ := Fintype.ofFinite Y
  let n := Fintype.card Y
  refine ⟨n, ?_⟩
  intro w hw
  let g : Fin (n + 1) → Y := fun i => f (w.take i.val)
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (n + 1), i.val < j.val ∧ g i = g j := by
    obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_self n)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  have hj : j.val ≤ w.length := Nat.le_trans (Nat.le_of_lt_succ j.isLt) hw
  refine ⟨(w.take j.val).take i.val, (w.take j.val).drop i.val, w.drop j.val, ?_, ?_, ?_⟩
  · rw [List.length_drop, List.length_take_of_le hj]
    exact Nat.sub_pos_of_lt hij
  · rw [← List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.take_append_drop, List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
    exact he

private theorem color_inter (L : Semi X) (ho : L.Ordinary) (S : ℕ → Lang X)
    (h : ∀ k, S k ∈ L.sets) (K : ℕ) : {z | ∀ k ≤ K, z ∈ S k} ∈ L.sets := by
  induction K with
  | zero =>
    refine ho.1 (h 0) ?_
    intro z hz k hk
    exact Nat.eq_zero_of_le_zero hk ▸ hz
  | succ K ih =>
    refine ho.1 (ho.2 ih (h (K + 1))) ?_
    intro z hz k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hz.2
    · exact hz.1 k (Nat.le_of_lt_succ hlt)

/-- Pump both states together. Off A, their simultaneous agreement forces
the length color to be constant over the whole bounded progression. -/
private theorem color_loop_mem (L : Semi X) (ho : L.Ordinary) (A : Lang X) (C : Set ℕ)
    {u v : List X} {K : ℕ}
    (hK : ∀ n : ℕ, ∃ k : ℕ, k ≤ K ∧ ¬ (n ∈ C ↔ n + k * v.length ∈ C))
    (ha : (L.right A).r u (u ++ v))
    (hb : (L.right (A ∪ {w : List X | w.length ∈ C})).r u (u ++ v)) :
    leftQ u A ∈ L.sets := by
  let B := A ∪ {w : List X | w.length ∈ C}
  have pump (k : ℕ) : ∃ p : List X, p.length = u.length + k * v.length ∧
      (L.right A).r u p ∧ (L.right B).r u p := by
    induction k with
    | zero => exact ⟨u, by simp, L.same _, L.same _⟩
    | succ k ih =>
      obtain ⟨p, hp, pa, pb⟩ := ih
      refine ⟨p ++ v, ?_, L.chain ha (L.right_stable pa v), L.chain hb (L.right_stable pb v)⟩
      rw [List.length_append, hp, Nat.succ_mul, Nat.add_assoc]
  let S : ℕ → Lang X := fun k => {z | u ++ z ∉ A →
    (u.length + z.length ∈ C ↔ u.length + z.length + k * v.length ∈ C)}
  have hS (k : ℕ) : S k ∈ L.sets := by
    obtain ⟨p, hp, pa, pb⟩ := pump k
    refine ho.1 (ho.2 pa pb) ?_
    intro z hz hnot
    have ea : u ++ z ∈ A ↔ p ++ z ∈ A := hz.1
    have eb : (u ++ z ∈ A ∨ (u ++ z).length ∈ C) ↔
        (p ++ z ∈ A ∨ (p ++ z).length ∈ C) := hz.2
    have hnot' : p ++ z ∉ A := fun h => hnot (ea.mpr h)
    simpa only [hnot, hnot', false_or, List.length_append, hp,
      Nat.add_right_comm u.length (k * v.length) z.length] using eb
  refine ho.1 (color_inter L ho S hS K) ?_
  intro z hz
  change u ++ z ∈ A
  by_contra hnot
  obtain ⟨k, hk, hdiff⟩ := hK (u.length + z.length)
  exact hdiff (hz k hk hnot)

theorem color_tail (L : Semi X) (ho : L.Ordinary) (A : Lang X) (C : Set ℕ)
    (hc : ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ n : ℕ, ∃ k : ℕ, k ≤ K ∧ ¬ (n ∈ C ↔ n + k*d ∈ C))
    (ha : A ∈ L.R) (hb : A ∪ {w : List X | w.length ∈ C} ∈ L.R) : L.Tail A := by
  let B := A ∪ {w : List X | w.length ∈ C}
  let _ : Finite (Quotient (L.right A)) := ha
  let _ : Finite (Quotient (L.right B)) := hb
  let f := fun w => (Quotient.mk (L.right A) w, Quotient.mk (L.right B) w)
  obtain ⟨n, hn⟩ := color_prefix_loop f
  refine ⟨n, ?_⟩
  intro w hw
  obtain ⟨u, v, t, hv, rfl, he⟩ := hn w hw
  obtain ⟨K, hK⟩ := hc v.length hv
  have pa : (L.right A).r u (u ++ v) := Quotient.exact (congrArg Prod.fst he)
  have pb : (L.right B).r u (u ++ v) := Quotient.exact (congrArg Prod.snd he)
  rw [leftQ_append]
  exact L.divide (v ++ t) (color_loop_mem L ho A C hK pa pb)

end Prodinger.Semi

namespace Prodinger.Semi

variable {X : Type} [Finite X] {L K : Semi X}

/-- A single test language works simultaneously for every ordinary filter. -/
theorem two_language_test (P : Semi X) (hp : P.Ordinary) (A : Lang X) :
    P.Tail A ↔ A ∈ P.R ∧ A ∪ {w : List X | w.length ∈ evenBeatty} ∈ P.R := by
  constructor
  · intro h
    refine ⟨P.tail_mem A h, P.tail_mem _ ?_⟩
    obtain ⟨n, hn⟩ := h
    exact ⟨n, fun u hu => hp.1 (hn u hu) (fun _ hx => Or.inl hx)⟩
  · exact fun h => color_tail P hp A evenBeatty universal_coloring h.1 h.2

/-- The tail family can be recovered from R alone. -/
theorem recovery (ho : L.Ordinary) (A : Lang X) :
    L.Tail A ↔ ∀ B : Lang X, A ⊆ B → B ∈ L.R := by
  constructor
  · rintro ⟨n, hn⟩ B hB
    exact L.tail_mem B ⟨n, fun u hu => ho.1 (hn u hu) (fun z hz => hB hz)⟩
  · intro h
    exact (two_language_test L ho A).mpr ⟨h A (Set.Subset.refl A), h _ Set.subset_union_left⟩

/-- Ordinary filters have an intrinsic test with no auxiliary language classes. -/
theorem ordinary_transfer (hL : L.Ordinary) (hK : K.Ordinary) :
    L.R ⊆ K.R ↔ ∀ A ∈ L.sets, K.Tail A := by
  constructor
  · intro h A hA
    exact (recovery hK A).mpr (fun _ hB => h (L.members (hL.1 hA hB)))
  · exact fun h => (transfer K).mpr (fun A hA => K.tail_mem A (h A hA))

theorem question3_ordinary (hL : L.Ordinary) (hK : K.Ordinary) :
    L.R = K.R ↔ (∀ A ∈ L.sets, K.Tail A) ∧ (∀ B ∈ K.sets, L.Tail B) := by
  rw [Set.Subset.antisymm_iff, ordinary_transfer hL hK, ordinary_transfer hK hL]

theorem canonical_iff (hL : L.Ordinary) (hK : K.Ordinary) :
    L.R = K.R ↔ L.Tail = K.Tail := by
  constructor
  · intro h
    funext A
    exact propext (by rw [recovery hL, recovery hK, h])
  · intro h
    apply (question3_ordinary hL hK).mpr
    constructor
    · intro A hA
      rw [← h]
      exact ⟨0, fun u _ => L.divide u hA⟩
    · intro A hA
      rw [h]
      exact ⟨0, fun u _ => K.divide u hA⟩

theorem trivial_ordinary (X : Type) : (trivialSemi X).Ordinary := by
  constructor
  · intro A B hA hB
    have e : A = Set.univ := hA
    rw [e] at hB
    exact Set.Subset.antisymm (Set.subset_univ _) hB
  · intro A B hA hB
    have ea : A = Set.univ := hA
    have eb : B = Set.univ := hB
    change A ∩ B = Set.univ
    rw [ea, eb, Set.inter_self]

/-- Question 2 for ordinary filters: every member must be cofinite. -/
theorem question2_ordinary (hL : L.Ordinary) :
    L.R = Regular X ↔ ∀ A ∈ L.sets, (Aᶜ : Set (List X)).Finite := by
  have h := ordinary_transfer hL (trivial_ordinary X)
  simp only [tail_trivial (trivialSemi X) rfl] at h
  exact ⟨fun e => h.mp (le_of_eq e),
    fun q => Set.Subset.antisymm (h.mpr q) (regular_subset L)⟩

/-- A filter given just by the four axioms on p. 61 is a semifilter.
In particular, no properness assumption is made. -/
def ofFilter (S : Set (Lang X)) (full : Set.univ ∈ S)
    (up : ∀ {A B : Lang X}, A ∈ S → A ⊆ B → B ∈ S)
    (inter : ∀ {A B : Lang X}, A ∈ S → B ∈ S → A ∩ B ∈ S)
    (divide : ∀ (u : List X) {A}, A ∈ S → leftQ u A ∈ S) : Semi X where
  sets := S
  full := full
  divide := divide
  combine := fun ha hb => up (inter ha hb) fun _ hx => iff_of_true hx.1 hx.2

/-- The family R itself, with its induced semifilter structure. -/
def semiHull (L : Semi X) : Semi X where
  sets := L.R
  full := L.members L.full
  combine := by
    intro A B hA hB
    obtain ⟨s, hs, _, _, ca⟩ := L.representatives hA
    obtain ⟨t, ht, _, _, cb⟩ := L.representatives hB
    apply L.of_cover ((hs.prod ht).image (fun p => agree p.1 p.2))
    intro u
    obtain ⟨P, hP, e⟩ := ca u
    obtain ⟨Q, hQ, f⟩ := cb u
    exact ⟨agree P Q, ⟨(P, Q), ⟨hP, hQ⟩, rfl⟩, L.pair e f⟩
  divide := by
    intro u A hA
    obtain ⟨s, hs, _, _, cover⟩ := L.representatives hA
    apply L.of_cover hs
    intro v
    rw [← leftQ_append]
    exact cover _

theorem greatest_semi (L : Semi X) :
    L.semiHull.R = L.R ∧ ∀ K : Semi X, K.R = L.R → K.sets ⊆ L.semiHull.sets := by
  constructor
  · exact Set.Subset.antisymm ((transfer L).mpr (Set.Subset.refl L.R)) L.semiHull.members
  · intro K h
    change K.sets ⊆ L.R
    rw [← h]
    exact K.members

def tailHull (L : Semi X) : Semi X where
  sets := {A | L.Tail A}
  full := ⟨0, fun u _ => L.divide u L.full⟩
  combine := by
    rintro A B ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun u hu => ?_⟩
    exact L.combine (hn u (max_le_iff.mp hu).1) (hm u (max_le_iff.mp hu).2)
  divide := by
    rintro u A ⟨n, hn⟩
    refine ⟨n, fun v hv => ?_⟩
    rw [← leftQ_append]
    exact hn _ (by rw [List.length_append]; omega)

omit [Finite X] in
theorem tail_ordinary (ho : L.Ordinary) : L.tailHull.Ordinary := by
  constructor
  · rintro A B ⟨n, hn⟩ h
    exact ⟨n, fun u hu => ho.1 (hn u hu) (fun _ hz => h hz)⟩
  · rintro A B ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun u hu => ?_⟩
    exact ho.2 (hn u (max_le_iff.mp hu).1) (hm u (max_le_iff.mp hu).2)

theorem greatest_ordinary (ho : L.Ordinary) :
    L.tailHull.Ordinary ∧ L.tailHull.R = L.R ∧
    ∀ K : Semi X, K.Ordinary → K.R = L.R → K.sets ⊆ L.tailHull.sets := by
  refine ⟨tail_ordinary ho, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · exact (transfer L).mpr fun A hA => L.tail_mem A hA
    · exact (transfer L.tailHull).mpr fun _ hA =>
        L.tailHull.members ⟨0, fun u _ => L.divide u hA⟩
  · intro K hk h
    exact fun _ => (ordinary_transfer hk ho).mp (le_of_eq h) _

/-- Example for question 2: all languages containing every word of length at least n. -/
def threshold (X : Type) (n : ℕ) : Semi X where
  sets := {A | ∀ w : List X, n ≤ w.length → w ∈ A}
  full := fun _ _ => Set.mem_univ _
  combine := fun ha hb w hw => iff_of_true (ha w hw) (hb w hw)
  divide := fun u _ ha w hw => ha (u ++ w) (by rw [List.length_append]; omega)

omit [Finite X] in
theorem threshold_ordinary (X : Type) (n : ℕ) : (threshold X n).Ordinary := by
  constructor
  · exact fun ha h w hw => h (ha w hw)
  · exact fun ha hb w hw => ⟨ha w hw, hb w hw⟩

theorem threshold_regular (n : ℕ) : (threshold X n).R = Regular X := by
  apply (question2_ordinary (threshold_ordinary X n)).mpr
  intro A hA
  exact (finite_short_words n).subset (fun w hw => Nat.lt_of_not_ge fun h => hw (hA w h))

/-- Left ideals in the free monoid are closed under adding arbitrary prefixes. -/
def PrefixStable (S : Lang X) : Prop := ∀ u : List X, ∀ z ∈ S, u ++ z ∈ S

def principal (S : Lang X) (hS : PrefixStable S) : Semi X :=
  ofFilter {A | S ⊆ A} (Set.subset_univ S)
    (fun h h' => Set.Subset.trans h h')
    (fun h h' => Set.subset_inter h h')
    (fun u _ h z hz => h (hS u z hz))

omit [Finite X] in
theorem principal_ordinary {S : Lang X} (hS : PrefixStable S) : (principal S hS).Ordinary :=
  ⟨fun h h' => Set.Subset.trans h h', fun h h' => Set.subset_inter h h'⟩

def EventuallyInside (T S : Lang X) : Prop :=
  ∃ n : ℕ, ∀ u : List X, n ≤ u.length → ∀ z ∈ T, u ++ z ∈ S

theorem principal_transfer {S T : Lang X} (hS : PrefixStable S) (hT : PrefixStable T) :
    (principal S hS).R ⊆ (principal T hT).R ↔ EventuallyInside T S := by
  rw [ordinary_transfer (principal_ordinary hS) (principal_ordinary hT)]
  constructor
  · exact fun h => h S (Set.Subset.refl S)
  · rintro ⟨n, hn⟩ A hA
    exact ⟨n, fun u hu z hz => hA (hn u hu z hz)⟩

theorem principal_iff {S T : Lang X} (hS : PrefixStable S) (hT : PrefixStable T) :
    (principal S hS).R = (principal T hT).R ↔
      EventuallyInside T S ∧ EventuallyInside S T := by
  rw [Set.Subset.antisymm_iff, principal_transfer hS hT, principal_transfer hT hS]

end Prodinger.Semi

namespace Prodinger.Semi

open Filter in
/-- The uniform change bound in `color_tail` is necessary even over a unary alphabet. -/
theorem color_tail_converse (C : Set ℕ)
    (test : ∀ L : Semi Unit, L.Ordinary → ∀ A : Lang Unit,
      A ∈ L.R → A ∪ {w : List Unit | w.length ∈ C} ∈ L.R → L.Tail A) :
    ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ n : ℕ, ∃ k : ℕ, k ≤ K ∧ ¬ (n ∈ C ↔ n + k*d ∈ C) := by
  intro d hd
  by_contra! h
  choose n hn using h
  -- Fix the residue of the starts, but allow their colors to vary.
  obtain ⟨r, hr⟩ : ∃ r : Fin d, ∃ᶠ i in atTop, n i % d = r.val :=
    frequently_exists.mp (Frequently.of_forall fun i => ⟨⟨_, Nat.mod_lt (n i) hd⟩, rfl⟩)
  choose j hj hjr using frequently_atTop.mp hr
  let z (i : ℕ) := List.replicate (n (j i)) ()
  let S : Set (Lang Unit) := {T | ∀ w : List Unit, ∀ᶠ i in atTop, w ++ z i ∈ T}
  have up {T U : Lang Unit} (ht : T ∈ S) (htu : T ⊆ U) : U ∈ S :=
    fun w => (ht w).mono fun _ hw => htu hw
  have inter {T U : Lang Unit} (ht : T ∈ S) (hu : U ∈ S) : T ∩ U ∈ S :=
    fun w => (ht w).and (hu w)
  let L := ofFilter S (fun _ => Eventually.of_forall fun _ => Set.mem_univ _) @up @inter
    (fun u _ ht w => by simpa only [leftQ, Set.mem_ofPred_eq, List.append_assoc] using ht (u ++ w))
  let A : Lang Unit := {w | w.length % d ≠ r.val}
  have mark (w : List Unit) (i : ℕ) : w ++ z i ∈ A ↔ w.length % d ≠ 0 := by
    simp only [A, Set.mem_ofPred_eq, z, List.length_append, List.length_replicate, ← hjr i]
    exact not_congr (Nat.add_modEq_right_iff.trans Nat.dvd_iff_mod_eq_zero)
  -- For either language, equal prefix residues give the same right class.
  have mem (T : Lang Unit) (p : ℕ → Prop)
      (ht : ∀ w : List Unit, ∀ᶠ i in atTop, w ++ z i ∈ T ↔ w.length % d ≠ 0 ∨ p i) :
      T ∈ L.R := by
    apply Finite.of_injective fun q : Quotient (L.right T) =>
      (⟨q.out.length % d, Nat.mod_lt _ hd⟩ : Fin d)
    intro a b e
    have eq : a.out.length % d = b.out.length % d := congrArg Fin.val e
    refine a.out_eq.symm.trans ((Quotient.sound (s := L.right T) ?_).trans b.out_eq)
    intro w
    filter_upwards [ht (a.out ++ w), ht (b.out ++ w)] with i ha hb
    change a.out ++ (w ++ z i) ∈ T ↔ b.out ++ (w ++ z i) ∈ T
    rw [← List.append_assoc, ← List.append_assoc, ha, hb, List.length_append,
      List.length_append, Nat.add_mod_eq_add_mod_right w.length eq]
  have ha : A ∈ L.R := mem A (fun _ => False) fun w =>
    Eventually.of_forall fun i => by simpa only [or_false] using mark w i
  have hb : A ∪ {w : List Unit | w.length ∈ C} ∈ L.R := by
    apply mem _ (fun i => n (j i) ∈ C)
    intro w
    filter_upwards [eventually_ge_atTop (w.length / d)] with i hi
    rw [Set.mem_union, mark, Set.mem_ofPred_eq, List.length_append]
    by_cases hw : w.length % d = 0
    · have he := hn (j i) (w.length / d) (hi.trans (hj i))
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw), Nat.add_comm] at he
      simp only [z, List.length_replicate, he]
    · exact iff_of_true (.inl hw) (.inl hw)
  obtain ⟨m, hm⟩ := test L ⟨@up, @inter⟩ A ha hb
  have hq := hm (List.replicate (m*d) ()) (by simpa using Nat.le_mul_of_pos_right m hd)
  obtain ⟨i, hi⟩ := (hq []).exists
  exact (mark _ i).mp hi (by simp)

end Prodinger.Semi

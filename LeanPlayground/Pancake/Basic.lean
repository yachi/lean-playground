module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Pancake sorting: one flip fixes at most one join

Claims from the YouTube short *10 pancakes 1 spatula* (Algo Mind, 2026-12-07,
<https://youtube.com/shorts/BVJbm50gFyM>). A stack of pancakes of different sizes is sorted when
the smallest is on top and the biggest is at the bottom. The only move is a *flip*: slide the
spatula under the top `k` pancakes and turn them over.

We model a stack as a list `l` of sizes, top first, that is a permutation of `0, 1, …, n - 1`.
The plate counts as a pancake of size `n` under the stack. `flip k l` reverses the top `k`.

* **The simple way** (`exists_flips_le`): bring the biggest pancake to the top, flip the whole
  stack so it lands at the bottom, and repeat on the rest. Any stack of `n ≥ 2` pancakes is sorted
  in at most `2n - 3` flips, each flipping at most `n` pancakes. For `n = 10` this is the video's
  `17` (`exists_flips_le_seventeen`).
* **The lower bound** (`breaks_le_length_of_applyFlips_eq`). A *join* between two touching
  pancakes (or the bottom pancake and the plate) is *bad* if their sizes are not consecutive.
  A flip only changes the join at the spatula (`breaks_le_breaks_flip_add_one`,
  `breaks_flip_le_breaks_add_one`), so it fixes at most one bad join, and a sorted stack has no
  bad joins. So a stack with `b` bad joins needs at least `b` flips. Conversely, no bad joins
  means sorted (`eq_range_of_breaks_eq_zero`).
* **The video's examples.** A ten-pancake stack with `9` bad joins sorted in `9` flips by the
  "put the top pancake on the next size up" rule (`example_kind_stack`), so `9` is optimal
  there; and a ten-pancake stack with all `10` joins bad (`example_ten_bad_joins`), which needs
  at least `10` flips. In general, for even `n ≥ 4` odd sizes over even sizes needs `≥ n` flips
  (`exists_stack_needs_n_flips`); for `100` pancakes the worst case lies in `[100, 197]`
  (`hundred_pancakes`).

The video also mentions that the exact worst case for `100` pancakes is unknown, and the
Gates–Papadimitriou bound `(5n + 5)/3` (1979); these are not formalized.
-/

namespace Pancake

/-- Two sizes are consecutive. -/
def Adj (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

instance : DecidableRel Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma adj_comm (a b : ℕ) : Adj a b ↔ Adj b a := Or.comm

/-- The cost of one join: `0` if good, `1` if bad. -/
def joinCost (a b : ℕ) : ℕ := if Adj a b then 0 else 1

lemma joinCost_le_one (a b : ℕ) : joinCost a b ≤ 1 := by
  unfold joinCost; split_ifs <;> omega

lemma joinCost_comm (a b : ℕ) : joinCost a b = joinCost b a := by
  simp only [joinCost, adj_comm a b]

/-- The number of bad joins in a list of sizes. -/
def badJoins : List ℕ → ℕ
  | a :: b :: t => joinCost a b + badJoins (b :: t)
  | _ => 0

/-- Bad joins of a stack, counting the join between the bottom pancake and the plate. -/
def breaks (l : List ℕ) : ℕ := badJoins (l ++ [l.length])

/-- Slide the spatula under the top `k` pancakes and flip them. -/
def flip (k : ℕ) (l : List ℕ) : List ℕ := (l.take k).reverse ++ l.drop k

/-- Apply a list of flips, first one first. -/
def applyFlips (ks : List ℕ) (l : List ℕ) : List ℕ := ks.foldl (fun s k => flip k s) l

@[simp] lemma applyFlips_nil (l : List ℕ) : applyFlips [] l = l := rfl

@[simp] lemma applyFlips_cons (k : ℕ) (ks l : List ℕ) :
    applyFlips (k :: ks) l = applyFlips ks (flip k l) := rfl

@[simp] lemma length_flip (k : ℕ) (l : List ℕ) : (flip k l).length = l.length := by
  simp only [flip, List.length_append, List.length_reverse, List.length_take, List.length_drop]
  omega

lemma flip_perm (k : ℕ) (l : List ℕ) : (flip k l).Perm l := by
  have := (List.reverse_perm (l.take k)).append_right (l.drop k)
  simpa [flip, List.take_append_drop] using this

/-! ### Counting bad joins -/

lemma badJoins_cons_append (x y : ℕ) (X Y : List ℕ) :
    badJoins (x :: X ++ y :: Y) = badJoins (x :: X) + joinCost (X.getLastD x) y +
      badJoins (y :: Y) := by
  induction X generalizing x with
  | nil => simp [badJoins]
  | cons x' X ih =>
    simp only [List.cons_append, badJoins] at ih ⊢
    rw [ih x', List.getLastD_cons]
    omega

/-- Bad joins of `A ++ B` = bad joins of `A` + the join in the middle + bad joins of `B`. -/
lemma badJoins_append {A B : List ℕ} (hA : A ≠ []) (hB : B ≠ []) :
    badJoins (A ++ B) = badJoins A + joinCost (A.getLast hA) (B.head hB) + badJoins B := by
  obtain ⟨x, X, rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨y, Y, rfl⟩ := List.exists_cons_of_ne_nil hB
  rw [badJoins_cons_append]
  simp [List.getLast_eq_getLastD]

lemma badJoins_concat {A : List ℕ} (hA : A ≠ []) (a : ℕ) :
    badJoins (A ++ [a]) = badJoins A + joinCost (A.getLast hA) a := by
  rw [badJoins_append hA (List.cons_ne_nil a [])]
  simp [badJoins]

/-- Turning a stack upside down keeps its joins. -/
lemma badJoins_reverse (l : List ℕ) : badJoins l.reverse = badJoins l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      have hne : (b :: t).reverse ≠ [] := by simp
      rw [List.reverse_cons, badJoins_concat hne, ih, List.getLast_reverse]
      simp [badJoins, joinCost_comm]
      omega

lemma badJoins_range' (s n : ℕ) : badJoins (List.range' s n) = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.range'_succ, List.range'_succ, badJoins, ← List.range'_succ, ih]
      simp [joinCost, show Adj s (s + 1) from Or.inl rfl]

/-- A sorted stack has no bad joins. -/
@[simp] lemma breaks_range (n : ℕ) : breaks (List.range n) = 0 := by
  rw [breaks, List.length_range, ← List.range_succ, List.range_eq_range']
  exact badJoins_range' 0 _

/-! ### A flip changes only the join it cuts -/

/-- The two counts `badJoins (A.reverse ++ B)` and `badJoins (A ++ B)` differ only in the middle
join. -/
lemma badJoins_reverse_append {A B : List ℕ} (hA : A ≠ []) (hB : B ≠ []) :
    badJoins (A.reverse ++ B) = badJoins A + joinCost (A.head hA) (B.head hB) + badJoins B := by
  rw [badJoins_append (by simpa using hA) hB, badJoins_reverse, List.getLast_reverse]

lemma breaks_flip_aux (k : ℕ) (l : List ℕ) :
    breaks (flip k l) ≤ breaks l + 1 ∧ breaks l ≤ breaks (flip k l) + 1 := by
  unfold breaks
  rw [length_flip]
  have hsplit : l ++ [l.length] = l.take k ++ (l.drop k ++ [l.length]) := by
    rw [← List.append_assoc, List.take_append_drop]
  have hflip : flip k l ++ [l.length] = (l.take k).reverse ++ (l.drop k ++ [l.length]) := by
    simp [flip]
  rw [hsplit, hflip]
  by_cases hA : l.take k = []
  · simp [hA]
  have hB : l.drop k ++ [l.length] ≠ [] := by simp
  rw [badJoins_append hA hB, badJoins_reverse_append hA hB]
  have := joinCost_le_one ((l.take k).getLast hA) ((l.drop k ++ [l.length]).head hB)
  have := joinCost_le_one ((l.take k).head hA) ((l.drop k ++ [l.length]).head hB)
  omega

/-- A flip creates at most one bad join. -/
lemma breaks_flip_le_breaks_add_one (k : ℕ) (l : List ℕ) : breaks (flip k l) ≤ breaks l + 1 :=
  (breaks_flip_aux k l).1

/-- A flip fixes at most one bad join. -/
lemma breaks_le_breaks_flip_add_one (k : ℕ) (l : List ℕ) : breaks l ≤ breaks (flip k l) + 1 :=
  (breaks_flip_aux k l).2

lemma breaks_le_breaks_applyFlips_add_length (ks l : List ℕ) :
    breaks l ≤ breaks (applyFlips ks l) + ks.length := by
  induction ks generalizing l with
  | nil => simp
  | cons k ks ih =>
    have := ih (flip k l)
    have := breaks_le_breaks_flip_add_one k l
    simp only [applyFlips_cons, List.length_cons]
    omega

/-- **Lower bound.** Any sequence of flips that sorts a stack is at least as long as the number of
bad joins of the stack. -/
theorem breaks_le_length_of_applyFlips_eq {n : ℕ} {ks l : List ℕ}
    (h : applyFlips ks l = List.range n) : breaks l ≤ ks.length := by
  have := breaks_le_breaks_applyFlips_add_length ks l
  rwa [h, breaks_range, zero_add] at this

/-- No bad joins means sorted. -/
theorem eq_range_of_breaks_eq_zero {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n))
    (h : breaks l = 0) : l = List.range n := by
  induction n generalizing l with
  | zero => simpa using hl
  | succ n ih =>
    have hlen : l.length = n + 1 := by simpa using hl.length_eq
    rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
    · simp at hlen
    simp only [List.concat_eq_append] at *
    have hl'len : l'.length = n := by simpa using hlen
    have hne : l' ++ [z] ≠ [] := by simp
    have h0 := h
    rw [breaks, hlen, badJoins_concat hne] at h0
    simp only [Nat.add_eq_zero_iff] at h0
    have hz1 : joinCost z (n + 1) = 0 := by simpa using h0.2
    have hzmem : z ∈ List.range (n + 1) := hl.subset (by simp)
    have hz : z = n := by
      simp only [List.mem_range] at hzmem
      by_cases hc : Adj z (n + 1)
      · rcases hc with hc | hc <;> omega
      · simp [joinCost, hc] at hz1
    subst hz
    have hp : l'.Perm (List.range z) := by
      rw [List.range_succ] at hl
      exact List.perm_append_right_iff _ |>.mp hl
    have hb : breaks l' = 0 := by
      rw [breaks, hl'len]
      exact h0.1
    rw [ih hp hb, List.range_succ]

/-! ### The simple way: `2n - 3` flips -/

lemma flip_append_of_le {k : ℕ} {A : List ℕ} (B : List ℕ) (hk : k ≤ A.length) :
    flip k (A ++ B) = flip k A ++ B := by
  simp [flip, List.take_append_of_le_length hk, List.drop_append_of_le_length hk]

lemma applyFlips_append {ks A : List ℕ} (B : List ℕ) (hks : ∀ k ∈ ks, k ≤ A.length) :
    applyFlips ks (A ++ B) = applyFlips ks A ++ B := by
  induction ks generalizing A with
  | nil => rfl
  | cons k ks ih =>
    simp only [applyFlips_cons]
    rw [flip_append_of_le B (hks k (by simp)), ih]
    intro k' hk'
    rw [length_flip]
    exact hks k' (by simp [hk'])

/-- **The simple way.** Every stack of `n ≥ 2` pancakes can be sorted with at most `2n - 3`
flips, each turning over at most `n` pancakes. -/
theorem exists_flips_le {n : ℕ} (hn : 2 ≤ n) {l : List ℕ} (hl : l.Perm (List.range n)) :
    ∃ ks : List ℕ, ks.length ≤ 2 * n - 3 ∧ (∀ k ∈ ks, k ≤ n) ∧
      applyFlips ks l = List.range n := by
  induction n, hn using Nat.le_induction generalizing l with
  | base =>
    have hlen : l.length = 2 := by simpa using hl.length_eq
    obtain ⟨a, b, rfl⟩ : ∃ a b, l = [a, b] := by
      match l, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have ha : a < 2 := by simpa using hl.subset (by simp : a ∈ [a, b])
    have hb : b < 2 := by simpa using hl.subset (by simp : b ∈ [a, b])
    have hab : a ≠ b := by
      have := hl.nodup_iff.mpr (List.nodup_range)
      simpa using this
    interval_cases a <;> interval_cases b
    · exact absurd rfl hab
    · exact ⟨[], by simp, by simp, by decide⟩
    · exact ⟨[2], by simp, by simp, by decide⟩
    · exact absurd rfl hab
  | succ n hn ih =>
    -- bring the biggest pancake `n` to the top, then flip it to the bottom
    have hmem : n ∈ l := hl.symm.subset (by simp)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hmem
    have hlen : s.length + t.length = n := by have := hl.length_eq; simp at this; omega
    have h1 : flip (s.length + 1) (s ++ n :: t) = n :: (s.reverse ++ t) := by
      have e : s ++ n :: t = (s ++ [n]) ++ t := by simp
      have hl' : (s ++ [n]).length = s.length + 1 := by simp
      rw [e, flip, List.take_left' hl', List.drop_left' hl']
      simp
    have h2 : flip (n + 1) (n :: (s.reverse ++ t)) = (t.reverse ++ s) ++ [n] := by
      have : (n :: (s.reverse ++ t)).length ≤ n + 1 := by simp; omega
      simp [flip, List.take_of_length_le this, List.drop_of_length_le this]
    have hp : (t.reverse ++ s).Perm (List.range n) := by
      have e1 : (s ++ n :: t).Perm (n :: (s ++ t)) := List.perm_middle
      have e2 : (List.range (n + 1)).Perm (n :: List.range n) := by
        rw [List.range_succ]; exact List.perm_append_singleton _ _
      have e3 : (s ++ t).Perm (List.range n) :=
        (List.perm_cons n).mp (e1.symm.trans (hl.trans e2))
      have e4 : (t.reverse ++ s).Perm (s ++ t) :=
        ((List.reverse_perm t).append_right s).trans (List.perm_append_comm)
      exact e4.trans e3
    obtain ⟨ks, hks, hkn, hsort⟩ := ih hp
    refine ⟨(s.length + 1) :: (n + 1) :: ks, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | rfl | hk
      · omega
      · rfl
      · exact (hkn k hk).trans (Nat.le_succ n)
    · have hle : ∀ k ∈ ks, k ≤ (t.reverse ++ s).length := by
        intro k hk; simpa [hlen, Nat.add_comm] using hkn k hk
      simp only [applyFlips_cons]
      rw [h1, h2, applyFlips_append [n] hle, hsort, List.range_succ]

/-- For ten pancakes the simple way takes at most `17` flips. -/
theorem exists_flips_le_seventeen {l : List ℕ} (hl : l.Perm (List.range 10)) :
    ∃ ks : List ℕ, ks.length ≤ 17 ∧ applyFlips ks l = List.range 10 := by
  obtain ⟨ks, h1, -, h2⟩ := exists_flips_le (by norm_num) hl
  exact ⟨ks, h1, h2⟩

/-! ### The video's examples (sizes `0, …, 9` stand for the video's `1, …, 10`) -/

/-- A "kind" stack: top pancake `4` (the video's `5`), with `9` bad joins. -/
def kindStack : List ℕ := [4, 2, 7, 1, 5, 0, 6, 9, 8, 3]

/-- The kind stack has `9` bad joins and is sorted in `9` flips, each one putting the top
pancake onto the next size up. So `9` flips is optimal for it. -/
theorem example_kind_stack :
    breaks kindStack = 9 ∧ applyFlips [9, 6, 7, 3, 10, 2, 4, 5, 6] kindStack = List.range 10 ∧
      ∀ ks : List ℕ, applyFlips ks kindStack = List.range 10 → 9 ≤ ks.length := by
  refine ⟨by decide, by decide, fun ks h => ?_⟩
  have := breaks_le_length_of_applyFlips_eq h
  rwa [show breaks kindStack = 9 by decide] at this

/-- Odd sizes over even sizes: all `10` joins (including the plate) are bad, so this stack
needs at least `10` flips. -/
theorem example_ten_bad_joins :
    breaks [1, 3, 5, 7, 9, 0, 2, 4, 6, 8] = 10 ∧
      ∀ ks : List ℕ, applyFlips ks [1, 3, 5, 7, 9, 0, 2, 4, 6, 8] = List.range 10 →
        10 ≤ ks.length := by
  refine ⟨by decide, fun ks h => ?_⟩
  have := breaks_le_length_of_applyFlips_eq h
  rwa [show breaks [1, 3, 5, 7, 9, 0, 2, 4, 6, 8] = 10 by decide] at this

/-! ### `n` flips are sometimes needed -/

lemma badJoins_range'_two (s k : ℕ) : badJoins (List.range' s (k + 1) 2) = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.range'_succ, badJoins, ← List.range'_succ, ih (s + 2)]
    have : joinCost s (s + 2) = 1 := by simp [joinCost, Adj]; omega
    omega

/-- Odd sizes over even sizes: `1, 3, …, n - 1, 0, 2, …, n - 2` for even `n`. -/
def oddsOverEvens (m : ℕ) : List ℕ := List.range' 1 m 2 ++ List.range' 0 m 2

lemma oddsOverEvens_perm (m : ℕ) : (oddsOverEvens m).Perm (List.range (2 * m)) := by
  have hnd : (oddsOverEvens m).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range' 2 (by norm_num),
      List.nodup_range' 2 (by norm_num), ?_⟩
    intro a ha b hb
    simp only [List.mem_range'] at ha hb
    omega
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x => ?_
  simp only [oddsOverEvens, List.mem_append, List.mem_range', List.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
  · intro hx
    by_cases h : x % 2 = 0
    · exact Or.inr ⟨x / 2, by omega, by omega⟩
    · exact Or.inl ⟨x / 2, by omega, by omega⟩

/-- For `n = 2m ≥ 4`, odd sizes over even sizes has all `n` joins bad. -/
theorem breaks_oddsOverEvens (k : ℕ) : breaks (oddsOverEvens (k + 2)) = 2 * (k + 2) := by
  have hlen : (oddsOverEvens (k + 2)).length = 2 * (k + 2) := by
    simp [oddsOverEvens]; omega
  rw [breaks, hlen, oddsOverEvens, List.append_assoc]
  have hA : List.range' 1 (k + 2) 2 ≠ [] := by simp
  have hB : List.range' 0 (k + 2) 2 ++ [2 * (k + 2)] ≠ [] := by simp
  rw [badJoins_append hA hB]
  have hE : List.range' 0 (k + 2) 2 ≠ [] := by simp
  rw [badJoins_concat hE, badJoins_range'_two, badJoins_range'_two]
  have h1 : (List.range' 1 (k + 2) 2).getLast hA = 2 * k + 3 := by
    rw [List.getLast_eq_getElem]; simp; omega
  have h2 : (List.range' 0 (k + 2) 2 ++ [2 * (k + 2)]).head hB = 0 := by
    simp [List.range'_succ]
  have h3 : (List.range' 0 (k + 2) 2).getLast hE = 2 * k + 2 := by
    rw [List.getLast_eq_getElem]; simp; omega
  rw [h1, h2, h3]
  have : joinCost (2 * k + 3) 0 = 1 := by simp [joinCost, Adj]
  have : joinCost (2 * k + 2) (2 * (k + 2)) = 1 := by simp [joinCost, Adj]; omega
  omega

/-- **`n` flips are sometimes needed.** For every even `n ≥ 4` there is a stack of `n` pancakes
that no sequence of fewer than `n` flips sorts. (For `n = 100`: at least `100` flips; the best
known lower bound is `15n/14`, Heydari–Sudborough 1997.) -/
theorem exists_stack_needs_n_flips {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧
      ∀ ks : List ℕ, applyFlips ks l = List.range n → n ≤ ks.length := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨oddsOverEvens (k + 2), by simpa [two_mul] using oddsOverEvens_perm (k + 2),
    fun ks h => ?_⟩
  have := breaks_le_length_of_applyFlips_eq h
  rw [breaks_oddsOverEvens] at this
  omega

/-- For `100` pancakes: some stack needs at least `100` flips, and every stack can be sorted in
at most `197` flips by the simple way. -/
theorem hundred_pancakes :
    (∃ l : List ℕ, l.Perm (List.range 100) ∧
      ∀ ks : List ℕ, applyFlips ks l = List.range 100 → 100 ≤ ks.length) ∧
    ∀ l : List ℕ, l.Perm (List.range 100) →
      ∃ ks : List ℕ, ks.length ≤ 197 ∧ applyFlips ks l = List.range 100 := by
  refine ⟨exists_stack_needs_n_flips (by norm_num) ⟨50, rfl⟩, fun l hl => ?_⟩
  obtain ⟨ks, h1, -, h2⟩ := exists_flips_le (by norm_num) hl
  exact ⟨ks, h1, h2⟩

end Pancake

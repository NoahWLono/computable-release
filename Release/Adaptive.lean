import Release.Protocol
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! Optimal binary distinguishing with the complete transcript, including
the key on a successful submission. The two messages and strategy are fixed
before a uniform challenge bit and a fresh independent uniform pad are drawn. -/

namespace Release.Adaptive

structure Experiment (W : Type u) (n : Nat) where
  accept : W → Bool
  ask : BitVec n → List W → Option W
  budget : Nat

abbrev View (W : Type u) (n : Nat) := BitVec n × Prefix W × Option (BitVec n)

def history (e : Experiment W n) (c : BitVec n) : Prefix W :=
  trace e.accept e.ask c e.budget []

def grants (e : Experiment W n) (c : BitVec n) : Bool := (history e c).accepted.isSome

/-- Actual observation for a uniform pad experiment. -/
def fullView (e : Experiment W n) (m k : BitVec n) : View W n :=
  let c := mask m k
  (c, runSession e.accept e.ask e.budget c k)

theorem fullView_at_cipher (e : Experiment W n) (m c : BitVec n) :
    fullView e m (mask m c) = (c, history e c, releasePad (grants e c) (mask m c)) := by
  simp [fullView, runSession, history, grants]

/-- Sum once over every n-bit word via its finite numerical encoding. -/
def total {n : Nat} (f : BitVec n → Nat) := ∑ i : Fin (2 ^ n), f (BitVec.ofFin i)

/-- Reindex uniform pads by uniform ciphertexts for any fixed message. -/
theorem total_mask {n} (m : BitVec n) (f : BitVec n → Nat) :
    total (fun k => f (mask m k)) = total f := by
  let shift (i : Fin (2 ^ n)) := (mask m (BitVec.ofFin i)).toFin
  have involution (i : Fin (2 ^ n)) : shift (shift i) = i := by simp [shift]
  let perm : Equiv.Perm (Fin (2 ^ n)) := ⟨shift, shift, involution, involution⟩
  exact Equiv.sum_comp perm fun i => f (BitVec.ofFin i)

def hit (e : Experiment W n) (guess : View W n → Bool) (b : Bool) (m k : BitVec n) : Nat :=
  if guess (fullView e m k) = b then 1 else 0

/-- Number of correct guesses in the actual challenge-bit and pad experiment. -/
def wins (e : Experiment W n) (m₀ m₁ : BitVec n) (guess : View W n → Bool) : Nat :=
  total (hit e guess false m₀) + total (hit e guess true m₁)

def winsAt (e : Experiment W n) (m₀ m₁ : BitVec n) (guess : View W n → Bool)
    (c : BitVec n) : Nat :=
  hit e guess false m₀ (mask m₀ c) + hit e guess true m₁ (mask m₁ c)

theorem wins_by_cipher (e : Experiment W n) (m₀ m₁ : BitVec n) (guess : View W n → Bool) :
    wins e m₀ m₁ guess = total (winsAt e m₀ m₁ guess) := by
  unfold wins
  rw [← total_mask m₀ (hit e guess false m₀), ← total_mask m₁ (hit e guess true m₁)]
  simp [total, winsAt, Finset.sum_add_distrib]

def capacity (e : Experiment W n) (c : BitVec n) : Nat := 1 + if grants e c then 1 else 0

theorem winsAt_le (e : Experiment W n) (m₀ m₁ : BitVec n) (guess : View W n → Bool)
    (c : BitVec n) : winsAt e m₀ m₁ guess c ≤ capacity e c := by
  simp only [winsAt, hit, fullView_at_cipher, capacity]
  cases h : grants e c with
  | false =>
    simp only [releasePad, Bool.false_eq_true, if_false]
    cases guess (c, history e c, none) <;> decide
  | true =>
    simp only [releasePad, if_true]
    split <;> split <;> decide

/-- Guess the first challenge on a denial. Decode on a grant and compare against
the second challenge message. -/
def readChallenge (m₁ : BitVec n) (v : View W n) : Bool :=
  match v.2.2 with
  | none => false
  | some k => decide (mask v.1 k = m₁)

theorem mask_key_at_cipher {n} (c m : BitVec n) : mask c (mask m c) = m := by
  rw [show mask m c = mask c m from BitVec.xor_comm _ _]
  exact mask_twice _ _

theorem winsAt_attained (e : Experiment W n) {m₀ m₁ : BitVec n} (distinct : m₀ ≠ m₁)
    (c : BitVec n) : winsAt e m₀ m₁ (readChallenge m₁) c = capacity e c := by
  cases h : grants e c <;>
    simp [winsAt, hit, fullView_at_cipher, capacity, h, releasePad, readChallenge,
      mask_key_at_cipher, distinct]

/-- Number of ciphertexts on which the fixed adaptive strategy earns an opening. -/
def grantCount (e : Experiment W n) : Nat := total (fun c => if grants e c then 1 else 0)

theorem total_capacity (e : Experiment W n) : total (capacity e) = 2 ^ n + grantCount e := by
  simp [total, capacity, grantCount, Finset.sum_add_distrib]

theorem wins_le (e : Experiment W n) (m₀ m₁ : BitVec n) (guess : View W n → Bool) :
    wins e m₀ m₁ guess ≤ 2 ^ n + grantCount e := by
  rw [wins_by_cipher, ← total_capacity]
  exact Finset.sum_le_sum fun _ _ => winsAt_le _ _ _ _ _

/-- The upper bound is attained for every pair of distinct equal-length messages. -/
theorem wins_attained (e : Experiment W n) {m₀ m₁ : BitVec n} (distinct : m₀ ≠ m₁) :
    wins e m₀ m₁ (readChallenge m₁) = 2 ^ n + grantCount e := by
  rw [wins_by_cipher, ← total_capacity]
  exact Finset.sum_congr rfl fun _ _ => winsAt_attained e distinct _

end Release.Adaptive

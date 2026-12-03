import Release.Protocol

/-! An exact finite guessing game. A ticket publicly selects a release decision.
The four equally likely cases on each ticket are the two messages and two pads.
All definitions, including the optimal guess, are executable. -/

namespace Release.Portfolio

abbrev Guess := BitVec 1 → Option (BitVec 1) → Bool

def bit (b : Bool) : BitVec 1 := if b then 1 else 0

def hit (ok : Bool) (guess : Guess) (m k : Bool) : Nat :=
  if guess (mask (bit m) (bit k)) (releasePad ok (bit k)) = m then 1 else 0

def wins (ok : Bool) (guess : Guess) : Nat :=
  hit ok guess false false + hit ok guess false true +
  hit ok guess true false + hit ok guess true true

/-- A missing pad leaves the guess fixed. A returned pad recovers the bit. -/
def readBit (c : BitVec 1) (key : Option (BitVec 1)) : Bool :=
  match key with
  | none => false
  | some k => decide ((c ^^^ k) = 1)

theorem closed_wins (guess : Guess) : wins false guess = 2 := by
  have h00 : mask (bit false) (bit false) = 0 := rfl
  have h01 : mask (bit false) (bit true) = 1 := rfl
  have h10 : mask (bit true) (bit false) = 1 := rfl
  have h11 : mask (bit true) (bit true) = 0 := rfl
  simp only [wins, hit, h00, h01, h10, h11, releasePad, Bool.false_eq_true, if_false]
  cases guess 0 none <;> cases guess 1 none <;> decide

theorem hit_le_one (ok : Bool) (guess : Guess) (m k : Bool) : hit ok guess m k ≤ 1 := by
  unfold hit
  split <;> decide

theorem wins_le (ok : Bool) (guess : Guess) : wins ok guess ≤ (if ok then 4 else 2) := by
  cases ok with
  | false => rw [closed_wins]; decide
  | true =>
    have := hit_le_one true guess false false
    have := hit_le_one true guess false true
    have := hit_le_one true guess true false
    have := hit_le_one true guess true true
    unfold wins
    simp only [if_true]
    omega

theorem readBit_wins (ok : Bool) : wins ok readBit = (if ok then 4 else 2) := by
  cases ok <;> decide

/-- The guess may depend on the public ticket index. -/
def score : List Bool → (Nat → Guess) → Nat
  | [], _ => 0
  | ok :: rest, guess => wins ok (guess 0) + score rest (fun i => guess (i+1))

/-- Maximum number of correct guesses across all ticket, message, and pad outcomes. -/
def optimum : List Bool → Nat
  | [] => 0
  | ok :: rest => (if ok then 4 else 2) + optimum rest

theorem score_le (tickets : List Bool) (guess : Nat → Guess) :
    score tickets guess ≤ optimum tickets := by
  induction tickets generalizing guess with
  | nil => exact Nat.le_refl 0
  | cons ok rest ih => exact Nat.add_le_add (wins_le ok (guess 0)) (ih _)

theorem score_optimal (tickets : List Bool) :
    score tickets (fun _ => readBit) = optimum tickets := by
  induction tickets with
  | nil => rfl
  | cons ok rest ih => simp only [score, optimum, readBit_wins, ih]

theorem optimum_formula (tickets : List Bool) :
    optimum tickets = 2 * tickets.length + 2 * (tickets.filter id).length := by
  induction tickets with
  | nil => rfl
  | cons ok rest ih => cases ok <;> simp [optimum, ih] <;> omega

end Release.Portfolio

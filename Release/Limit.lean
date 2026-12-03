import Release.Portfolio
import Release.Computability

/-! A public lottery with four tickets has an executable finite-horizon score.
Its eventual optimum takes two separated, interior values. -/

namespace Release.Portfolio

open Nat.Partrec (Code)

/-- One unconditional grant, two copies of the machine gate, one unconditional denial.
The index, including which copy was drawn, is public. -/
def tickets (gate : Bool) : List Bool := [true, gate, gate, false]

/-- The public ticket selects the custody response for a single finite experiment. -/
def ticketDecision (c : Code) (fuel : Nat) (index : Fin 4) : Bool :=
  (tickets (accepts c 0 fuel))[index.val]'(by simp [tickets])

def observeTicket (c : Code) (fuel : Nat) (index : Fin 4) (message pad : Bool) :
    BitVec 1 × Option (BitVec 1) :=
  (mask (bit message) (bit pad), releasePad (ticketDecision c fuel index) (bit pad))

theorem ticket_guess_hit (c : Code) (fuel : Nat) (index : Fin 4)
    (guess : Guess) (message pad : Bool) :
    (if guess (observeTicket c fuel index message pad).1 (observeTicket c fuel index message pad).2
        = message then 1 else 0) = hit (ticketDecision c fuel index) guess message pad := rfl

def finiteWins (c : Code) (fuel : Nat) : Nat := optimum (tickets (accepts c 0 fuel))

/-- A mathematical specification of the eventual optimum, expressed in wins out of 16. -/
noncomputable def eventualWins (c : Code) : Nat := by
  classical exact if EventuallyReleases c 0 then 14 else 10

theorem four_ticket_value (gate : Bool) :
    optimum (tickets gate) = if gate then 14 else 10 := by
  cases gate <;> decide

theorem finiteWins_le_eventual (c : Code) (fuel : Nat) : finiteWins c fuel ≤ eventualWins c := by
  classical
  by_cases h : EventuallyReleases c 0
  · simp only [finiteWins, four_ticket_value, eventualWins, if_pos h]
    cases accepts c 0 fuel <;> decide
  · have hf : accepts c 0 fuel = false := by
      cases he : accepts c 0 fuel
      · rfl
      · exact (h ⟨fuel, he⟩).elim
    simp [finiteWins, four_ticket_value, eventualWins, h, hf]

/-- Every fixed instance stabilizes, and the stable score is actually attained. -/
theorem stabilizes (c : Code) : ∃ t, ∀ s ≥ t, finiteWins c s = eventualWins c := by
  classical
  by_cases h : EventuallyReleases c 0
  · obtain ⟨t, ht⟩ := h
    exact ⟨t, fun s hs => by
      simp [finiteWins, four_ticket_value, eventualWins, show EventuallyReleases c 0 from ⟨t, ht⟩,
        accepts_mono hs ht]⟩
  · refine ⟨0, fun s _ => ?_⟩
    have hs : accepts c 0 s = false := by
      cases he : accepts c 0 s
      · rfl
      · exact (h ⟨s, he⟩).elim
    simp [finiteWins, four_ticket_value, eventualWins, h, hs]

/-- The estimate a/b approximates the win probability v/16 to strictly less than 1/8.
The cross-multiplied inequalities avoid truncated natural subtraction. -/
def EighthClose (a b v : Nat) : Prop :=
  0 < b ∧ 16 * a < (v + 2) * b ∧ v * b < 16 * a + 2 * b

/-- No total computable rational estimator meets that strict error on every code.
Numerator and positive denominator may both vary with the input program. -/
theorem no_eighth_estimator (num den : Code → Nat)
    (hn : Computable num) (hd : Computable den) :
    ¬ ∀ c, EighthClose (num c) (den c) (eventualWins c) := by
  intro approx
  apply no_eventual_classifier 0
  have htest : ComputablePred (fun c => 12 * den c < 16 * num c) :=
    (Primrec.nat_lt.computablePred.decide.comp
      ((Primrec.nat_mul.to_comp.comp (Computable.const 12) hd).pair
        (Primrec.nat_mul.to_comp.comp (Computable.const 16) hn))).computablePred
  apply htest.of_eq
  intro c
  classical
  obtain ⟨_, upper, lower⟩ := approx c
  by_cases h : EventuallyReleases c 0
  · simp [eventualWins, h] at lower
    exact iff_of_true (by omega) h
  · simp [eventualWins, h] at upper
    exact iff_of_false (by omega) h

/-- The constant estimate 3/4 is exactly 1/8 from each possible limiting value.
These equalities give the distances in units of 1/16. -/
theorem midpoint_sharp (c : Code) :
    eventualWins c + 2 = 12 ∨ 12 + 2 = eventualWins c := by
  classical
  by_cases h : EventuallyReleases c 0 <;> simp [eventualWins, h]

end Release.Portfolio

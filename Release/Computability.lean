import Mathlib.Computability.Halting

/-! Bounded witnesses for eventual release by a universal partial-recursive program.
The bound belongs to `Code.evaln`; it is not an instruction count. -/

namespace Release

open Nat.Partrec (Code)

/-- An evaluator bound is a positive witness when a finite evaluation returns a value. -/
def accepts (code : Code) (input fuel : Nat) : Bool :=
  (Code.evaln fuel code input).isSome

/-- A predicate on the initial program and input, independent of an observer's budget. -/
def EventuallyReleases (code : Code) (input : Nat) : Prop :=
  ∃ fuel, accepts code input fuel = true

theorem accepts_iff {code : Code} {input fuel : Nat} :
    accepts code input fuel = true ↔ ∃ value, value ∈ Code.evaln fuel code input := by
  unfold accepts
  cases Code.evaln fuel code input <;> simp

/-- Successful witnesses stay valid at all larger bounds. -/
theorem accepts_mono {code : Code} {input small large : Nat} (h : small ≤ large)
    (hs : accepts code input small = true) : accepts code input large = true := by
  obtain ⟨value, hv⟩ := accepts_iff.mp hs
  exact accepts_iff.mpr ⟨value, Code.evaln_mono h hv⟩

theorem eventuallyReleases_iff_dom (code : Code) (input : Nat) :
    EventuallyReleases code input ↔ (code.eval input).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨fuel, success⟩
    obtain ⟨value, hv⟩ := accepts_iff.mp success
    exact ⟨value, Code.evaln_sound hv⟩
  · rintro ⟨value, hv⟩
    obtain ⟨fuel, hf⟩ := Code.evaln_complete.mp hv
    exact ⟨fuel, accepts_iff.mpr ⟨value, hf⟩⟩

/-- Joint primitive recursiveness in the numerical encodings of bound, program and input. -/
theorem accepts_primrec :
    Primrec fun a : (Nat × Code) × Nat => accepts a.1.2 a.2 a.1.1 :=
  Primrec.option_isSome.comp Code.primrec_evaln

/-- A dovetailed positive search recognizes eventual release at every fixed input. -/
theorem eventuallyReleases_re (input : Nat) : REPred (fun code => EventuallyReleases code input) :=
  (ComputablePred.halting_problem_re input).of_eq fun code =>
    (eventuallyReleases_iff_dom code input).symm

/-- Even for one fixed public input there is no total computable exact classifier. -/
theorem no_eventual_classifier (input : Nat) :
    ¬ ComputablePred (fun code => EventuallyReleases code input) := by
  intro h
  exact ComputablePred.halting_problem input (h.of_eq fun code => eventuallyReleases_iff_dom code input)

/-- No semidecision procedure recognizes all and only permanently closed programs. -/
theorem no_negative_recognizer (input : Nat) :
    ¬ REPred (fun code => ¬ EventuallyReleases code input) := by
  intro h
  exact ComputablePred.halting_problem_not_re input
    (h.of_eq fun code => not_congr (eventuallyReleases_iff_dom code input))

/-- Every computable, program-dependent budget misses some program that eventually releases. -/
theorem misses_computable_cutoff (input : Nat) (budget : Code → Nat) (hb : Computable budget) :
    ∃ code, EventuallyReleases code input ∧ accepts code input (budget code) = false := by
  by_contra! h
  apply no_eventual_classifier input
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun code => accepts code input (budget code), ?_, ?_⟩
  · exact accepts_primrec.to_comp.comp ((hb.pair Computable.id).pair (Computable.const input))
  · funext code
    exact propext ⟨fun release => by simpa using h code release, fun hf => ⟨budget code, hf⟩⟩

/-- The constant-zero program terminates on every public input. -/
theorem zero_eventuallyReleases (input : Nat) : EventuallyReleases .zero input := by
  exact ⟨input + 1, by simp [accepts, Code.evaln]⟩

/-- Unbounded search for a zero of successor diverges on every input. -/
theorem searchSucc_neverReleases (input : Nat) : ¬ EventuallyReleases (.rfind' .succ) input := by
  simp [eventuallyReleases_iff_dom, Part.dom_iff_mem, Code.eval, Nat.unpaired, Nat.mem_rfind]

end Release

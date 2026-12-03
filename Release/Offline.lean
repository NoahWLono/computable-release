import Release.Computability

/-! Finite randomness and the limits of offline witness opening. -/

namespace Release.Offline

open Nat.Partrec (Code)

/-- Scan the indices `0, ..., count - 1` for a positive test. -/
private def boundedAny (count : Nat) (test : Nat → Bool) : Bool :=
  Nat.rec false (fun i seen => seen || test i) count

private theorem boundedAny_iff (count : Nat) (test : Nat → Bool) :
    boundedAny count test = true ↔ ∃ i < count, test i = true := by
  induction count with
  | zero => simp [boundedAny]
  | succ count ih =>
    change (boundedAny count test || test count) = true ↔ _
    rw [Bool.or_eq_true_iff, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self _), h⟩
      · exact ⟨count, Nat.lt_succ_self _, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Or.inl ⟨i, hlt, h⟩
      · exact Or.inr h

private theorem boundedAny_computable {α : Type} [Primcodable α]
    {count : α → Nat} {test : α → Nat → Bool}
    (hc : Computable count) (ht : Computable₂ test) :
    Computable fun a => boundedAny (count a) (test a) := by
  apply Computable.nat_rec (h := fun a (s : Nat × Bool) => s.2 || test a s.1)
      hc (Computable.const false)
  exact (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
    (ht.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂

/-- Enumerate pairs of coins and report whether the two ciphertext supports intersect. -/
def supportsOverlap (coins : Code → Nat) (encrypt : Bool → Code → Nat → Nat)
    (code : Code) : Bool :=
  boundedAny (coins code) fun i =>
    boundedAny (coins code) fun j => encrypt false code i == encrypt true code j

theorem supportsOverlap_iff (coins : Code → Nat) (encrypt : Bool → Code → Nat → Nat)
    (code : Code) :
    supportsOverlap coins encrypt code = true ↔
      ∃ i < coins code, ∃ j < coins code, encrypt false code i = encrypt true code j := by
  simp [supportsOverlap, boundedAny_iff]

theorem supportsOverlap_computable {coins : Code → Nat} {encrypt : Bool → Code → Nat → Nat}
    (hc : Computable coins) (he : ∀ bit, Computable₂ (encrypt bit)) :
    Computable (supportsOverlap coins encrypt) := by
  apply boundedAny_computable hc
  change Computable (fun p : Code × Nat => boundedAny (coins p.1)
    (fun j => encrypt false p.1 p.2 == encrypt true p.1 j))
  apply boundedAny_computable (hc.comp Computable.fst)
  exact (Primrec.beq.to_comp.comp
    ((he false).comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
    ((he true).comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂

/-- Multiplicity matters: each entry corresponds to one equally likely coin value. -/
def ciphertexts (coins : Code → Nat) (encrypt : Bool → Code → Nat → Nat)
    (bit : Bool) (code : Code) : List Nat :=
  (List.range (coins code)).map (encrypt bit code)

/-- Any common decoder correct on every coin value forces disjoint supports. -/
theorem disjoint_of_decoder {coins : Code → Nat} {encrypt : Bool → Code → Nat → Nat}
    {code : Code} {decode : Nat → Bool}
    (correct : ∀ bit i, i < coins code → decode (encrypt bit code i) = bit) :
    supportsOverlap coins encrypt code = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i, hi, j, hj, eq⟩ := (supportsOverlap_iff _ _ _).mp h
  have contra : false = true :=
    (correct false i hi).symm.trans ((congrArg decode eq).trans (correct true j hj))
  contradiction

/-- Equal ciphertext distributions with a nonempty finite uniform coin space share a ciphertext. -/
theorem overlap_of_hiding {coins : Code → Nat} {encrypt : Bool → Code → Nat → Nat}
    {code : Code} (nonempty : 0 < coins code)
    (hidden : (ciphertexts coins encrypt false code).Perm (ciphertexts coins encrypt true code)) :
    supportsOverlap coins encrypt code = true := by
  have member : encrypt false code 0 ∈ ciphertexts coins encrypt false code :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr nonempty, rfl⟩
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp (hidden.mem_iff.mp member)
  exact (supportsOverlap_iff _ _ _).mpr ⟨0, nonempty, j, List.mem_range.mp hj, eq.symm⟩

/-- No total computable offline encoder using bounded finite randomness can have
perfect decoding when the program halts and perfect hiding when it never halts.
The bound may vary computably with the program. The decoder may depend on the
program and its witness; its efficiency is irrelevant to the obstruction. -/
theorem no_offline_scheme (coins : Code → Nat) (encrypt : Bool → Code → Nat → Nat)
    (hc : Computable coins) (nonempty : ∀ code, 0 < coins code)
    (he : ∀ bit, Computable₂ (encrypt bit))
    (correct : ∀ code, EventuallyReleases code 0 →
      ∃ decode : Nat → Bool, ∀ bit i, i < coins code → decode (encrypt bit code i) = bit)
    (hidden : ∀ code, ¬ EventuallyReleases code 0 →
      (ciphertexts coins encrypt false code).Perm (ciphertexts coins encrypt true code)) :
    False := by
  apply no_eventual_classifier 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun code => !(supportsOverlap coins encrypt code),
    Primrec.not.to_comp.comp (supportsOverlap_computable hc he), ?_⟩
  funext code
  apply propext
  by_cases releases : EventuallyReleases code 0
  · obtain ⟨decode, hd⟩ := correct code releases
    simp [releases, disjoint_of_decoder hd]
  · simp [releases, overlap_of_hiding (nonempty code) (hidden code releases)]

end Release.Offline

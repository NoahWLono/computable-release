import Std

/-! A one-time pad and an online custodian enforcing finite positive certificates.
The caller supplies the key, sampled uniformly and independently for each envelope.
Policies, verifiers, and query strategies have access only to public data. -/

namespace Release

/-- Mask one fixed-width message with a pad of the same width. -/
def mask {n : Nat} (m k : BitVec n) : BitVec n := m ^^^ k

/-- The custodian's sole secret output. -/
def releasePad {n : Nat} (ok : Bool) (k : BitVec n) : Option (BitVec n) :=
  if ok then some k else none

@[simp] theorem unmask_mask {n} (m k : BitVec n) : mask (mask m k) k = m := by
  simp [mask, BitVec.xor_assoc]

@[simp] theorem mask_twice {n} (m x : BitVec n) : mask m (mask m x) = x := by
  simp [mask, ← BitVec.xor_assoc]

/-- Leaves carry public instances. Interior nodes require both or either child. -/
inductive Policy (A : Type u) where
  | atom (instanceData : A)
  | both (left right : Policy A)
  | either (left right : Policy A)
  deriving Repr, DecidableEq

/-- A certificate selects a branch for disjunction and supplies both for conjunction. -/
inductive Certificate (W : Type u) where
  | leaf (witness : W)
  | pair (left right : Certificate W)
  | left (child : Certificate W)
  | right (child : Certificate W)
  deriving Repr, DecidableEq

/-- Check a finite certificate, rejecting any mismatch of tree shapes. -/
def verify {A W} (check : A → W → Bool) : Policy A → Certificate W → Bool
  | .atom a, .leaf w => check a w
  | .both l r, .pair x y => verify check l x && verify check r y
  | .either l _, .left x => verify check l x
  | .either _ r, .right y => verify check r y
  | _, _ => false

/-- Intended unbounded semantics of a public policy. -/
def Eventual {A W} (check : A → W → Bool) : Policy A → Prop
  | .atom a => ∃ w, check a w = true
  | .both l r => Eventual check l ∧ Eventual check r
  | .either l r => Eventual check l ∨ Eventual check r

theorem verify_sound {A W} (check : A → W → Bool) (p : Policy A)
    (c : Certificate W) (h : verify check p c = true) : Eventual check p := by
  induction p generalizing c with
  | atom a =>
    cases c <;> simp [verify] at h
    exact ⟨_, h⟩
  | both p q ihp ihq =>
    cases c <;> simp [verify] at h
    exact ⟨ihp _ h.1, ihq _ h.2⟩
  | either p q ihp ihq =>
    cases c <;> simp [verify] at h
    · exact Or.inl (ihp _ h)
    · exact Or.inr (ihq _ h)

theorem verify_complete {A W} (check : A → W → Bool) (p : Policy A) :
    Eventual check p → ∃ c, verify check p c = true := by
  induction p with
  | atom a =>
    intro ⟨w, hw⟩
    exact ⟨.leaf w, hw⟩
  | both p q ihp ihq =>
    intro ⟨hp, hq⟩
    obtain ⟨x, hx⟩ := ihp hp
    obtain ⟨y, hy⟩ := ihq hq
    exact ⟨.pair x y, by simp [verify, hx, hy]⟩
  | either p q ihp ihq =>
    intro h
    cases h with
    | inl hp => obtain ⟨x, hx⟩ := ihp hp; exact ⟨.left x, hx⟩
    | inr hq => obtain ⟨y, hy⟩ := ihq hq; exact ⟨.right y, hy⟩

theorem exists_certificate_iff {A W} (check : A → W → Bool) (p : Policy A) :
    (∃ c, verify check p c = true) ↔ Eventual check p :=
  ⟨fun ⟨c, hc⟩ => verify_sound check p c hc, verify_complete check p⟩

/-- Submit a certificate and, upon release, decrypt the supplied ciphertext. -/
def openGate {A W n} (check : A → W → Bool) (p : Policy A) (c : Certificate W)
    (cipher k : BitVec n) : Option (BitVec n) :=
  (releasePad (verify check p c) k).map (mask cipher)

theorem openGate_exact {A W n} (check : A → W → Bool) (p : Policy A)
    (c : Certificate W) (m k : BitVec n) :
    openGate check p c (mask m k) k = if verify check p c then some m else none := by
  cases h : verify check p c <;> simp [openGate, h, releasePad]

/-- The observable public history. The accepted witness, if any, ends the session. -/
structure Prefix (W : Type u) where
  rejected : List W
  accepted : Option W
  deriving Repr, DecidableEq

/-- At most `budget` submissions. The strategy sees the ciphertext and earlier
denials in reverse order. The returned public history is chronological. -/
def trace {W n} (accept : W → Bool) (ask : BitVec n → List W → Option W)
    (cipher : BitVec n) : Nat → List W → Prefix W
  | 0, earlier => ⟨earlier.reverse, none⟩
  | budget + 1, earlier =>
    match ask cipher earlier with
    | none => ⟨earlier.reverse, none⟩
    | some w =>
      if accept w then ⟨earlier.reverse, some w⟩
      else trace accept ask cipher budget (w :: earlier)

/-- The transcript records precisely genuine rejections and valid grants.
The invariant allows the recursive call to carry its previous denials. -/
theorem trace_valid {W n} (accept : W → Bool) (ask : BitVec n → List W → Option W)
    (cipher : BitVec n) (budget : Nat) (earlier : List W)
    (past : ∀ w ∈ earlier, accept w = false) :
    (∀ w ∈ (trace accept ask cipher budget earlier).rejected, accept w = false) ∧
      (∀ w, (trace accept ask cipher budget earlier).accepted = some w → accept w = true) := by
  induction budget generalizing earlier with
  | zero => simpa [trace] using past
  | succ budget ih =>
    cases q : ask cipher earlier with
    | none => simpa [trace, q] using past
    | some w =>
      cases h : accept w with
      | true => simpa [trace, q, h] using And.intro past h
      | false =>
        simp only [trace, q, h, Bool.false_eq_true, ↓reduceIte]
        exact ih (w :: earlier) (by
          intro item mem
          cases List.mem_cons.mp mem with
          | inl eq => simpa [eq] using h
          | inr prior => exact past item prior)

/-- A bounded session returns a public transcript and a private opening, if granted. -/
def runSession {W n} (accept : W → Bool) (ask : BitVec n → List W → Option W)
    (budget : Nat) (cipher k : BitVec n) : Prefix W × Option (BitVec n) :=
  let t := trace accept ask cipher budget []
  (t, releasePad t.accepted.isSome k)

theorem session_denied {W n} (accept : W → Bool) (ask : BitVec n → List W → Option W)
    (budget : Nat) (cipher k : BitVec n) :
    (runSession accept ask budget cipher k).2 = none ↔
      (trace accept ask cipher budget []).accepted = none := by
  simp only [runSession, releasePad]
  cases (trace accept ask cipher budget []).accepted <;> simp

/-- An accepted request releases the custodian's stored key. -/
theorem session_granted {W n} (accept : W → Bool) (ask : BitVec n → List W → Option W)
    (budget : Nat) (cipher k : BitVec n) {w : W}
    (h : (trace accept ask cipher budget []).accepted = some w) :
    (runSession accept ask budget cipher k).2 = some k := by
  simp [runSession, releasePad, h]

/-- Public ciphertext and response history, up to but excluding any opening. -/
def publicView {W n} (accept : W → Bool) (ask : BitVec n → List W → Option W)
    (budget : Nat) (m k : BitVec n) : BitVec n × Prefix W :=
  let cipher := mask m k
  (cipher, (runSession accept ask budget cipher k).1)

/-- Match keys between two message experiments so their ciphertexts coincide. -/
def remap {n} (m₀ m₁ k : BitVec n) : BitVec n := mask m₁ (mask m₀ k)

@[simp] theorem mask_remap {n} (m₀ m₁ k : BitVec n) :
    mask m₁ (remap m₀ m₁ k) = mask m₀ k := mask_twice _ _

@[simp] theorem remap_inverse {n} (m₀ m₁ k : BitVec n) :
    remap m₁ m₀ (remap m₀ m₁ k) = k := by simp [remap]

theorem publicView_coupled {W n} (accept : W → Bool)
    (ask : BitVec n → List W → Option W) (budget : Nat) (m₀ m₁ k : BitVec n) :
    publicView accept ask budget m₁ (remap m₀ m₁ k) =
      publicView accept ask budget m₀ k := by
  simp [publicView, runSession]

end Release

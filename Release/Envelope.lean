import Release.Protocol

/-! A single-envelope reference interface. The public header can be copied out.
The application keeps the custody record private and fixes its verifier at setup. -/

namespace Release

structure Header (A : Type u) (n : Nat) where
  policy : Policy A
  ciphertext : BitVec n

/-- Private service state for this envelope. Only the header is published. -/
structure Custody (A : Type u) (W : Type v) (n : Nat) where
  header : Header A n
  check : A → W → Bool
  pad : BitVec n

def createEnvelope {A W n} (check : A → W → Bool) (p : Policy A)
    (m k : BitVec n) : Custody A W n :=
  ⟨⟨p, mask m k⟩, check, k⟩

/-- A submitter provides only a certificate. Policy, verifier, and key come from this slot. -/
def submitCertificate {A W n} (slot : Custody A W n) (c : Certificate W) : Option (BitVec n) :=
  releasePad (verify slot.check slot.header.policy c) slot.pad

def recover {A n} (header : Header A n) (pad : BitVec n) : BitVec n :=
  mask header.ciphertext pad

theorem envelope_correct {A W n} (check : A → W → Bool) (p : Policy A)
    (m k : BitVec n) (c : Certificate W) :
    let slot := createEnvelope check p m k
    (submitCertificate slot c).map (recover slot.header) =
      if verify check p c then some m else none :=
  openGate_exact check p c m k

end Release

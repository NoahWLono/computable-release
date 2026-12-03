import Release.Computability
import Release.Envelope
import Release.Limit

/-! Local, single-process demonstration. The policy and secret state of an envelope
are bound together by the caller. No network or persistent service is provided. -/

open Release
open Nat.Partrec (Code)

private def gate (program : Code × Nat) (bound : Nat) : Bool :=
  accepts program.1 program.2 bound

private def samplePolicy : Policy (Code × Nat) :=
  .both (.atom (.succ, 0)) (.either (.atom (.rfind' .succ, 0)) (.atom (.zero, 3)))

private def sampleCertificate (bound : Nat) : Certificate Nat :=
  .pair (.leaf bound) (.right (.leaf bound))

example : verify gate samplePolicy (sampleCertificate 3) = false := by
  simp [verify, gate, samplePolicy, sampleCertificate, accepts, Code.evaln]
example : verify gate samplePolicy (sampleCertificate 4) = true := by
  simp [verify, gate, samplePolicy, sampleCertificate, accepts, Code.evaln]
example : verify gate samplePolicy (.leaf 4) = false := by decide
example : Portfolio.finiteWins .zero 0 = 10 := by
  simp [Portfolio.finiteWins, Portfolio.four_ticket_value, accepts, Code.evaln]
example : Portfolio.finiteWins .zero 1 = 14 := by
  simp [Portfolio.finiteWins, Portfolio.four_ticket_value, accepts, Code.evaln]

private def randomByte : IO UInt8 := do
  let bytes ← IO.FS.withFile "/dev/urandom" .read fun handle => handle.read 1
  let some byte := bytes[0]? | throw (IO.userError "could not read a random byte")
  return byte

private def lotteryDemo (bound : Nat) (message : Bool) : IO Unit := do
  let ticketByte ← randomByte
  let padByte ← randomByte
  let index : Fin 4 := ⟨ticketByte.toNat % 4, Nat.mod_lt _ (by decide)⟩
  let pad := decide (padByte.toNat % 2 = 1)
  let (cipher, opening) := Portfolio.observeTicket .zero bound index message pad
  IO.println s!"Public ticket (0..3): {index.val}. Ciphertext bit: {cipher.toNat}."
  match opening with
  | none => IO.println "Closed ticket. No opening was returned."
  | some k => IO.println s!"Open ticket. Recovered bit: {(mask cipher k).toNat}."

private def runDemo (bound : Nat) (message : BitVec 8) : IO Unit := do
  let byte ← randomByte
  let key := BitVec.ofNat 8 byte.toNat
  let slot := createEnvelope gate samplePolicy message key
  let witness := sampleCertificate bound
  IO.println s!"Public ciphertext byte: {slot.header.ciphertext.toNat}"
  IO.println s!"Certificate evaluation bound: {bound}"
  match (submitCertificate slot witness).map (recover slot.header) with
  | none => IO.println "Certificate rejected. No opening was returned."
  | some plain => IO.println s!"Certificate accepted. Recovered byte: {plain.toNat}"
  IO.println s!"Four-ticket score for code zero at this bound: {Portfolio.finiteWins .zero bound}/16"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["lottery", b, m] =>
    if let (some bound, some bitValue) := (b.toNat?, m.toNat?) then
      if bitValue < 2 then
        lotteryDemo bound (bitValue == 1)
        return 0
  | [b, m] =>
    if let (some bound, some byte) := (b.toNat?, m.toNat?) then
      if byte < 256 then
        runDemo bound (BitVec.ofNat 8 byte)
        return 0
  | _ => pure ()
  IO.eprintln "Usage: lake env lean --run Demo.lean BOUND BYTE   (BYTE is 0..255)
       lake env lean --run Demo.lean lottery BOUND BIT"
  return 2

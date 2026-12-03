import Release.Hiding

/-! Two-custodian AND release. Each custodian knows its own independent uniform
share and checks its own finite certificate. The one-share observation game
allows the observer to choose the exposed holder after seeing the ciphertext. -/

namespace Release.Split

abbrev Shares (n : Nat) := BitVec n × BitVec n

/-- Publish the message masked by both independently held shares. -/
def encrypt {n} (m : BitVec n) (keys : Shares n) := mask (mask m keys.1) keys.2

/-- Each custodian independently applies this algorithm to its own state. -/
def submit {A W n} (check : A → W → Bool) (p : Policy A) (cert : Certificate W)
    (share : BitVec n) : Option (BitVec n) := releasePad (verify check p cert) share

def combine {n} (cipher : BitVec n) (left right : Option (BitVec n)) : Option (BitVec n) := do
  let l ← left
  let r ← right
  return mask (mask cipher r) l

theorem combine_exact {n} (m : BitVec n) (keys : Shares n) (left right : Bool) :
    combine (encrypt m keys) (releasePad left keys.1) (releasePad right keys.2) =
      if left && right then some m else none := by
  cases left <;> cases right <;> simp [combine, releasePad, encrypt]

theorem certificate_open {A B W V n} (checkL : A → W → Bool) (checkR : B → V → Bool)
    (p : Policy A) (q : Policy B) (x : Certificate W) (y : Certificate V)
    (m : BitVec n) (keys : Shares n) :
    combine (encrypt m keys) (submit checkL p x keys.1) (submit checkR q y keys.2) =
      if verify checkL p x && verify checkR q y then some m else none :=
  combine_exact m keys _ _

inductive Side where
  | left
  | right
  deriving Repr, DecidableEq

def expose {n} (s : Side) (keys : Shares n) := match s with
  | .left => keys.1
  | .right => keys.2

/-- The observer chooses at most one holder from the public ciphertext. -/
def oneShareView {n} (choose : BitVec n → Side) (m : BitVec n) (keys : Shares n) :
    BitVec n × Side × BitVec n :=
  let cipher := encrypt m keys
  let s := choose cipher
  (cipher, s, expose s keys)

/-- Preserve the exposed share while changing the other to couple the two worlds. -/
def adjust {n} (s : Side) (m₀ m₁ : BitVec n) (keys : Shares n) : Shares n :=
  match s with
  | .left => (keys.1, remap m₀ m₁ keys.2)
  | .right => (remap m₀ m₁ keys.1, keys.2)

theorem encrypt_swap {n} (m l r : BitVec n) :
    encrypt m (l, r) = encrypt m (r, l) := by
  change (m ^^^ l) ^^^ r = (m ^^^ r) ^^^ l
  rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm l r]

@[simp] theorem encrypt_adjust {n} (s : Side) (m₀ m₁ : BitVec n) (keys : Shares n) :
    encrypt m₁ (adjust s m₀ m₁ keys) = encrypt m₀ keys := by
  obtain ⟨l, r⟩ := keys
  cases s with
  | left =>
    change encrypt m₁ (l, remap m₀ m₁ r) = encrypt m₀ (l, r)
    rw [encrypt_swap m₁, encrypt_swap m₀]
    simp [encrypt]
  | right => simp [adjust, encrypt]

@[simp] theorem expose_adjust {n} (s : Side) (m₀ m₁ : BitVec n) (keys : Shares n) :
    expose s (adjust s m₀ m₁ keys) = expose s keys := by cases s <;> rfl

@[simp] theorem adjust_inverse {n} (s : Side) (m₀ m₁ : BitVec n) (keys : Shares n) :
    adjust s m₁ m₀ (adjust s m₀ m₁ keys) = keys := by cases s <;> simp [adjust]

def rekey {n} (choose : BitVec n → Side) (m₀ m₁ : BitVec n) (keys : Shares n) :=
  adjust (choose (encrypt m₀ keys)) m₀ m₁ keys

theorem oneShareView_coupled {n} (choose : BitVec n → Side) (m₀ m₁ : BitVec n) (keys : Shares n) :
    oneShareView choose m₁ (rekey choose m₀ m₁ keys) = oneShareView choose m₀ keys := by
  simp [oneShareView, rekey]

@[simp] theorem rekey_inverse {n} (choose : BitVec n → Side) (m₀ m₁ : BitVec n) (keys : Shares n) :
    rekey choose m₁ m₀ (rekey choose m₀ m₁ keys) = keys := by simp [rekey]

/-- Any public event, including arbitrary processing of the exposed share,
has equal probability for either message under independent uniform shares. -/
theorem one_share_count {n} (choose : BitVec n → Side) (m₀ m₁ : BitVec n)
    (event : BitVec n × Side × BitVec n → Prop) :
    Nat.card { keys // event (oneShareView choose m₀ keys) } =
      Nat.card { keys // event (oneShareView choose m₁ keys) } := by
  apply Nat.card_congr
  exact {
    toFun := fun k => ⟨rekey choose m₀ m₁ k, (oneShareView_coupled choose m₀ m₁ k).symm ▸ k.property⟩
    invFun := fun k => ⟨rekey choose m₁ m₀ k, (oneShareView_coupled choose m₁ m₀ k).symm ▸ k.property⟩
    left_inv := fun k => Subtype.ext (rekey_inverse choose m₀ m₁ k)
    right_inv := fun k => Subtype.ext (rekey_inverse choose m₁ m₀ k) }

end Release.Split

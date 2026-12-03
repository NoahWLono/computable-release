import Release.Protocol
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact counting for public histories before a pad is revealed. -/

namespace Release

/-- The key space for an `n`-bit envelope has `2 ^ n` elements. -/
theorem card_keys (n : Nat) : Nat.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) :=
    ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
  exact (Nat.card_congr e).trans (Nat.card_fin _)

/-- The key permutation pairs the accepting keys for any predicate on public
histories. Both sides use the same public policy, strategy, and budget. -/
def eventKeyEquiv {W n} (accept : W → Bool)
    (ask : BitVec n → List W → Option W) (budget : Nat)
    (m₀ m₁ : BitVec n) (event : BitVec n × Prefix W → Prop) :
    { k // event (publicView accept ask budget m₀ k) } ≃
      { k // event (publicView accept ask budget m₁ k) } where
  toFun k := ⟨remap m₀ m₁ k, (publicView_coupled accept ask budget m₀ m₁ k).symm ▸ k.property⟩
  invFun k := ⟨remap m₁ m₀ k, (publicView_coupled accept ask budget m₁ m₀ k).symm ▸ k.property⟩
  left_inv k := Subtype.ext (remap_inverse m₀ m₁ k)
  right_inv k := Subtype.ext (remap_inverse m₁ m₀ k)

/-- Every public event has the same number of keys for either challenge message,
for every finite horizon. Dividing by `2 ^ n` gives exact equality of
probabilities for a uniformly sampled independent key. -/
theorem public_event_count {W n} (accept : W → Bool)
    (ask : BitVec n → List W → Option W) (budget : Nat)
    (m₀ m₁ : BitVec n) (event : BitVec n × Prefix W → Prop) :
    Nat.card { k // event (publicView accept ask budget m₀ k) } =
      Nat.card { k // event (publicView accept ask budget m₁ k) } :=
  Nat.card_congr (eventKeyEquiv accept ask budget m₀ m₁ event)

end Release

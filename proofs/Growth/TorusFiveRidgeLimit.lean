import TorusFiveRidgeBudget
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable [Fact q.Prime]

omit [Fact q.Prime] in
theorem budget_loss {g:ℕ} (big:89≤q) (le:g≤t)
    (r:(q+2)*t≤(q-2)*g+4*m) (s:(2*q-1)*g≤n+(q-1)*m) :
    q*t≤n+(q+8)*(m-t) := by
  let d := m-t
  let e := t-g
  have E : e+g=t := Nat.sub_add_cancel le
  have D : m≤d+t := by unfold d;omega
  have B : (q-2)*e ≤ 4*d := by
    have H := congrArg (fun z => (q-2)*z) E
    simp only [mul_add] at H
    rw [show q+2=(q-2)+4 by omega,add_mul] at r
    omega
  have est : (2*q-1)*e ≤ 9*d := by
    apply le_of_mul_le_mul_left _ (by omega:0<q-2)
    calc
      _ = (2*q-1)*((q-2)*e) := by ring
      _ ≤ (2*q-1)*(4*d) := Nat.mul_le_mul_left _ B
      _ = ((2*q-1)*4)*d := by ring
      _ ≤ ((q-2)*9)*d := Nat.mul_le_mul_right d (by omega)
      _ = _ := by ring
  have J := congrArg (fun z => (2*q-1)*z) E
  simp only [mul_add] at J
  have H := Nat.mul_le_mul_left (q-1) D
  rw [mul_add] at H
  rw [show 2*q-1=q+(q-1) by omega,add_mul _ _ t] at J
  rw [show q+(q-1)=2*q-1 by omega] at J
  change q*t≤n+(q+8)*d
  rw [show q+8=(q-1)+9 by omega,add_mul]
  omega

theorem limits (F:Board q a b t) (big:89≤q) :
    q*t ≤ 2^a+(q+8)*(q^b-t) := by
  have l := card_le_univ F.G
  rw [Fintype.card_fin] at l
  exact budget_loss big l (F.retained (by omega)) (budget F big)

theorem labels (big:89≤q) (ht:3≤t) (h:Labels (2*q) (2^a*q^(b+1)) t) :
    q*t ≤ 2^a+(q+8)*(q^b-t) := by
  have c := (Nat.coprime_primes Nat.prime_two (Fact.out:q.Prime)).mpr (by omega)
  obtain ⟨F⟩ := from_labels c ht h
  exact limits F big

#print axioms labels
end Torus.Duplex.Ridge

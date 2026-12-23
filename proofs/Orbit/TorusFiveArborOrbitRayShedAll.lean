import TorusFiveArborOrbitRayShedCombine
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

variable {k m:ℕ} {h:ℤ} {U:Finset (Fin t)}


theorem carry (big:17≤q) (xy:x≠y)
    (A:Trunk F x T k h) (B:Trunk F y U k h)
    (n:ℕ) (E:k+n=b):
    funded q (q^(n+1)) (T.card+U.card) ((cash F x T).card+(cash F y U).card):=by
  induction n generalizing k T U h with
  | zero=>
    rw [show k=b by omega] at A B
    rw [A.terminal,B.terminal,pow_one]
    exact leaf_price big xy A.steady B.steady
  | succ n ih=>
    by_cases D:3≤T.card ∧ 3≤U.card
    · rw [pow_succ' q (n+1)]
      exact branch_sum big xy A B (by omega) D.1 D.2
        (fun _ _ _ a b=>ih a b (by omega))
    have L:=A.fits (by omega) E
    have R:=B.fits (by omega) E
    exact short big (by omega) (Nat.add_le_add (cash_base xy) (cash_base xy.symm))
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem total (F:Board q a (b+1) t) (big:17≤q):
    (q-1)*(q*t)+2*(q^(b+1)-t)≤(q-1)*(2^a+(q+1)*(q^(b+1)-t)):=by
  have H (x:ZMod 2):Trunk F x univ 0 0:=by
    constructor
    · intro i;simp [Int.ModEq]
    intro i _ u;simp [Int.ModEq]
  have C:=carry big (by decide:(0:ZMod 2)≠1) (H 0) (H 1) b (by omega)
  rw [card_univ,Fintype.card_fin] at C
  have B (x:ZMod 2):(cash F x univ).card≤2^a:=by
    simpa only [ZMod.card] using card_le_univ (cash F x univ)
  have V:=(H 0).fits (by omega) (by omega:0+b=b)
  rw [card_univ,Fintype.card_fin] at V
  unfold funded at C
  generalize q^(b+1)=M at V C ⊢
  have W:M=M-t+t:=by omega
  rw [W] at C
  nlinarith only [C,Nat.mul_le_mul_left (q-1) (B 0),Nat.mul_le_mul_left (q-1) (B 1)]

end
end Torus.Duplex.Ridge.Peel

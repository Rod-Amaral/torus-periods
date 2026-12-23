import TorusFiveArborWordFit
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def room (p k a b c:ℕ):Prop:=
  ∀d≤k,p^(k-d)≤a/p^d+b/p^d+c/p^d+1

omit [Fact p.Prime] in
theorem splitNat {i j l:ℕ} (H:0<p) (T:p≤a+b+c+1)
    (I:i≤p-1) (J:j≤p-1-i) (L:l=p-1-i-j) (M:i=a ∨ i=p-1) (N:j=b ∨ j=p-1-i):
    i<p ∧ j<p ∧ l<p ∧ i+j+l+1=p ∧ l≤c:=by omega

theorem upperDigit (R:room p (k+1) a b c):
    ∃i j l:ℕ,i<p ∧ j<p ∧ l<p ∧ i+j+l+1=p ∧
      i*p^k≤a ∧ j*p^k≤b ∧ l*p^k≤c:=by
  have P:0<p:=(Fact.out:p.Prime).pos
  have U:=R k (by omega)
  rw [show k+1-k=1 by omega,pow_one] at U
  let i:=min (a/p^k) (p-1)
  let j:=min (b/p^k) (p-1-i)
  let l:=p-1-i-j
  have H:0<p^k:=pow_pos P _
  have I:i≤p-1:=min_le_right _ _
  have S:j≤p-1-i:=min_le_right _ _
  have F:i=a/p^k ∨ i=p-1:=min_choice _ _
  have T:j=b/p^k ∨ j=p-1-i:=min_choice _ _
  obtain ⟨hi,hj,hl,hp,cl⟩:=splitNat (l:=l) P U I S rfl F T
  exact ⟨i,j,l,hi,hj,hl,hp,
    (Nat.le_div_iff_mul_le H).mp (min_le_left _ _),(Nat.le_div_iff_mul_le H).mp (min_le_left _ _),
    (Nat.le_div_iff_mul_le H).mp cl⟩

theorem quotient {i:ℕ} (H:i*p^k≤a) (D:d≤k):
    a/p^d=(a-i*p^k)/p^d+i*p^(k-d):=by
  have P:0<p^d:=pow_pos (Fact.out:p.Prime).pos _
  have E:a=a-i*p^k+i*p^(k-d)*p^d:=by
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel D,Nat.sub_add_cancel H]
  conv_lhs=>rw [E,Nat.add_mul_div_right _ _ P]

theorem room.tail (R:room p (k+1) a b c) {i j l:ℕ} (J:i+j+l+1=p)
    (X:i*p^k≤a) (Y:j*p^k≤b) (Z:l*p^k≤c):
    room p k (a-i*p^k) (b-j*p^k) (c-l*p^k):=by
  intro d D
  have U:=R d (by omega)
  rw [show k+1-d=k-d+1 by omega,pow_succ',quotient X D,quotient Y D,quotient Z D] at U
  nlinarith [congrArg (fun t=>t*p^(k-d)) J]

theorem appendSum (L:x+y+z=last p k) (U:α+β+γ= -1):
    append α x+append β y+append γ z=last p (k+1):=by
  funext i
  cases i using Fin.cases with
  | zero=>simpa [append,last] using U
  | succ i=>simpa [append,last] using congrFun L i

theorem expand (L:number x≤a-b*p^k) (B:b*p^k≤a) (P:b<p):
    number (append (b:ZMod p) x)≤a:=by
  rw [digits,ZMod.val_natCast_of_lt P]
  omega

#print axioms room.tail

end Torus.Compression.Sums

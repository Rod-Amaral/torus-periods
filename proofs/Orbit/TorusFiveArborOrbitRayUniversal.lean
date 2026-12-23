import TorusFiveArborOrbitRayFan
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


theorem Form.subset (H:Form b t N) (S:k≤N):Form b t k:=by
  obtain ⟨f,w,B⟩:=H
  exact form f w (by simpa using S) (by simp)
    (fun i j=>B.sep i (mem_univ _) j (mem_univ _))
    (fun i j l=>B.safe i (mem_univ _) j (mem_univ _) l (mem_univ _))

theorem all_sizes (b t:ℕ):Form b t (fullLimit b t):=by
  by_cases L:3*t≤10*3^b
  · exact (reach L).subset (min_le_left _ _)
  have E:fullLimit b t≤t+(10*3^b-1)/3:=by unfold fullLimit;split_ifs <;>omega
  cases b with
  | zero=>
    rw [pow_zero] at L E
    exact (fan (by omega:3≤t)).subset E
  | succ b=>
    let k:=10*3^b
    have D:3*k=10*3^(b+1):=by unfold k;ring
    have U:=construct (b:=b+1) (u:=0) (v:=k) (by omega) (by omega)
    rw [zero_add,mul_zero,zero_add] at U
    have M:fullLimit (b+1) t≤t+k-1:=by
      apply le_trans E
      have Y:0<k:=by unfold k;positivity
      change t+(10*3^(b+1)-1)/3≤t+k-1
      rw [←D];omega
    exact (U.omit_one D (by omega:k≤t)).subset M

theorem exact_packing (b t N:ℕ):Form b t N ↔ N≤fullLimit b t:=
  ⟨Form.best,(all_sizes b t).subset⟩

theorem transfer_all {r s:ℕ} (X:0<r) (Y:0<s) (C:Nat.Coprime 3 (r*s)):
    fullLimit b (tau r s)≤tau (3*r) (3^(b+1)*s):=
  (all_sizes b _).paint.move (by decide) X Y (C.mul_left (C.pow_left _))

theorem prime_all (P:p.Prime) (M:3<p):
    fullLimit b (p+1)≤tau (3*p) (3^(b+1)*p):=by
  have C:Nat.Coprime 3 p:=(Nat.coprime_primes Nat.prime_three P).mpr (by omega)
  rw [←plane p P (by omega)]
  exact transfer_all P.pos P.pos (C.mul_right C)

end Torus.Near.Trit

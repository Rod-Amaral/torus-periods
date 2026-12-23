import TorusFiveBlockOptions
import TorusFiveShareCube
namespace Torus.Block.Share
open Digits Interleave Refine Pencil
variable {a b d m n k p q t j r l x y h:ℕ} {z:ℕ → ℤ}


theorem choices (hq:q.Prime) (odd:2<q) (hp:p.Prime) (big:12*q+4≤p)
    (range:p≤q*(q/2) ∨ q^2<p) (room:2*q^3≤p^2) :
    let V := q^(cubeExponent q+(Nat.clog q (p+1)-1))
    exactFormula (q^3*p)=V*p^2 ∨ exactFormula (q^3*p)=V*p^3 := by
  intro V
  exact options hq (by decide:0<3) hp (by omega) room (cube hq odd hp big range)

theorem sample31 :
    (exactFormula (31^3*379)).factorization 31=8 ∧
    (exactFormula (31^3*379)=31^8*379^2 ∨ exactFormula (31^3*379)=31^8*379^3) := by
  have a: Nat.Prime 31:=by decide +kernel
  have b: Nat.Prime 379:=by decide +kernel
  have e: cubeExponent 31+(Nat.clog 31 (379+1)-1)=8:=by decide
  constructor
  · exact (cube a (by decide) b (by decide) (by decide)).trans e
  simpa only [e] using choices a (by decide) b (by decide) (by decide) (by decide)

theorem sample7 : (exactFormula (7^3*89)).factorization 7=9:=by
  exact (cube (by decide +kernel:Nat.Prime 7) (by decide) (by decide +kernel:Nat.Prime 89)
    (by decide) (by decide)).trans (by decide)

#print axioms choices
#print axioms sample31
#print axioms sample7
end Torus.Block.Share

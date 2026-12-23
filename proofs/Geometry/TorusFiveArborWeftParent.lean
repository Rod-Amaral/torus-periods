import TorusFiveArborWeftChild
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+2) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {Q:ZMod (3^(b+1))} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

def Board.up (Q:ZMod (3^(b+1))):ZMod (3^b):=Q.val
def Board.parts (P:ZMod (3^b)):=univ.filter (fun Q=>Board.up Q=P)

def Board.families (F:Board 3 a (b+2) t) (x:ZMod 2) (P:ZMod (3^b)):=
  univ.filter (fun i=>Board.up (F.rootAt x i 0)=P)
def Board.funds (F:Board 3 a (b+2) t) (x:ZMod 2) (P:ZMod (3^b)):=
  univ.filter (fun s:ZMod (2^a)=> (∃ i u,F.S (i,x,u)=s) ∧
      ∀ i u,F.S (i,x,u)=s → Board.up (F.rootAt x i u)=P)

theorem Board.upH (i:Fin t) (x:ZMod 2) (u:ZMod 3):
    Board.up (F.rootAt x i u)=P ↔ F.h (i,x,u) ≡ P.val [ZMOD (3^b:ℕ)]:=by
  change Board.up ((F.h (i,x,u)):ZMod (3^(b+1)))=P ↔ _
  have E:((↑((F.h (i,x,u)):ZMod (3^(b+1))).val):ℤ) ≡ F.h (i,x,u) [ZMOD (3^(b+1):ℕ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
  have R:=(ZMod.intCast_eq_intCast_iff _ _ _).mpr (baseEq (Nat.le_succ _) E)
  rw [Int.cast_natCast] at R
  rw [Board.up,R,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem Board.parts_count (P:ZMod (3^b)) : (Board.parts P).card≤3:=by
  let f:=fun Q:ZMod (3^(b+1))=>dig 3 (3^b) Q.val
  have I:Set.InjOn f ↑(Board.parts P):=by
    intro m hm n hn E
    have H:Board.up m=Board.up n:=(mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
    have R:(m.val:ℤ) ≡ n.val [ZMOD (3^b:ℕ)]:=by
      rwa [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    have V:(m.val:ℤ) ≡ n.val [ZMOD (3^(b+1):ℕ)]:=by exact advance R E
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr V
  have H:=card_le_univ ((Board.parts P).image f)
  rwa [card_image_of_injOn I,ZMod.card] at H

theorem Board.countParts (F:Board 3 a (b+2) t) (x:ZMod 2) (P:ZMod (3^b)):
    ∑Q∈Board.parts P,(F.rowsAt x Q).card=(F.families x P).card:=by
  simpa [Board.rowsAt,Board.families,Board.parts] using sum_card_fiberwise_eq_card_filter
    univ (Board.parts P) (fun i=>F.rootAt x i 0)

theorem Board.capFamily (F:Board 3 a (b+2) t) (x:ZMod 2) (P:ZMod (3^b)):
    (F.families x P).card≤9:=by
  rw [←F.countParts x P]
  apply le_trans (sum_le_sum (fun Q (_:Q∈Board.parts P)=>F.rows_small x Q))
  rw [sum_const,smul_eq_mul]
  have:=Board.parts_count P
  omega

#print axioms Board.capFamily

end
end Torus.Duplex.Ridge

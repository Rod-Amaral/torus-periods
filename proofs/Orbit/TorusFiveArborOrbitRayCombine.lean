import TorusFiveArborOrbitRayTile
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k u v d n : ℕ} {I J : Type}
local notation "F" => ZMod 3
open Digits Duplex

def enclose (i:Fin 3) (A:Point):Point := (A.1,i.val+3*A.2)

theorem peel {i k:Fin 3} {A B C:Point}
    (X:(A.1:F)≠(B.1:F))
    (L:Line 3 (3^(b+1+1)) (enclose i A) (enclose i B) (enclose k C)):
    i=k ∧ Line 3 (3^(b+1)) A B C:=by
  have P:=flat L
  have D:¬(enclose i B).1≡(enclose i A).1 [ZMOD (3:ℕ)]:=
    fun E=>X (((ZMod.intCast_eq_intCast_iff _ _ 3).mpr E).symm)
  have V (u:Fin 3) (Z:Point):(enclose u Z).2 ≡ u.val [ZMOD (3^1:ℕ)]:=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    simp [enclose]
  have Q:=force Nat.prime_three (by omega:1≤b+1+1) P D ((V i B).trans (V i A).symm)
  have E:i.val ≡ k.val [MOD 3]:=Int.natCast_modEq_iff.mp
    ((V i A).symm.trans (Q.symm.trans (V k C)))
  obtain rfl:=Fin.ext (E.eq_of_lt_of_lt i.isLt k.isLt)
  refine ⟨rfl,Flat.line ?_⟩
  rw [pow_succ',Nat.cast_mul] at P
  exact shrink (u:=1) (v:=(3:ℕ)) one_ne_zero (by positivity)
    (by rw [one_mul]; exact P) (by simp [enclose]) (by simp [enclose];ring)
    (by simp [enclose]) (by simp [enclose];ring)

theorem combine (s g:Fin 3→ℕ)
    (H:∀i:Fin 3,Form b (s i) (g i)):
    Form (b+1) (∑i,s i) (∑i,g i):=by
  choose z w B using H
  let f (i:Σu:Fin 3,Fin (g u)):=enclose i.1 (z i.1 i.2)
  let r (i:Σu:Fin 3,Fin (g u)):Σu:Fin 3,Fin (s u):=⟨i.1,w i.1 i.2⟩
  apply form f r (by simp) (by simp)
  · rintro ⟨i,x⟩ ⟨j,y⟩ E Q
    have X:i=j:=congrArg Sigma.fst E
    subst j
    simp [r] at E
    have K:= (B i).sep x (mem_univ _) y (mem_univ _) E Q
    rw [K]
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,d⟩ X Y Z E L
  have Q:i=j:=congrArg Sigma.fst E
  subst j
  simp [r] at E
  have C:((z i x).1:F)≠((z i y).1:F):=fun R=>X (by
    rw [(B i).sep x (mem_univ _) y (mem_univ _) E R])
  obtain ⟨T,M⟩:=peel (k:=k) (i:=i) (C:=z k d) C L
  subst k
  exact (B i).safe x (mem_univ _) y (mem_univ _) d (mem_univ _)
    (fun V=>X (by rw [V])) (fun V=>Y (by rw [V])) (fun V=>Z (by rw [V])) E M

end Torus.Near.Trit

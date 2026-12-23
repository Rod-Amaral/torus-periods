import TorusFiveArborReachFifth
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def FiveGroups (z:ℕ→ℤ) (i:T) (p:ℤ):Prop:=
  ∃j t:T,t≠j ∧ (∀v:T,v=j ∨ v=t → ∀x<3^4,z (pt3 i v x)≡p [ZMOD (3:ℤ)^4]) ∧
  (∀x<3^4,z (pt3 i j x)≡z (pt3 i j 0) [ZMOD (3:ℤ)^5]) ∧
  ∃k u:T,u≠k ∧ ∀v:T,v=k ∨ v=u → ∀x<3^3,z (pt3 i t (put v x))≡z (pt3 i j 0) [ZMOD (3:ℤ)^5]

def DoubleFive (z:ℕ→ℤ):Prop:=
  ∃i l:T,l≠i ∧ ∃p:ℤ,FiveGroups z i p ∧ FiveGroups z l p

theorem raiseFive (H:Feasible 3 6 14 z)
    (F:child z i x≡child z i y [ZMOD (3:ℤ)^4]):
    z (put i x)≡z (put i y) [ZMOD (3:ℤ)^5]:=by
  rw [Int.modEq_iff_dvd,dy H.lip,Nat.cast_ofNat,pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp F)

theorem fiveHere (H:Feasible 3 6 14 z) (D:Cell (child z i) j) (G:Cell (child z i) t)
    (tj:t≠j) (P:∀v:T,v=j ∨ v=t → ∀x<3^4,z (pt3 i v x)≡p [ZMOD (3:ℤ)^4])
    (V:¬Active (root 3 (trim 4 (child z i) j))):FiveGroups z i p:=by
  have B:=(P j (.inl rfl) 0 (by decide)).trans (P t (.inr rfl) 0 (by decide)).symm
  rw [pt3,pt3,Int.modEq_iff_dvd,dy H.lip,Nat.cast_ofNat,pow_succ'] at B
  have A:child z i (put j 0)≡child z i (put t 0) [ZMOD (3:ℤ)^3]:=
    Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp B)
  obtain ⟨W,k,u,N,U⟩:=D.five G tj A V
  exact ⟨j,t,tj,P,fun x hx=>raiseFive H (W x hx),k,u,N,fun v e x hx=>raiseFive H (U v e x hx)⟩

theorem fiveRow (H:Feasible 3 6 14 z) (flat:¬Active (root 3 z))
    (V:Varies z i) (li:l≠i) (U:Varies z l)
    (A:RowPair 4 z i p) (R:RowPair 4 z l p):FiveGroups z i p:=by
  obtain ⟨j,t,tj,P⟩:=A
  obtain ⟨m,_,_,Q⟩:=R
  have B:=H.restrict i
  have cell (v:T):Cell (child z i) v:=
    ⟨⟨B.lip,no_second B.lip B.free V v,entryQuiet (a:=3) (n:=11) H flat V li U v⟩,B⟩
  rcases oneStill H (cell j) (cell t) tj li (P j (.inl rfl))
      (P t (.inr rfl) 0 (by decide)) (Q m (.inl rfl)) with X|Y
  · exact fiveHere H (cell j) (cell t) tj P X
  exact fiveHere H (cell t) (cell j) tj.symm (fun v e=>P v e.symm) Y

#print axioms fiveRow

end Torus.Pencil.Trio.Reach

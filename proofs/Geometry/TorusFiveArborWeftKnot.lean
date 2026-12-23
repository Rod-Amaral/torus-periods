import TorusFiveArborWeftExact
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

def Board.Knot (F:Board 3 a (b+1) t) (i j:Fin t):Prop:=
  ∀T:Finset (Fin t),3≤T.card → i∈T → j∈T → ∀d,d<a → F.Sync T d →
    ∀w,F.bit d i 0=F.bit d i w ∧ F.bit d i 0=F.bit d j w

def Board.Tag (F:Board 3 a (b+1) t) (x y:ZMod 2) (i:Fin t):Prop:=
  F.rootAt x i 0≠F.rootAt y i 0 ∧
  ∃j,F.rootAt x i 0=F.rootAt x j 0 ∧ F.rootAt x j 0=F.rootAt y j 0 ∧ F.Knot i j

theorem Board.impossible (F:Board 3 a (b+1) t) (xy:x≠y)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (big:3≤T.card)
    (H:∀d,d<a → F.Sync T d → ∀l∈T,∀u,F.bit d l u=F.bit d i 0):False:=by
  have Q (d:ℕ) (D:d≤a):F.Sync T d:=by
    induction d with
    | zero=>intro m _ n _;simp [Int.ModEq]
    | succ d ih=>
      have R:=ih (by omega)
      have V (z:Ix 3 t) (Z:z.1∈T):dig 2 (2^d) (F.h z)=F.bit d i 0:=
        (R.matching big D z Z).trans (H d D R _ Z _)
      intro m M n N
      rw [pow_succ]
      exact advance (R m M n N) ((V _ M).trans (V _ N).symm)
  exact ne (F.bin_inj xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (Q a le_rfl (i,x,0) hi (j,x,0) hj)))

theorem Board.Tag.opposite (H:F.Tag x y i):¬F.Tag y x i:=by
  rintro ⟨_,k,A,B,C⟩
  obtain ⟨N,j,D,E,G⟩:=H
  have ij:i≠j:=fun L=>N (by rw [L,E])
  have ik:i≠k:=fun L=>N (by rw [L,B])
  have jk:j≠k:=fun L=>N (D.trans (by rw [L,←B];exact A.symm))
  let T:Finset (Fin t):={i,j,k}
  have big:3≤T.card:=by simp [T,ij,ik,jk]
  apply F.impossible (T:=T) (by decide:(0:ZMod 2)≠1) (by simp [T]) (by simp [T]) ij big
  intro d L S l M u
  have R:=G T big (by simp [T]) (by simp [T]) d L S u
  have W:=C T big (by simp [T]) (by simp [T]) d L S u
  simp only [T,mem_insert,mem_singleton] at M
  rcases M with rfl|rfl|rfl
  · exact R.1.symm
  · exact R.2.symm
  exact W.2.symm

#print axioms Board.Tag.opposite

end
end Torus.Duplex.Ridge

import TorusFiveArborLockContact
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Contact.separate (C:F.Contact i j x y h P) (odd:2<q) (il:i≠l) (jl:j≠l)
    (X:F.Here i x n P) (Y:F.Here j y n P) (L:F.Here l x n P)
    (U:F.Away i y n P) (V:F.Away l y n P):
    F.S (i,x,u)≠F.S (l,x,v):=by
  intro S
  let T:Finset (Fin t):={i,j,l}
  have big:3≤T.card:=by simp [T,C.ne,il,jl]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hl:l∈T:=by simp [T]
  have sync (d:ℕ) (h:d≤a):F.Sync T d:=by
    induction d with
    | zero=>intro m _ n _;simp [Int.ModEq]
    | succ d ih=>
      have H:=ih (by omega)
      have I:=C.locked odd H big h hi hj
      have E:F.bit d i u=F.bit d l v:=by
        have G:=digitEq (by decide:0<2) h ((ZMod.intCast_eq_intCast_iff _ _ _).mp S)
        rwa [H.matching big h (i,x,u) hi,H.matching big h (l,x,v) hl] at G
      have K:∀w,F.bit d l v=F.bit d l w:=by
        by_cases Z:F.bit d l v=F.bit d i v
        · exact H.bridge big h odd hl hi il.symm C.xy L V X Z
        exact H.against big h odd hl hj jl.symm C.xy L Y V (fun R=>Z (R.trans (I v).symm))
      have D:F.bit d i u=F.bit d l u:=E.trans (K u)
      have J:=H.bridge big h odd hi hl il C.xy X U L D
      have Q (m:Ix q t) (hm:m.1∈T):dig 2 (2^d) (F.h m)=F.bit d i u:=by
        rw [H.matching big h m hm]
        simp only [T,mem_insert,mem_singleton] at hm
        rcases hm with e|e|e
        · rw [e,←J]
        · rw [e,←I,←J]
        rw [e,←K,←E]
      intro m hm n hn
      rw [pow_succ]
      exact advance (H m hm n hn) ((Q _ hm).trans (Q _ hn).symm)
  exact il (F.bin_inj C.xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (i,x,0) hi (l,x,0) hl)))

end
end Torus.Duplex.Ridge

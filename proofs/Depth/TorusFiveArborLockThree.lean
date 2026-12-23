import TorusFiveArborLockFree
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.moveValues (F:Board 3 a (b+1) t) (xy:x≠y)
    (M:F.Moves i x b) (E:F.E (i,x,u)=F.E (j,y,u)):
    ∃v,F.S (i,x,u)≠F.S (i,x,v):=by
  obtain ⟨v,w,N⟩:=M
  by_contra! R
  have K (z):F.E (i,x,z)=F.E (i,x,u):=by
    by_contra Z
    exact F.meeting xy E Z (R z)
  exact N (digitEq (by decide:0<3) (Nat.lt_succ_self b)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp ((K v).trans (K w).symm)))

theorem Board.Contact.paid (C:F.Contact i j x y b P.val) (v:ZMod 3):F.S (i,x,v)∈F.plots x P:=by
  apply F.plotsBill
  apply mem_union_left
  refine mem_filter.mpr ⟨mem_univ _,⟨i,v,rfl⟩,?_⟩
  intro l w E
  simpa [Board.rootAt] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (C.fence (by decide) E.symm)

theorem Board.Contact.three (C:F.Contact i j x y b P.val) (K:F.Inside k x P)
    (ik:i≠k) (M:F.Moves i x b):3≤(F.plots x P).card:=by
  have jk:j≠k:=fun e=>C.B 0 (e.symm ▸ Board.inside_iff.mp K 0)
  have L:∃w,F.S (k,x,w)∈F.plots x P ∧ ∀v,F.S (i,x,v)≠F.S (k,x,w):=by
    rcases C.Y.dichotomy (by decide) k with H|H
    · obtain ⟨v,V⟩:=C.free (by decide) ik jk (Board.inside_iff.mp K) H
      exact ⟨v,F.plotsBill x P (mem_union_left _
        (Board.paired_pool C.xy K (Board.inside_iff.mpr H) v)),V⟩
    exact ⟨0,mem_filter.mpr ⟨mem_univ _,.inr ⟨k,rfl,K 0⟩⟩,
      fun v=>C.separate (by decide) ik jk C.X C.Y (Board.inside_iff.mp K) C.A H⟩
  obtain ⟨w,W,G⟩:=L
  obtain ⟨z,Z⟩:=C.same
  obtain ⟨r,R⟩:=F.moveValues C.xy M Z
  have I:({F.S (i,x,z),F.S (i,x,r),F.S (k,x,w)}:Finset (ZMod (2^a)))⊆F.plots x P:=
    insert_subset (C.paid z) (insert_subset (C.paid r) (singleton_subset_iff.mpr W))
  simpa [R,G] using card_le_card I

end
end Torus.Duplex.Ridge

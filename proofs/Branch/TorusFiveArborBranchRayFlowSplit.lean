import TorusFiveArborReserveNeed
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y q c j u v:ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r:ZMod p} {X Z:ℤ}

def toll (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x d:ℕ) (r:ZMod p):ℕ:=
  load m d r z x+gap m d r z x

def need (p m b D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):ℕ:=
  ∑ w∈Allowed p (b+1),toll p m z x (w.1+D) w.2

def wind (m b D:ℕ) (z:ℕ→ℤ) (i:ZMod p) (x:ℕ):ℕ:=
  ∑ w∈Allowed p (b+1),cross m (w.1+D) w.2 z i x

theorem need_three (m b D:ℕ) (z:ℕ→ℤ) (x:ℕ):
    need 3 m b D z x=Reserve.need m b D z x:=by
  simp only [need,toll,sum_add_distrib,Reserve.need,Reserve.spare,Duet.late]

theorem split (p:ℕ) [Fact p.Prime] (F:ℕ→ZMod p→ℕ) (b D:ℕ):
    ∑ w∈Allowed p (b+2),F (w.1+D) w.2=
      (∑r∈units p,F D r) + ∑ w∈Allowed p (b+1),F (w.1+(D+1)) w.2:=by
  let L:ZMod p→ℕ×ZMod p:=fun t=>(0,t)
  let M:ℕ×ZMod p→ℕ×ZMod p:=fun w=>(w.1+1,w.2)
  have A:Allowed p (b+2)=(units p).image L ∪ (Allowed p (b+1)).image M:=by
    ext ⟨d,r⟩
    cases d with
    | zero=>simp [L,M,allowed_iff,mem_units]
    | succ d=>
      simp only [mem_union,mem_image,L,M,Prod.mk.injEq,Nat.zero_ne_add_one,false_and,
        and_false,exists_false,false_or,Prod.exists,allowed_iff]
      constructor
      · intro P
        exact ⟨d,r,⟨by omega,P.2.imp_right (by omega)⟩,rfl,rfl⟩
      rintro ⟨u,t,⟨U,V⟩,W,rfl⟩
      exact ⟨by omega,V.imp_right (by omega)⟩
  have K:Disjoint ((units p).image L) ((Allowed p (b+1)).image M):=by
    apply disjoint_left.mpr
    intro w W Y
    obtain ⟨u,_,rfl⟩:=mem_image.mp W
    obtain ⟨v,_,E⟩:=mem_image.mp Y
    simp [M,L] at E
  have I:Function.Injective L:=fun _ _ W=>congrArg Prod.snd W
  have J:Function.Injective M:=by
    rintro ⟨a,u⟩ ⟨c,v⟩ E
    simpa [M] using E
  rw [A,sum_union K,sum_image I.injOn,sum_image J.injOn]
  simp only [L,M,zero_add,add_assoc,add_comm 1 D]
end Torus.Pencil.Arbor.Depth.BranchRay.Flow

import TorusFiveFuseTally
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

namespace Group
variable (G:Group z a p)

theorem three (cap:FitsSlots 3 4 4 z) (i j r:K) (nz:r≠0) :
    bill z a p r+6*side G.e r i (G.e i j)+18*#(along G.e G.f i j r)+spent (G.slope i j) r≤27:=by
  let cost:=fun y=>power z (G.point i j false) y 3 r
  let A:=univ.filter (fun l=>G.e (i+1) l=G.e i j+r)
  let B:=univ.filter (fun l=>G.e (i-1) l=G.e i j-r)
  have no:j∉along G.e G.f i j r:=fun h=>(mem_filter.mp h).2.1 rfl
  have H:=G.reserve cost (arrivals z a p r) (fun _ h=>entry h) (fun _ h=>G.outside i j false h)
  have D:∑y∈range 81,cost y≤27:=cap.bound _ (G.small i j false) 3 (by decide) _ (Or.inl nz)
  have M:=G.tally i j A B (along G.e G.f i j r) cost (spent (G.slope i j) r)
    (fun l hl s=>G.first3 s (trio i).2.1.symm (by simpa using (mem_filter.mp hl).2))
    (fun l hl s=>G.first3 s (trio i).2.2.1.symm (by simpa [sub_eq_add_neg] using (mem_filter.mp hl).2))
    (fun l hl s=>G.second3 s (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2.1
      (mem_filter.mp hl).2.2.2) no (by
        unfold spent
        split
        next h=>unfold cost;rw [←h];exact G.third3 i j
        exact Nat.zero_le _)
  rw [add_assoc,add_assoc]
  rw [add_assoc] at M
  exact le_trans (Nat.add_le_add_left M _) (H.trans D)

theorem four (cap:FitsSlots 3 4 4 z) (i j:K):
    bill z a p 0+6*cross G.e i (G.e i j)+18*(same G.e G.f i (G.e i j) (G.f i j)-1)+
    spent (G.slope i j) 0≤81:=by
  let cost:=allFour z (G.point i j false)
  let A:=univ.filter (fun l=>G.e (i+1) l=G.e i j)
  let B:=univ.filter (fun l=>G.e (i-1) l=G.e i j)
  let C:=univ.filter (fun l=>G.e i l=G.e i j ∧ G.f i l=G.f i j)
  have H:=G.reserve cost (arrivals z a p 0) (fun _ h=>entry h) (fun _ h=>G.outside4 i j false h)
  have D:=limit cap (G.small i j false)
  have M:=G.tally i j A B (C.erase j) cost (spent (G.slope i j) 0)
    (fun l hl s=>G.first_all s (trio i).2.1.symm (mem_filter.mp hl).2)
    (fun l hl s=>G.first_all s (trio i).2.2.1.symm (mem_filter.mp hl).2)
    (fun l hl s=>G.second_all s (mem_erase.mp hl).1 (mem_filter.mp (mem_erase.mp hl).2).2.1
      (mem_filter.mp (mem_erase.mp hl).2).2.2) (notMem_erase _ _) (by
        unfold spent
        split
        next h=>
          obtain ⟨r,R⟩:=G.third4 h
          exact R.trans (single_le_sum (f:=fun r=>power z (G.point i j false)
            (G.point i j true) 4 r) (fun _ _=>Nat.zero_le _) (mem_univ r))
        exact Nat.zero_le _)
  rw [card_erase_of_mem (by simp [C]:j∈C),add_assoc] at M
  rw [add_assoc,add_assoc]
  exact le_trans (Nat.add_le_add_left M _) (H.trans D)

#print axioms three
#print axioms four
end Group

end Torus.Pencil.Fuse

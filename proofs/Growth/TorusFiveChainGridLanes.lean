import TorusFiveChainGridHigh
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

def Board.house (B:Board) (r t v:ℤ):=(B.part r t).filter fun j=>B.x j%4=v

variable (B:Board) {i j k:I23} {r t v:ℤ}

theorem Board.house_mem : j∈B.house r t v ↔ j∈B.part r t ∧ B.x j%4=v:=by
  simp [house]

theorem Board.by_house (r t:ℤ) :
    (B.house r t r).card+(B.house r t (r+2)).card=(B.part r t).card:=by
  have E:=card_filter_add_card_filter_not (s:=B.part r t) (fun i=>B.x i%4=r)
  have f : ((B.part r t).filter fun i=>B.x i%4≠r)=B.house r t (r+2):=by
    ext j
    rw [B.house_mem,mem_filter,B.part_mem]
    omega
  rw [f] at E
  exact E

theorem lane_score : ∀z:V,∀b:F,
    (z.1.val%2=b.val→z.2.val%2=1→1≤(rays z ∩ lane (b,1)).card) ∧
    (z.1.val%4=2*b.val→z.2.val%4=2→2≤(rays z ∩ lane (b,1)).card):=by decide +kernel

theorem Board.lane_limit (ai:i∈B.part r t) (v:ℤ) :
    (B.zone 1 (if B.x i%4=v then r else 1-r)).card+
      2*(B.house r (2-t) v).card≤8:=by
  rw [B.part_mem] at ai
  let c:=if B.x i%4=v then r else 1-r
  let d:U:=(↑(c-B.x i),1)
  let S:=B.zone 1 c
  let T:=B.house r (2-t) v
  let pay (j:I23):=(rays (B.vec j-B.vec i) ∩ lane d).card
  have one:∀j∈S,1≤pay j:=by
    intro j hj
    have e:=(B.zone_mem 1 c j).mp hj
    have x:=ZMod.val_intCast (n:=16) (B.x j-B.x i)
    have y:=ZMod.val_intCast (n:=16) (B.y j-B.y i)
    have z:=ZMod.val_intCast (n:=2) (c-B.x i)
    apply (lane_score (B.vec j-B.vec i) d.1).1
    · change ((B.x j:H)-↑(B.x i)).val%2=(↑(c-B.x i):F).val
      rw [←Int.cast_sub];omega
    change ((B.y j:H)-↑(B.y i)).val%2=1
    rw [←Int.cast_sub];omega
  have two:∀j∈T,2≤pay j:=by
    intro j hj
    have e:=(B.house_mem).mp hj
    rw [B.part_mem] at e
    have x:=ZMod.val_intCast (n:=16) (B.x j-B.x i)
    have y:=ZMod.val_intCast (n:=16) (B.y j-B.y i)
    have z:=ZMod.val_intCast (n:=2) (c-B.x i)
    apply (lane_score (B.vec j-B.vec i) d.1).2
    · change ((B.x j:H)-↑(B.x i)).val%4=2*(↑(c-B.x i):F).val
      rw [←Int.cast_sub]
      unfold c at z ⊢
      split_ifs at z ⊢ <;> omega
    change ((B.y j:H)-↑(B.y i)).val%4=2
    rw [←Int.cast_sub];omega
  have D:Disjoint S T:=by
    apply disjoint_left.mpr
    intro j x y
    have q:=(B.zone_mem _ _ _).mp x
    have g:=(B.part_mem _ _ _).mp (B.house_mem.mp y).1
    omega
  obtain ⟨A,hA⟩:=rays64_of_cap B.pt B.ok
  have W:=A.budget i (lane d)
  rw [hA] at W
  calc
    _=(∑_j ∈ S,(1:ℕ))+∑_j ∈ T,(2:ℕ):=by simp [S,T,c,mul_comm]
    _≤(∑j∈S,pay j)+∑j∈T,pay j:=Nat.add_le_add (sum_le_sum one) (sum_le_sum two)
    _=∑j∈S∪T,pay j:=(sum_union D).symm
    _≤∑j∈univ.erase i,pay j:=by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>Nat.zero_le _)
      intro j hj
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      rcases mem_union.mp hj with h|h
      · have:=(B.zone_mem _ _ _).mp h;omega
      have:=(B.part_mem _ _ _).mp (B.house_mem.mp h).1;omega
    _≤8:=W.trans (lanes d)

#print axioms Board.lane_limit
end

end Torus.Chain

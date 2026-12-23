import TorusFiveArborLevelGuard
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {T:ZMod p→ZMod p→Prop} {R:ZMod p→Prop}

/-- In the two-child case the point in the original child is what makes
    the majority strict. -/
theorem blockedAll (G:¬Beyond p a f i U) (C:Present p a (f ∘ put i) U):
    Majority p (a+1) f U:=by
  by_cases L:2<p
  · exact Beyond.blocked L G
  have E:p=2:=by have:=(prime p).two_le;omega
  subst p
  unfold Beyond at G
  push Not at G
  obtain ⟨x,hx,c⟩:=C
  let V:=((range (2^(a+1))).filter fun y=>f y=U)
  let W:=(range (2^a)).image (put (i+1))
  have J:W⊆V:=by
    intro y h
    obtain ⟨u,hu,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (put_lt _ (mem_range.mp hu)),G _ (by simp) _ (mem_range.mp hu)⟩
  have B:put i x∉W:=by
    intro h
    obtain ⟨u,_,L⟩:=mem_image.mp h
    have T:=congrArg (fun y:ℕ=>(y:ZMod 2)) L
    simp only [put_cast] at T
    simp at T
  have A:put i x∈V:=mem_filter.mpr ⟨mem_range.mpr (put_lt i hx),c⟩
  have Wc:W.card=2^a:=by
    have inj:Function.Injective (put (i+1)):=by
      intro x y h
      unfold put at h
      omega
    rw [show W=(range (2^a)).image (put (i+1)) from rfl,card_image_of_injective _ inj,card_range]
  have K:=card_le_card (insert_subset A J)
  rw [card_insert_of_notMem B,Wc] at K
  change 2^(a+1)<2*V.card
  rw [pow_succ']
  omega

theorem combineAll (g:Poll p a f T) (v:Tint p (a+1) d z f)
    (H:Feasible p (a+1) n z) (here:∀A,R A → Present p (a+1) f A)
    (up:∀u B,T u B → Beyond p a f u B → R B):Vote p (a+1) f R:=by
  obtain ⟨i,m⟩:=g.some_move
  obtain ⟨C,c,b⟩:=g.advance m
  refine ⟨⟨C,up i C c b⟩,here,?_⟩
  intro A s
  by_cases all:∀u:F,Moves p a (f ∘ put u) → Solo (T u) A
  · exact g.unanimous v H all
  unfold Solo at all
  push Not at all
  obtain ⟨l,w,B,W,N⟩:=all
  exact ⟨B,N,blockedAll (fun out=>N (s B (up l B W out))) ((g.vote l w).here B W)⟩

#print axioms blockedAll
#print axioms combineAll

end Depth

end Torus.Pencil.Arbor

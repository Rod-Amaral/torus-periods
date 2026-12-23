import TorusFiveVoteOffer
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}
variable {V:ZMod p→ZMod p→Prop} {W:ZMod p→Prop}

theorem Poll.unanimous (g:Poll p a f V) (v:Tint p (a+1) d z f) (h:Feasible p (a+1) n z)
    (single:∀ u:F, Moves p a (f ∘ put u) → Solo (V u) A) :
    ∃ B, B≠A ∧ Majority p (a+1) f B := by
  by_cases all:∀ i:F, Moves p a (f ∘ put i)
  · have common (i:F) : Present p a (f ∘ put i) A := by
      obtain ⟨B,e⟩ := (g.vote i (all i)).any
      rw [←single i (all i) B e]
      exact (g.vote i (all i)).here B e
    obtain ⟨B,n,b⟩ := (g.vote 0 (all 0)).only A (single 0 (all 0))
    refine ⟨B,n,all_majority (fun i => ?_)⟩
    obtain ⟨C,m,c⟩ := (g.vote i (all i)).only A (single i (all i))
    rwa [v.agree_heavy h common c b m n] at c
  push Not at all
  obtain ⟨j,no⟩ := all
  have fixed : Solid p a (f ∘ put j) (f (put j 0)) := by
    intro x hx
    by_contra v
    exact no ⟨x,hx,0,Nat.pow_pos (prime p).pos,v⟩
  exact g.with_solid single fixed

theorem Poll.combine (ho:2<p) (g:Poll p a f V) (v:Tint p (a+1) d z f)
    (h:Feasible p (a+1) n z) (here:∀ A, W A → Present p (a+1) f A)
    (up:∀ u B, V u B → Beyond p a f u B → W B) : Vote p (a+1) f W := by
  obtain ⟨i,m⟩ := g.some_move
  obtain ⟨C,c,d⟩ := g.advance m
  refine ⟨⟨C,up i C c d⟩,here,?_⟩
  intro A s
  by_cases all:∀ u:F, Moves p a (f ∘ put u) → Solo (V u) A
  · exact g.unanimous v h all
  push Not at all
  obtain ⟨l,w,failure⟩ := all
  exact g.force ho w s up failure

theorem Tint.same_maj (ha:0<a) (v:Tint p (a+2) d z f)
    (h:Feasible p (a+2) n z) (small:n<heightIndex p (a+1)+d+2)
    (b:Majority p (a+1) (f ∘ put i) B) (c:Solid p (a+1) (f ∘ put j) C) : B=C := by
  by_cases e:i=j
  · subst j; exact b.unique c.many
  by_contra n
  let S := (range (p^(a+1))).filter fun y => f (put i y)=B
  have w : Cohort (a+1) d z j i (B.val-C.val) S := by
    intro x hx y hy
    obtain ⟨u,t⟩ := mem_filter.mp hy
    have e : f (put j x) = C := c x hx
    simpa only [e,t] using v _ (put_lt j hx) _ (put_lt i (mem_range.mp u))
  apply small.not_ge (w.price ha (filter_subset _ _) b h e ?_)
  simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact sub_ne_zero.mpr n

#print axioms Poll.combine
#print axioms Tint.same_maj
end Torus.Pencil

import TorusFiveNextLimit
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


structure Side (z:ℕ→ℤ) : Prop where
  act:∀i:T,Active (root 3 (child z i))
  avoid:∃t:T,∀i j:T,color z i j≠t
  pick:∃i j t:T,t≠j ∧ color z i t=color z i j ∧
    0<cross 1 1 1 z i j.val ∧ 0<cross 1 1 2 z i j.val ∧
    cross 1 1 1 z i j.val + cross 1 1 2 z i j.val ≤ 3

theorem Margin.outcome (h:Margin a n z s) :
    Prefix 3 (a+2) 2 z ∨ Side z := by
  obtain ⟨H⟩:=tiles_exist h.ok
  have high (x:ℕ) (hx:x<3^(a+2)) : load (a+2) 1 (-s) z x ≤ 3*3^a := by
    rw [←pow_succ']
    exact load_any h.ok.free hx (neg_ne_zero.mpr h.ne)
  have f:=H.cross h.ok.lip h.flat
  have g:=strip_all H.m H.r s h.ne (fun i=>by
    obtain ⟨A,B⟩:=h.bound h.cap i (H.A i)
    obtain ⟨C,D⟩:=h.bound high i (H.A i)
    have E:=(h.bound h.cap i (H.C i)).1
    have F:=(h.bound high i (H.C i)).1
    simp only [f] at A B C D E F
    refine ⟨A,E,C,F,fun e=>?_⟩
    have t:=B (H.inactive e)
    have u:=D (H.inactive e)
    unfold Tiles.m at t u ⊢
    omega)
  rcases g with g|⟨g,⟨t,tg⟩,i,x,y,b⟩
  · exact .inl (h.ok.live_join h.flat h.live (fun i=>
      fixed_low (Lip.sub h.ok.lip i) (H.inactive (g i)) a))
  right
  refine ⟨fun i=>⟨H.A i,H.C i,g i⟩,⟨t,fun i j e=>?_⟩,i,H.A i,H.B i,H.diff _,H.same _,?_⟩
  · rcases H.two i j with F|F
    · exact (tg i).1 (F.symm.trans e)
    exact (tg i).2 (F.symm.trans e)
  simp only [f]
  exact ⟨x,y,b⟩

#print axioms Margin.outcome

end Torus.Pencil.Trio

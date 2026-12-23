import TorusFiveDepthCenter
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (G:Team n z)
include G

omit G in
theorem missing (i:T) : ∃ c:T,countC z i c≠4 := by
  by_contra! h
  have E:∑c:T,countC z i c=9:=by
    simp only [countC]
    rw [sum_comm]
    simp_rw [show ∀j:T,(∑c:T,∑u:T,if color (child z i) j u=c then (1:ℕ) else 0)=3 by
      intro j;rw [sum_comm];simp [ZMod.card]]
    simp [ZMod.card]
  simp [h,ZMod.card] at E

theorem Team.select (i:T) :
    ∃ c:T,countC z i c=4 ∧ ∀ l:T,l≠i→∀v:T,countC z l v≠4→v=c := by
  obtain ⟨H⟩:=label_exists (G.ok.restrict i) (G.act i)
  obtain ⟨j,p⟩:=(G.shape H).2
  let c:=color (child z i) j (H.A j)
  refine ⟨c,?_,?_⟩
  · have g:2≤countC z i c:=by
      unfold countC
      exact le_trans (at_least _ _ (H.diff j) (H.same j))
        (single_le_sum (f:=fun t=>freq (child z i) t c) (fun _ _=>Nat.zero_le _) (mem_univ j))
    have:=G.count i c
    omega
  intro l li v u
  by_contra ne
  obtain ⟨s,si,sl⟩:=other li
  let r:=(v-c)/(l-i)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  have d:color (child z i) j (H.A j)+r*(l-i)=v:=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr li)]
    exact add_sub_cancel _ _
  have g:=G.center H p nr
  rw [G.cross _ _ _ l s _ li si sl,d] at g
  have:=G.count s (color (child z i) j (H.A j)+r*(s-i))
  have V:=G.count l v
  exact u (by omega)

theorem Team.impossible : False := by
  obtain ⟨c,f,b⟩:=G.select 0
  obtain ⟨s,_,e⟩:=G.select 1
  obtain ⟨t,tv⟩:=missing (z:=z) 2
  obtain ⟨u,uv⟩:=missing (z:=z) 0
  have m:u=c:=(e 0 (by decide) u uv).trans
    ((e 2 (by decide) t tv).symm.trans (b 2 (by decide) t tv))
  exact uv (m.symm ▸ f)

#print axioms Team.impossible

end Torus.Pencil.Trio.Deeper

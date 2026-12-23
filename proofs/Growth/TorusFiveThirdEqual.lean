import TorusFiveThirdLimited
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

variable (P:Limited A N Z a n z r) (v:Tint 3 (a+6) 2 z f)
    (m:∀i:T,offOne (a+3) (f ∘ put i) c)
include P v m

theorem Limited.others (e:¬Solid 3 (a+5) (f ∘ put i) c) (li:l≠i) :
    ¬Solid 3 (a+5) (f ∘ put l) c:=by
  intro u
  obtain ⟨j,k,t,_,h,w,_⟩:=P.find v (m i) e
  have E:=h.thin P.ok.lip P.pre P.bill (fun x hx=>neighbors_one (a:=a+3) v P.pre
    (put_lt j (put_lt k hx)) (w x hx) (fun l=>(m l).vote.1) li u)
  exact E.unpin P.top P.bound h.sub h.live h.pre P.nr
    (h.touched P.ok.lip P.nr (fun _ hx=>.inl (P.cap _ (put_lt i (put_lt j (put_lt k hx))))))

theorem Limited.equal (e:¬Solid 3 (a+5) (f ∘ put i) c) (li:l≠i) {y:ℕ} (hy:y<3^(a+5))
    (ne:f (put l y)≠c) : f (put l y)-c=r*(l-i):=by
  obtain ⟨j,k,t,_,h,w,_⟩:=P.find v (m i) e
  have E:=h.even P.ok.lip P.pre P.bill (fun x hx=>neighbors_cap (a:=a+3) v P.pre
    (put_lt j (put_lt k hx)) (w x hx) (fun l=>(m l).vote.1))
  let s:=(f (put l y)-c)/(l-i)
  have ns:s≠0:=div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  have rel:f (put l y)-c=s*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  by_contra no
  have sr:s≠r:=fun eq=>no (eq ▸ rel)
  have V:=h.sub
  rw [show n+6+(a+1)=n+7+a by omega] at V
  apply E.unpin P.top P.bound V h.live h.pre
  intro u nu
  rcases (by decide:∀r s u:T,r≠0→ s≠0→ s≠r→ u≠0→ u=r ∨ u=s) r s u P.nr ns sr nu with rfl|rfl
  · exact h.touched P.ok.lip nu (fun _ hx=>.inl (P.cap _ (put_lt i (put_lt j (put_lt k hx)))))
  apply h.touched P.ok.lip nu
  intro x hx
  have X:=put_lt j (put_lt k hx)
  exact .inr ⟨load_any P.ok.free (put_lt i X) nu,adjacent_nonzero v X (w x hx) hy li rel⟩

theorem Limited.solid (l:T) : Solid 3 (a+5) (f ∘ put l) c:=by
  by_contra e
  let i:=l+1
  let j:=l-1
  have il:i≠l:=by simp [i]
  have jl:j≠l:=by simp [j]
  have ij:i≠j:=(by decide:∀l:T,l+1≠l-1) l
  have a:=P.others v m e il
  have b:=P.others v m e jl
  unfold Solid at e
  push Not at e
  obtain ⟨x,hx,w⟩:=e
  have u:=P.equal v m a il.symm hx w
  have g:=P.equal v m b jl.symm hx w
  have e:=mul_left_cancel₀ P.nr (u.symm.trans g)
  apply ij
  exact sub_right_inj.mp e

#print axioms Limited.solid

end Torus.Pencil.Trio.Deeper

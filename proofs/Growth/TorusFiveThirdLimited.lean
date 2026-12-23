import TorusFiveThirdBoard
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

theorem neighbors_one (v:Tint 3 (a+3) d z f) (p:Prefix 3 (a+3) d z)
    (hx:x<3^(a+2)) (ex:f (put i x)=c)
    (g:∀l:T,8*3^a≤groupSize 3 (a+2) (f ∘ put l) c)
    (li:l≠i) (s:Solid 3 (a+2) (f ∘ put l) c) :
    cross (a+2) d 1 z i x+cross (a+2) d 2 z i x ≤ 3^a := by
  obtain ⟨t,ti,tl⟩:=other li
  have b:=adjacent_mass v p hx ex ti
  have e:=adjacent_mass v p hx ex li
  rw [groupSize,filter_true_of_mem (fun x hx=>s x (mem_range.mp hx)),card_range] at e
  rw [pow_succ' 3 (a+1),pow_succ' 3 a] at b
  have:=g t
  have Y (r:T):cross (a+2) d r z i x=mass 3 (a+2) d z i x r l+mass 3 (a+2) d z i x r t:=by
    change (∑k:T,mass 3 (a+2) d z i x r k)=_
    rw [three i l t li.symm ti.symm tl.symm,sum_insert (by simp [li.symm,ti.symm]),
      sum_insert (by simp [tl.symm]),sum_singleton]
    simp [mass]
  rw [Y,Y]
  omega

theorem Duo.touched (h:Duo A N Z a n (child z i) j k t)
    (hz:Lip 3 z) (nr:r≠0)
    (ext:∀x<3^(a+3), load (a+6) 2 r z (put i (tip j k x))<3^(a+5) ∨
      (load (a+6) 2 r z (put i (tip j k x))≤3^(a+5) ∧ 0<cross (a+5) 2 r z i (tip j k x))) :
    Pin (a+1) (kernelRow a z i j k) r:=by
  intro x hx
  have g:=ext x hx
  unfold tip at g
  rw [load_step hz,h.cash (d:=1) hx nr (by omega),pow_succ' 3 (a+4),
    pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at g
  change load (a+3) 1 r (shift a (child (child z i) j) k) x < 3^(a+2)
  omega

structure Limited (A N:ℕ) (Z:ℕ→ℤ) (a n:ℕ) (z:ℕ→ℤ) (r:T) : Prop extends Board A N Z a n z where
  nr:r≠0
  cap:∀x<3^(a+6),load (a+6) 2 r z x<3^(a+5)
  bill:Bill a n 1 z

#print axioms neighbors_one
#print axioms Duo.touched

end Torus.Pencil.Trio.Deeper

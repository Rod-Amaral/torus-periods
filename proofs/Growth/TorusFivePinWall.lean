import TorusFivePinBound
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

theorem adjacent_nonzero (v:Tint 3 (a+1) d z f) (hx:x<3^a)
    (ex:f (put i x)=c) {y:ℕ} (hy:y<3^a) (li:l≠i)
    (rel:f (put l y)-c=r*(l-i)) :
    0<cross a d r z i x := by
  have P:0<groupSize 3 a (f ∘ put l) (f (put l y)):=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hy,rfl⟩⟩
  have S:mass 3 a d z i x r l≤cross a d r z i x:=
    single_le_sum (f:=mass 3 a d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  exact P.trans_le ((v.count hx ex li rel).trans S)

theorem Duo.isolate (h:Duo A N Z a n (child z i) j k t)
    (H:Feasible 3 (a+6) (n+4+5+(a+2)) z) (B:Prefix 3 (a+6) 2 z) (p:Invoice a n z)
    (v:Tint 3 (a+6) 2 z f)
    (ex:∀x<3^(a+3), f (put i (tip j k x))=c)
    (g:∀l:T,8*3^(a+3)≤groupSize 3 (a+5) (f ∘ put l) c)
    (li:l≠i) : Solid 3 (a+5) (f ∘ put l) c := by
  intro y hy
  change f (put l y)=c
  by_contra e
  let r:=(f (put l y)-c)/(l-i)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr li)
  have b:=h.weak H.lip B p (fun x hx=>neighbors_cap (a:=a+3) v B
    (put_lt j (put_lt k hx)) (ex x hx) g)
  apply b.unpin h.win.top h.win.bound h.sub h.live h.pre nr
  intro x hx
  have f1:=put_lt j (put_lt k hx)
  have q:=adjacent_nonzero (i:=i) (r:=r) v f1 (ex x hx) hy li
    (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  have w:=load_any (d:=2) H.free (put_lt i f1) nr
  rw [load_step H.lip,h.cash (d:=1) hx nr (by omega),pow_succ' 3 (a+4),
    pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at w
  change load (a+3) 1 r (shift a (child (child z i) j) k) x < 3^(a+2)
  omega

#print axioms Duo.isolate

end Torus.Pencil.Trio.Deeper

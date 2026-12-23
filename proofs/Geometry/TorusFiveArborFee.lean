import TorusFiveArborInbound
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def leads (z:ℕ→ℤ) (p:ℤ) (i u:K):=focus (scene (design (child z i) p) u)

theorem Family.hit (F:Family z B C p) (L:leads z p i u):
    ∃x<81, child z i x≡augment p 2 u [ZMOD (3:ℤ)^3]:=by
  by_contra! h
  have E:=(F.level i).tally u
  rw [group_eq,sum_eq_zero (fun x hx=>ite_eq_right (h x (mem_range.mp hx)))] at E
  have:=(survey L).1
  omega

theorem Family.fee (F:Family z B C p) (L:leads z p i u) (n:r≠0):
    loss (child z i) (next4 z C i) (augment p 2 u) r=
      weightAt z p (i+1) (u+r)+weightAt z p (i-1) (u-r):=by
  obtain ⟨x,hx,E⟩:=F.hit L
  obtain ⟨_,A,B,_⟩:=Group.trio i
  have X:Torus.Tree.cross 4 3 r z i x=3*(weightAt z p (i+1) (u+r)+weightAt z p (i-1) (u-r)):=by
    unfold Torus.Tree.cross
    rw [sum3 _ i,F.inbound E A.symm r,F.inbound E B.symm r]
    simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,zero_add,
      add_sub_cancel_left,mul_one,sub_right_comm i 1 i,sub_self,zero_sub,mul_neg,
      ←sub_eq_add_neg,mul_add]
  have J:=(F.site.state.share F.site.ok.lip hx
    (approved F.high.le (.inl n)) i)
  unfold loss next4
  rw [account_at (F.level i).site.state hx F.high.le (.inl n) E]
  have W:C (put i x) 3 r=81:=F.funds _ (put_lt i hx) 3 (by decide) r n
  unfold next4 Torus.Pencil.Arbor.next
  rw [X,W] at J ⊢
  omega

#print axioms Family.fee

end Torus.Pencil.Fuse.Arbor

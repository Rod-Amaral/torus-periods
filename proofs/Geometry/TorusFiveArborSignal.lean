import TorusFiveArborTotals
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Cluster.range4 (G:Cluster z B C p i u)
    (Q:child z (i+1) x≡augment (augment p 2 u) 3 v [ZMOD (3:ℤ)^4]) (r:K):
    24≤Torus.Tree.cross 4 4 r z (i+1) x ∧ Torus.Tree.cross 4 4 r z (i+1) x≤63:=by
  have E:=(G.family.level (i-1)).spread G.family.high G.minus.1 G.equal.2 (v+r)
  have D:=(G.family.level i).ceiling G.fifth.1 (v-r)
  rw [outside4 G.family.pre.flat G.family.site.ok.lip Q,(by decide:∀i:K,i+1+1=i-1) i,
    add_sub_cancel_right]
  omega

structure Signal (z:ℕ→ℤ) (C:Policy 3) (x:ℕ):Prop where
  bound : x<3^5
  counts : amount 5 z (z x)=219 ∧ ∀r:K,r≠0 → amount 5 z (augment (z x) 3 r)=12
  enough : ∀r:K,r≠0 → 24≤C x 4 r
  shortfall : ∃r:K,r≠0 ∧ C x 4 r<72

set_option maxHeartbeats 1000000
theorem Cluster.signal (G:Cluster z B C p i u):∃x,Signal z C x:=by
  have H:=G.family.level (i+1)
  have N:=H.noFour G.high G.plus.1 G.equal.1.1 G.equal.1.2
  obtain ⟨v,V⟩:=not_forall.mp N
  have M:=H.spread G.family.high G.plus.1 G.equal.1 v
  obtain ⟨x,hx,Q⟩:=member4 (lt_of_lt_of_le (by decide:0<24) M.1)
  have W:child z (i+1) x ≡ augment p 2 u [ZMOD (3:ℤ)^3]:=
    (Q.of_dvd (pow_dvd_pow _ (by decide:3≤4))).trans (keep (augment p 2 u) 1 v).symm
  have hx':=put_lt (i+1) hx
  refine ⟨_,hx',G.distribution W,?_,?_⟩
  · intro r nr
    have X:=G.family.site.state.share G.family.site.ok.lip hx (approved G.high.le (.inl nr)) (i+1)
    exact (G.range4 Q r).1.trans ((Nat.le_add_right _ _).trans X)
  by_contra! L
  apply V
  intro r nr
  have J:=L r nr
  have U:C (put (i+1) x) 4 r≤81:=
    (G.family.site.state.valid hx' (approved G.high.le (.inl nr))).2
  obtain ⟨D,E⟩:=G.range4 Q r
  rw [account_at H.site.state hx G.high.le (.inl nr) Q]
  unfold next4 Torus.Pencil.Arbor.next
  omega

theorem signal243 (H:Site 3 5 B z C) (I:Intact 3 5 4 C) (P:Prefix 3 5 3 z)
    (g:4<B):∃x,Signal z C x:=by
  obtain ⟨i,u,G⟩:=(makeFamily H I P (by omega)).cluster g
  exact G.signal

#print axioms signal243

end Torus.Pencil.Fuse.Arbor

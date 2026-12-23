import TorusFiveArborCluster
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Family.scale (F:Family z B C p) (j k r:K) (x y:ℕ):
    z (put k y) ≡ augment (z (put j x)) 3 r [ZMOD (3:ℤ)^4] ↔
      child z k y ≡ augment (child z j x) 2 r [ZMOD (3:ℤ)^3]:=by
  have E:=rootDiff F.pre.flat F.site.ok.lip j k x y
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  unfold augment
  norm_num
  constructor
  · rintro ⟨l,H⟩
    exact ⟨l,by linarith⟩
  rintro ⟨l,H⟩
  exact ⟨l,by linarith⟩

theorem Family.totals (F:Family z B C p)
    (Q:child z j x≡augment p 2 u [ZMOD (3:ℤ)^3]) (i r:K):
    amount 5 z (augment (z (put j x)) 3 r)=
      3*(weightAt z p i (u+r)+weightAt z p (i+1) (u+r)+weightAt z p (i-1) (u+r)):=by
  have P:augment (child z j x) 2 r ≡ augment p 2 (u+r) [ZMOD (3:ℤ)^3]:=
    (Q.add_right _).trans (aug_plus p 2 u r)
  have D (k:K): (∑y∈range (3^4),if z (put k y)≡augment (z (put j x)) 3 r [ZMOD (3:ℤ)^4] then 1 else 0)
      =3*weightAt z p k (u+r):=by
    rw [weightAt,←(F.level k).tally,←group_change P,group_eq]
    simp only [F.scale]
    rfl
  unfold amount
  rw [sum_digits 3 4,sum3 _ i,D,D,D,mul_add,mul_add]

theorem Cluster.distribution (G:Cluster z B C p i u)
    (Q:child z j x≡augment p 2 u [ZMOD (3:ℤ)^3]):
    amount 5 z (z (put j x))=219 ∧
    ∀r:K,r≠0 → amount 5 z (augment (z (put j x)) 3 r)=12:=by
  have H:=G.family.totals Q i
  constructor
  · have D:=H 0
    rw [add_zero,show augment (z (put j x)) 3 0=z (put j x) by simp [augment],weightAt,
      weightAt,weightAt,(readAt G.fifth.1 (by decide) (by decide)).1,
      (readAt G.plus.1 (by decide) (by decide)).1,(readAt G.minus.1 (by decide) (by decide)).1] at D
    exact D
  intro r nr
  rw [H]
  rcases digits r with rfl|rfl|rfl
  · contradiction
  · rw [G.fifth.2.1,G.plus.2.1,G.minus.2.1]
  rw [(by decide:∀i:K,i+2=i-1) u,G.fifth.2.2,G.plus.2.2,G.minus.2.2]

#print axioms Cluster.distribution

end Torus.Pencil.Fuse.Arbor

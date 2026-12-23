import TorusFiveArborReduce
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

abbrev next4 (z:ℕ→ℤ) (C:Policy 3) (i:K):Policy 3:=Torus.Pencil.Arbor.next 4 z C i

/-- At each child count all three output residues relative to the same p. -/
structure Family (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (p:ℤ):Prop where
  site : Site 3 5 B z C
  high : 3<B
  funds : Intact 3 5 4 C
  pre : Prefix 3 5 3 z
  shared : ∀i:K,∀x<81, child z i x≡p [ZMOD (3:ℤ)^2]

theorem splitRoot (P:Prefix 3 5 3 z) (L:Lip 3 z) (i j:K) (x y:ℕ):
    z (put j y)-z (put i x)=3*(child z j y-child z i x):=by
  have E:root 3 z j=root 3 z i:=Classical.byContradiction fun h=>P.flat ⟨j,i,h⟩
  rw [digit_div L j y,digit_div L i x,E]
  norm_num;ring

theorem makeFamily (S:Site 3 5 B z C) (I:Intact 3 5 4 C) (P:Prefix 3 5 3 z) (G:3<B):
    Family z B C (child z (0:K) 0):=by
  refine ⟨S,G,I,P,?_⟩
  intro i x hx
  have D:=P _ (put_lt i hx) _ (put_lt (0:K) (by decide:0<3^4))
  rw [splitRoot P S.ok.lip,pow_succ' _ 2] at D
  exact Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)≠0) D)

theorem Family.level (F:Family z B C p) (i:K):
    Level (child z i) B (next4 z C i) p:=by
  refine ⟨F.site.step F.pre.flat i,by have:=F.high;omega,?_,F.pre.down F.site.ok.lip i,?_⟩
  · have J:Intact 3 5 3 C:=fun _ hx _ he _ hn=>F.funds _ hx _ (by omega) _ hn
    exact J.step F.pre i
  intro h j
  exact Wing.nine (fun l k=>F.shared i _ (lt h j l k))

#print axioms Family.level
#print axioms makeFamily

end Torus.Pencil.Fuse.Arbor

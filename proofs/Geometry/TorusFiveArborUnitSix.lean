import TorusFiveArborUniform
import TorusFivePinAll
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

abbrev toFive (z:ℕ→ℤ) (C:Policy 3) (i:K):Policy 3:=Torus.Pencil.Arbor.next 5 z C i

def space6 (C:Policy 3) (f:ℕ→K) (e:K):Prop :=
  ∀x<729,f x=e → ∀r:K,r≠0 → 225≤C x 3 r

structure Unit6 (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (f:ℕ→K) (e i:K):Prop where
  site : Site 3 6 B z C
  high : 3<B
  funds : Intact 3 6 3 C
  pre : Prefix 3 6 2 z
  left : Leftover 2 B z
  tint : Tint 3 6 2 z f
  space : space6 C f e
  few : offOne 3 (f ∘ put i) e
  rest : ∀l:K,l≠i → Solid 3 5 (f ∘ put l) e

theorem Unit6.group (H:Unit6 z B C f e i) (a:K):
    (if a=i then 216 else 243) ≤ groupSize 3 5 (f ∘ put a) e:=by
  split
  next v=>subst a;exact H.few.vote.1
  next v=>
    rw [groupSize,filter_true_of_mem (fun _ hx=>H.rest a v _ (mem_range.mp hx)),card_range]
    exact le_rfl

theorem Unit6.sum (H:Unit6 z B C f e i) (X:x<243) (T:f (put l x)=e):
    Torus.Tree.cross 5 2 1 z l x + Torus.Tree.cross 5 2 2 z l x ≤ if l=i then 0 else 27:=by
  have E (a:K) (L:a≠l):mass 3 5 2 z l x 1 a+mass 3 5 2 z l x 2 a≤ if a=i then 27 else 0:=by
    have V:=adjacent_mass (a:=5) H.tint H.pre X T L
    have U:=H.group a
    norm_num at V
    by_cases R:a=i <;> simp only [R,↓reduceIte] at U V ⊢ <;> omega
  have F (r:K):mass 3 5 2 z l x r l=0:=by simp [mass]
  change (∑a:K,mass 3 5 2 z l x 1 a)+(∑a:K,mass 3 5 2 z l x 2 a)≤_
  rw [sum3 _ l,sum3 _ l,F,F]
  have A:=E (l+1) (by simp)
  have D:=E (l-1) (by simp)
  have U: (if l+1=i then 27 else 0)+(if l-1=i then 27 else 0)≤ (if l=i then 0 else 27):=
    (by decide:∀i l:K,(if l+1=i then 27 else 0)+(if l-1=i then 27 else 0)≤ (if l=i then 0 else 27)) i l
  omega

theorem charge27 (L:Lip 3 z) (i r:K) (x:ℕ):27∣Torus.Tree.cross 5 2 r z i x:=by
  apply dvd_sum
  intro l _
  rw [sum_digits 3 4]
  apply dvd_sum
  intro j _
  rw [sum_digits 3 3]
  apply dvd_sum
  intro k _
  simp only [digitCharge L i j k l r x,sum_const,card_range,smul_eq_mul]
  exact dvd_mul_right _ _

theorem Unit6.margins (H:Unit6 z B C f e i) (L:l≠i):margins (toFive z C l):=by
  intro x hx
  have E:=H.sum hx (show f (put l x)=e from H.rest l L x hx)
  rw [ite_eq_right L] at E
  obtain ⟨a,A⟩:=charge27 H.site.ok.lip l 1 x
  obtain ⟨b,D⟩:=charge27 H.site.ok.lip l 2 x
  unfold toFive Torus.Pencil.Arbor.next
  rw [H.funds _ (put_lt l hx) _ (by decide) _ (by decide),
      H.funds _ (put_lt l hx) _ (by decide) _ (by decide)]
  norm_num
  omega

theorem Unit6.outside (H:Unit6 z B C f e i) (L:l≠i):Prefix 3 5 3 (child z l):=by
  have I:Intact 3 6 2 C:=fun _ hx _ hd _ hn=>H.funds _ hx _ (by omega) _ hn
  have Q:Prefix 3 5 2 (child z l):=by
    have V:=H.tint.down H.site.ok.lip l
    intro x hx y hy
    exact (V.diff hx hy).mp ((H.rest l L x hx).trans (H.rest l L y hy).symm)
  exact uniform5 (H.site.step H.pre.flat l) H.high (I.step H.pre l) Q
    (H.left.move H.site.ok.lip H.pre l) (H.margins L)

#print axioms Unit6.outside

end Torus.Pencil.Fuse.Arbor

import TorusFiveWingSummary
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

abbrev Quad:=K×K×K×K
def index (x:Quad):=addr x.1 x.2.1 x.2.2.1 x.2.2.2

theorem distinct : Function.Injective index:=by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,l⟩ H
  change addr a b c d=addr e f g l at H
  have E:a=e:=by simpa only [addr,put_cast] using congrArg (fun x:ℕ=>(x:K)) H
  have F:b=f:=by
    have V:=congrArg (fun x:ℕ=>x/3) H
    simp only [addr,put_div] at V
    simpa only [put_cast] using congrArg (fun x:ℕ=>(x:K)) V
  subst e;subst f
  have P:(c,d)=(g,l):=Envelope.inj a b H
  exact congrArg (fun z=> (a,b,z)) P

theorem all_idx : univ.image index=range 81:=by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨⟨a,b,c,d⟩,_,rfl⟩:=mem_image.mp hx
    exact mem_range.mpr (lt a b c d)
  rw [card_range,card_image_of_injective _ distinct,card_univ]
  simp [Quad,Fintype.card_prod,ZMod.card]

theorem total_grid (f:ℕ→ℕ):
    ∑x∈range 81,f x=∑a:K,∑b:K,∑c:K,∑d:K,f (addr a b c d):=by
  rw [←all_idx,sum_image distinct.injOn]
  simp only [Quad,Fintype.sum_prod_type,index]

theorem address_eq : ∀a b c d h i:K,
    ((addr a b c d:ℤ) ≡ stem h i [ZMOD 9]) ↔ a=h ∧ b=i:=by
  decide +kernel

theorem apart_low (A B j k h i:K) (N:A≠h):
    Exact 3 0 ((addr A B j k:ℤ)-stem h i):=by
  refine ⟨by simp,?_⟩
  intro H
  have V:(((addr A B j k:ℤ)-stem h i:ℤ):K)=0:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((addr A B j k:ℤ)-stem h i) 3).mpr H
  apply N
  simpa [stem,addr,put_cast] using sub_eq_zero.mp (show (addr A B j k:K)-(stem h i:K)=0 by simpa using V)

theorem apart_next (h B j k i:K) (N:B≠i):
    Exact 3 1 ((addr h B j k:ℤ)-stem h i):=by
  refine ⟨?_,fun W=>N ((address_eq h B j k h i).mp (Int.modEq_iff_dvd.mpr W).symm).2⟩
  refine ⟨(B.val:ℤ)+3*(j.val+3*(k.val:ℤ))-i.val,?_⟩
  simp only [stem,addr,put,ZMod.val_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero];ring

#print axioms total_grid

end Torus.Pencil.Fuse.Wing

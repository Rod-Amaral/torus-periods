import TorusFiveArborWordOrder
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

theorem unique:Function.Injective (number (p:=p) (k:=k)):=by
  intro x y H
  by_contra W
  have B:∃i:Fin k,x i≠y i:=by
    by_contra! R
    exact W (funext R)
  obtain ⟨i,U,V⟩:=Finset.exists_min_image (univ.filter fun i=>x i≠y i) (fun i=>i)
    (by obtain ⟨j,J⟩:=B;exact ⟨j,mem_filter.mpr ⟨mem_univ _,J⟩⟩)
  have D (j:Fin k) (J:j< i):x j=y j:=by
    by_contra M
    exact J.not_ge (V j (mem_filter.mpr ⟨mem_univ _,M⟩))
  have L:(x i).val≠(y i).val:=fun M=>(mem_filter.mp U).2 (ZMod.val_injective p M)
  rcases lt_or_gt_of_ne L with N|N
  · exact H.not_lt ((smaller x y).mpr ⟨i,N,D⟩)
  exact H.symm.not_lt ((smaller y x).mpr ⟨i,N,fun j J=>(D j J).symm⟩)

theorem realize {k:ℕ} (H:n<p^k):∃x:Word p k,number x=n:=by
  induction k generalizing n with
  | zero=>exact ⟨fun _=>0,by simp [number,show n=0 from by simpa using H]⟩
  | succ k ih=>
    have h:0<p^k:=pow_pos (Fact.out:p.Prime).pos _
    obtain ⟨x,X⟩:=ih (Nat.mod_lt n h)
    have D:n/p^k<p:=(Nat.div_lt_iff_lt_mul h).mpr (by rwa [←pow_succ'] )
    refine ⟨append (n/p^k:ℕ) x,?_⟩
    rw [digits,X,ZMod.val_natCast_of_lt D,mul_comm]
    exact Nat.div_add_mod n (p^k)

def start (p k t:ℕ) [Fact p.Prime]:Finset (Word p k):=
  univ.filter fun x=>number x<t

theorem mem_start:x∈start p k t ↔ number x<t:=by simp [start]

theorem size (U:t≤p^k):(start p k t).card=t:=by
  have T:(start p k t).image number=range t:=by
    ext n
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨x,X,rfl⟩
      exact mem_start.mp X
    intro N
    obtain ⟨x,X⟩:=realize (N.trans_le U)
    exact ⟨x,mem_start.mpr (X.trans_lt N),X⟩
  rw [←card_image_of_injective _ unique,T,card_range]

#print axioms size

end Torus.Compression.Sums

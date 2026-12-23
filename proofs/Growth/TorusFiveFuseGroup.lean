import TorusFiveFuseEarns
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

def addr (a i j k:K) := put a (put i (put j k.val))
theorem low (a i j k:K) : (addr a i j k:K)=a:=put_cast _ _
theorem lt (a i j k:K) : addr a i j k<81 :=
  put_lt (a:=3) a (put_lt (a:=2) i (put_lt (a:=1) j (ZMod.val_lt k)))

structure Group (z:ℕ→ℤ) (a:K) (p:ℤ) where
  digit : K→K→Bool→K
  apart : ∀ i j,digit i j false≠digit i j true
  e : Map
  f : Map
  tail : K→K→Bool→ℤ
  data : ∀ i j t,z (addr a i j (digit i j t)) =
      p+81*(e i j).val+243*(f i j).val+729*tail i j t

namespace Group
variable (G:Group z a p)
def point (i j:K) (t:Bool) := addr a i j (G.digit i j t)
def slope (i j:K) : K := ((G.tail i j true:K)-G.tail i j false)/
   (G.digit i j true-G.digit i j false)
def fn (M:K×K×Bool):=G.point M.1 M.2.1 M.2.2
theorem hit (i j:K) (t:Bool) : (G.point i j t:K)=a:=low _ _ _ _
theorem small (i j:K) (t:Bool) : G.point i j t<81:=lt _ _ _ _
theorem read (i j:K) (t:Bool):z (G.point i j t)=
    p+81*(G.e i j).val+243*(G.f i j).val+729*G.tail i j t:=G.data i j t

theorem inject : Function.Injective G.fn:=by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩ h
  simp only [fn,point,addr] at h
  have U:=congrArg (fun n=>n/3) h
  simp only [put_div] at U
  have E:i=k:=by simpa only [put_cast] using congrArg (fun n:ℕ=>(n:K)) U
  have V:=congrArg (fun n=>n/3) U
  simp only [put_div] at V
  have F:j=l:=by simpa only [put_cast] using congrArg (fun n:ℕ=>(n:K)) V
  subst k l
  have H:=congrArg (fun n=>n/3) V
  simp only [put_div] at H
  have r:=ZMod.val_injective 3 H
  have v:=G.apart i j
  cases t <;> cases s <;> first | rfl | exact (v r).elim | exact (v r.symm).elim

theorem separate (i j:K) (t:Bool) (k l:K) (s:Bool) (ne:i≠k) :
    G.point i j t≠G.point k l s:=by
  intro h
  have c:=G.inject (a₁:=(i,j,t)) (a₂:=(k,l,s)) h
  exact ne (congrArg Prod.fst c)

theorem reserve (cost:ℕ→ℕ) (B:Finset ℕ) (h:∀y∈B,y<81 ∧ (y:K)≠a)
    (credit:∀ y∈B,1≤cost y) :
    #B+(∑i:K,∑j:K,∑t:Bool,cost (G.point i j t))≤∑y∈range 81,cost y:=by
  let S:=univ.image G.fn
  have D:Disjoint B S:=by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨⟨i,j,t⟩,_,rfl⟩:=mem_image.mp h2
    exact (h _ h1).2 (G.hit i j t)
  have L:B∪S⊆range 81:=by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with g|g
    · exact (h _ g).1
    obtain ⟨⟨i,j,t⟩,_,rfl⟩:=mem_image.mp g
    exact G.small i j t
  have Q:=sum_le_sum_of_subset_of_nonneg (f:=cost) L (fun _ _ _=>Nat.zero_le _)
  rw [sum_union D] at Q
  have R:#B≤∑y∈B,cost y:=by simpa using sum_le_sum credit
  apply le_trans _ Q
  apply Nat.add_le_add R
  unfold S
  rw [sum_image G.inject.injOn,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,fn,le_refl]

#print axioms reserve
end Group

end Torus.Pencil.Fuse

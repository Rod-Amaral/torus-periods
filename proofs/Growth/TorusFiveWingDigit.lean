import TorusFiveWingMass
import TorusFiveWingBridge
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def addDigit (p:ℤ) (d:ℕ) (u:K) := p+3^(d+2)*u.val
def take (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (j:K):Finset K:=
   univ.filter (fun k:K=>z (addr h i j k) ≡ p [ZMOD (3:ℤ)^(d+2)])
def part (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (j u:K):Finset K:=
   take z h i (addDigit p d u) (d+1) j
def arr (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) : Map':=fun j u=> #(part z h i p d j u)

theorem keep (p:ℤ) (d:ℕ) (u:K):p ≡ addDigit p d u [ZMOD (3:ℤ)^(d+2)]:=by
  exact Int.modEq_iff_dvd.mpr ⟨u.val,by unfold addDigit;ring⟩

theorem mem (H:k∈part z h i p d j u):
    ∃n:ℤ,z (addr h i j k)=p+3^(d+2)*((u.val:ℤ)+3*n):=by
  obtain ⟨n,g⟩:=Int.modEq_iff_dvd.mp (mem_filter.mp H).2.symm
  refine ⟨n,?_⟩
  rw [show d+1+2=d+2+1 by omega,pow_succ] at g
  unfold addDigit at g
  linear_combination g

theorem parent (H:k∈part z h i p d j u):k∈take z h i p d j:=by
  obtain ⟨n,g⟩:=mem H
  exact mem_filter.mpr ⟨mem_univ _,(Int.modEq_iff_dvd.mpr ⟨(u.val:ℤ)+3*n,by rw [g];ring⟩).symm⟩

theorem diff (H:k∈part z h i p d j u) (L:l∈part z h i p d j v)
    (n:u≠v):k≠l:=by
  rintro rfl
  obtain ⟨s,e⟩:=mem H
  obtain ⟨t,f⟩:=mem L
  have E: (u.val:ℤ)+3*s=v.val+3*t:=
    mul_left_cancel₀ (by positivity:(3:ℤ)^(d+2)≠0) (add_left_cancel (e.symm.trans f))
  have Q:=congrArg (fun x:ℤ=>(x:K)) E
  simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_mul,
    Int.cast_ofNat,show (3:K)=0 by decide,zero_mul,add_zero] at Q
  exact n Q

theorem cover (H:k∈take z h i p d j):∃u:K,k∈part z h i p d j u:=by
  obtain ⟨s,e⟩:=Int.modEq_iff_dvd.mp (mem_filter.mp H).2.symm
  let u:K:=(s:K)
  have E:(s:ℤ) ≡ u.val [ZMOD 3]:=by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
    simp [u]
  obtain ⟨v,V⟩:=Int.modEq_iff_dvd.mp E
  refine ⟨u,mem_filter.mpr ⟨mem_univ _,Int.modEq_iff_dvd.mpr ⟨v,?_⟩⟩⟩
  rw [show d+1+2=d+2+1 by omega,pow_succ]
  unfold addDigit
  linear_combination (3:ℤ)^(d+2)*V-e

theorem total (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (j:K):
   arr z h i p d j 0+arr z h i p d j 1+arr z h i p d j 2= #(take z h i p d j):=by
  have S (u v:K) (n:u≠v):Disjoint (part z h i p d j u) (part z h i p d j v):=
    disjoint_left.mpr (fun _ x y=>diff x y n rfl)
  unfold arr
  rw [←card_union_of_disjoint (S _ _ (by decide)),←card_union_of_disjoint
      (disjoint_union_left.mpr ⟨S _ _ (by decide),S _ _ (by decide)⟩)]
  congr 1
  ext k
  rw [mem_union,mem_union]
  constructor
  · rintro ((H|H)|H) <;> exact parent H
  intro H
  obtain ⟨u,U⟩:=cover H
  rcases digits u with rfl|rfl|rfl <;> tauto

theorem line_size (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (j:K):
   arr z h i p d j 0+arr z h i p d j 1+arr z h i p d j 2≤3:=by
  rw [total]
  exact (card_le_univ _).trans (ZMod.card 3).le

#print axioms total

end Torus.Pencil.Fuse.Wing

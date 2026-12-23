import TorusFiveArborZipRed
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

variable {s f g:ℕ}

def Fork (k x y u:ℕ):Prop:=
  ∃i<k,(2:ℤ)^(i+1)∣(y:ℤ)-x ∧ Exact 2 i ((u:ℤ)-x)

theorem Fork.more (F:Fork k x y u):Fork (k+1) x y u:=by
  obtain ⟨i,I,J⟩:=F
  exact ⟨i,by omega,J⟩

theorem fork (k x y u:ℕ):
    ((2:ℤ)^k∣(y:ℤ)-x ∧ (2:ℤ)^k∣(u:ℤ)-x) ∨
    Fork k x y u ∨ Fork k y u x ∨ Fork k u x y:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rcases ih with ⟨V,W⟩|G|G|G
    · obtain ⟨l,L⟩:=V
      obtain ⟨m,M⟩:=W
      have A:((2:ℤ)^(k+1)∣(y:ℤ)-x) ↔ (2:ℤ)∣l:=by
        rw [L,pow_succ,Int.mul_dvd_mul_iff_left (by positivity)]
      have B:((2:ℤ)^(k+1)∣(u:ℤ)-x) ↔ (2:ℤ)∣m:=by
        rw [M,pow_succ,Int.mul_dvd_mul_iff_left (by positivity)]
      have U:(u:ℤ)-y=2^k*(m-l):=by linear_combination M-L
      by_cases D:(2:ℤ)∣l
      · by_cases T:(2:ℤ)∣m
        · exact .inl ⟨A.mpr D,B.mpr T⟩
        exact .inr (.inl ⟨k,by omega,A.mpr D,⟨m,M⟩,mt B.mp T⟩)
      have V:Exact 2 k ((x:ℤ)-y):=by
        rw [Exact,←neg_sub (y:ℤ) x,Int.dvd_neg,Int.dvd_neg]
        exact ⟨⟨l,L⟩,mt A.mp D⟩
      by_cases T:(2:ℤ)∣m
      · right;right;right
        refine ⟨k,by omega,?_,?_⟩
        · rw [←neg_sub (u:ℤ) x,Int.dvd_neg]
          exact B.mpr T
        rw [Exact,←neg_sub (u:ℤ) y,Int.dvd_neg,Int.dvd_neg,U,Nat.cast_ofNat,pow_succ,
          Int.mul_dvd_mul_iff_left (by positivity)]
        exact ⟨dvd_mul_right _ _,by omega⟩
      right;right;left
      refine ⟨k,by omega,?_,V⟩
      rw [U,pow_succ]
      exact mul_dvd_mul_left _ (by omega)
    · exact .inr (.inl G.more)
    · exact .inr (.inr (.inl G.more))
    exact .inr (.inr (.inr G.more))

theorem turn (L:Line m n P Q R):Line m n Q R P:=by
  obtain ⟨r,s,x,y,E,F,G,I⟩:=L
  refine ⟨s-r,-r,x,y,?_,?_,?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using G.sub E
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using I.sub F
  · simpa only [neg_sub,neg_mul] using E.neg
  simpa only [neg_sub,neg_mul] using F.neg

end Interleave

end Torus.Chain.Canopy

import TorusFiveArborSumCell
import TorusFivePrimeReserve
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}


def Follows (p m:ℕ) (F G:ι→ℤ) (E:Finset ι) :=
  ∀u∈E,∀v∈E,∀j≤m,(p:ℤ)^j∣F v-F u → (p:ℤ)^j∣G v-G u

def bill (p:ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,s=>(p-1)*(s/p)+p*bill p n (s/p)

def spot (F G:ι→ℤ) (u:ι):Point:=(G u,F u)

variable [DecidableEq ι]

theorem covered (C:Clear p m F G E) (U:u∈E) :
    ∑ v∈E.erase u,long p m (spot F G u) (spot F G v) ≤ p^m := by
  unfold long Shear.hits spot
  rw [sum_comm]
  have small (t:Fin (p^m)) :
      (∑ v∈E.erase u, if G v-G u≡(t.val:ℤ)*(F v-F u) [ZMOD (p^m:ℕ)] then 1 else 0 : ℕ) ≤ 1 := by
    rw [←card_filter]
    apply card_le_one.mpr
    intro v V w W
    obtain ⟨A,B⟩:=mem_filter.mp V
    obtain ⟨D,H⟩:=mem_filter.mp W
    have H₀ (x:ι) (P:G x-G u≡(t.val:ℤ)*(F x-F u) [ZMOD (p^m:ℕ)]) :
        On p m F G x t.val (G u-t.val*F u):=by
      rw [Int.natCast_pow] at P
      unfold On
      convert P.add_right (G u) using 1 <;>ring
    obtain ⟨vu,V⟩:=mem_erase.mp A
    obtain ⟨wu,W⟩:=mem_erase.mp D
    by_contra Z
    exact C _ U _ V _ W vu.symm wu.symm Z _ _ (H₀ u (by simp)) (H₀ v B) (H₀ w H)
  simpa using sum_le_sum (s:=univ) (fun t _=>small t)

theorem leafLong (Q:Follows p m F G E) (U:u∈E)
    (B:∀v∈E,(p:ℤ)^m∣F v-F u) :
    p^m*(E.card-1) ≤ ∑ v∈E.erase u,long p m (spot F G u) (spot F G v) := by
  rw [←card_erase_of_mem U,mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v V
  have W:=(mem_erase.mp V).2
  have M (t:Fin (p^m)):G v-G u≡(t.val:ℤ)*(F v-F u) [ZMOD (p^m:ℕ)]:=by
    rw [Int.modEq_iff_dvd,Int.natCast_pow]
    exact dvd_sub (dvd_mul_of_dvd_right (B v W) _) (Q _ U _ W _ le_rfl (B v W))
  simp only [long,Shear.hits,spot,M,↓reduceIte]
  simp

end Torus.Compression.Pivot.Majority.Rays.Fan

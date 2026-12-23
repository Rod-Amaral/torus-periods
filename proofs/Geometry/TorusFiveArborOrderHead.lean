import TorusFiveArborPeaks729
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

theorem fullHead (H:Feasible p (a+1) n z) (v:Tint p (a+1) d z f)
    (diff:Moves p (a+1) f) (C:First p a f) (nr:r≠0):
    ∃i:F,p^a≤cross a d r z i 0:=by
  let c:F→F:=fun i=>f (put i 0)
  have L (i:F):Solid p a (f ∘ put i) (c i):=C i
  have P:=Nat.pow_pos (prime p).pos (n:=a)
  have D:Active c:=C.shift diff
  have I (i:F):Set.InjOn (slope c i) ↑(outside c i):=by
    intro j hj l hl he
    have ji:j≠i:=fun u=>(mem_filter.mp hj).2 (congrArg c u)
    have li:l≠i:=fun u=>(mem_filter.mp hl).2 (congrArg c u)
    by_contra jl
    exact v.no_double H (i:=i) (A:=c i) ⟨0,P,rfl⟩ (L j).many (L l).many ji li jl
      (slope_ne hj) (div_mul_cancel₀ _ (sub_ne_zero.mpr ji)).symm
      (by rw [he];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm)
  obtain ⟨i,j,hj,G⟩:=all_slopes D I nr
  have ji:j≠i:=fun u=>(mem_filter.mp hj).2 (congrArg c u)
  have R:c j-c i=r*(j-i):=by rw [←G];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ji)).symm
  have B:=v.count P (show f (put i 0)=c i from rfl) ji R
  rw [groupSize,filter_true_of_mem (fun x hx=>(L j) x (mem_range.mp hx)),card_range] at B
  exact ⟨i,B.trans (single_le_sum (f:=mass p a d z i 0 r) (fun _ _=>Nat.zero_le _) (mem_univ j))⟩

theorem halfHead (H:Feasible p (a+1) n z) (P:Prefix p (a+1) d z)
    (B:¬Prefix p (a+1) (d+1) z) (nr:r≠0):
    ∃i:F,∃x<p^a,p^a≤2*cross a d r z i x:=by
  by_contra! L
  have det:=first_if_children H.lip (fun i=>(P.thin_step H.lip L i).2)
  obtain ⟨f,v⟩:=P.tint
  have C:First p a f:=by
    intro i x hx
    have Y:=Nat.pow_pos (prime p).pos (n:=a)
    apply (v.diff (put_lt i hx) (put_lt i Y)).mpr
    apply det _ (put_lt i hx) _ (put_lt i Y)
    rw [dx,pow_one]
    exact dvd_mul_right _ _
  obtain ⟨i,U⟩:=fullHead H v (v.moves B) C nr
  have:=L i 0 (Nat.pow_pos (prime p).pos)
  omega

#print axioms fullHead
#print axioms halfHead

end Orders

end Depth

end Torus.Pencil.Arbor

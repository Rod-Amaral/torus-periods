import TorusFiveArborTallPay
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}


namespace Tall
open Torus.Shear
variable {f:ι→Point} {M N:ℕ} {S:Finset ι} {r:ℤ} {A B:Point}

theorem restricted {g:Fin k→Point} (P:p.Prime) (M:0<m) (C:Cap (p^m) n g)
    {i:Fin k} {T:Finset (Fin k)} (L:i∉T)
    (Q:∀j∈T,∃l<m,Torus.Tree.Exact p l ((g j).1-(g i).1) ∧ (p:ℤ)^l∣(g j).2-(g i).2):
    (∑j∈T,long p m (g i) (g j))≤p^m-p^(m-1):=by
  unfold long hits
  rw [sum_comm]
  let R (t:Fin (p^m)) (j:Fin k):=(g j).1-(g i).1≡(t.val:ℤ)*((g j).2-(g i).2) [ZMOD (p^m:ℕ)]
  have K:∀t:Fin (p^m),(∑j∈T,if R t j then 1 else 0 : ℕ) ≤ if t∈units p m then 1 else 0:=by
    intro t
    rw [←card_filter]
    split
    · apply card_le_one.mpr
      intro u U v V
      obtain ⟨X,A⟩:=mem_filter.mp U
      obtain ⟨Y,B⟩:=mem_filter.mp V
      by_contra D
      exact C i u v (fun e=>L (e.symm ▸ X)) (fun e=>L (e.symm ▸ Y)) D
        ⟨(g u).2-(g i).2,(g v).2-(g i).2,t.val,1,
          by rw [mul_comm];exact A,by simp,by rw [mul_comm];exact B,by simp⟩
    rename_i X
    apply Nat.le_of_eq
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro j J
    obtain ⟨U,W⟩:=mem_filter.mp J
    exact X (mem_filter.mpr ⟨mem_univ _,unit_only (A:=g i) (B:=g j) (Q _ U) W⟩)
  have D:=sum_le_sum (s:=univ) (fun t _=>K t)
  rw [←card_filter,filter_mem_eq_inter,univ_inter,(sizes P M).1] at D
  exact D

end Tall

end Torus.Compression.Pivot.Majority.Rays.Fan

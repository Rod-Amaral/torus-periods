import TorusFiveArborOrbitRayStrict
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


theorem Board.used_count (h:Board b U f w):
    U.card≤(rich U w 1).card+(rich U w 2).card+(rich U w 3).card:=by
  have E(z:Fin t) (_:z∈univ) : (fibre U w z).card ≤
      (if z∈rich U w 1 then 1 else 0)+(if z∈rich U w 2 then 1 else 0)+
        (if z∈rich U w 3 then 1 else 0):=by
    have := h.max z
    simp only [mem_rich]
    split_ifs <;> omega
  have D:=sum_le_sum E
  have C:(∑z,(fibre U w z).card)=U.card:=by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  simpa [sum_add_distrib,C] using D

theorem Board.wide (h:Board b U f w) (T:10*3^b<3*t):
    U.card≤t+(10*3^b-1)/3:=by
  have P:=h.packing
  have C:=h.count
  by_cases L:3*(rich U w 2).card<10*3^b
  · omega
  have A:rich U w 1⊆rich U w 2:=by
    intro z Z
    obtain ⟨i,J⟩:=card_pos.mp (mem_rich.mp Z)
    obtain ⟨Y,E⟩:=mem_fibre.mp J
    by_contra D
    apply L
    exact h.strict Y (fun R=>D (E ▸ (mem_filter.mp R).2))
  have J:=h.used_count
  have:=card_le_card A
  omega

def fullLimit (b t:ℕ):=min (limit b t) (t+(10*3^b-1)/3+if 3*t=10*3^b then 1 else 0)

theorem Form.best (H:Form b t N):N≤fullLimit b t:=by
  have C:=H.ceiling
  apply le_min C
  by_cases L:10*3^b<3*t
  · obtain ⟨f,w,B⟩:=H
    have J:=B.wide L
    rw [card_univ,Fintype.card_fin] at J
    omega
  unfold limit at C
  split_ifs <;>omega

end Torus.Near.Trit

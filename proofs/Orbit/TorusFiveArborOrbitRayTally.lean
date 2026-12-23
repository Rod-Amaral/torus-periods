import TorusFiveArborOrbitRayCells
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

theorem unused_count (B:∀c,Thin f w c (d c) (g c)) (V:∀i∈U,w i∉univ.image g):
    2*U.card+2*(univ.image g).card≤2*t+(heavy U w).card:=by
  let T:=univ.image g
  have K (z:Fin t):(fibre U w z).card≤2:=by
    apply (B 0).remain
    exact fun i X L=>V i X (mem_image.mpr ⟨0,mem_univ _,((B 0).mark i L).symm⟩)
  have D (z:Fin t) (_:z∈univ):
      2*(fibre U w z).card+2*(if z∈T then 1 else 0)≤2+(fibre (heavy U w) w z).card:=by
    by_cases J:z∈T
    · have R:fibre U w z=∅:=eq_empty_of_forall_notMem
        (fun i A=>V i (mem_fibre.mp A).1 ((mem_fibre.mp A).2.symm ▸ J))
      rw [R,card_empty,ite_eq_left J];omega
    rw [ite_eq_right J]
    by_cases W:2≤(fibre U w z).card
    · have P:fibre U w z⊆fibre (heavy U w) w z:=by
        intro i Y
        obtain ⟨X,E⟩:=mem_fibre.mp Y
        exact mem_fibre.mpr ⟨mem_filter.mpr ⟨X,E.symm ▸ mem_rich.mpr W⟩,E⟩
      have:=card_le_card P
      have:=K z
      omega
    omega
  have Q:=sum_le_sum D
  unfold fibre at Q
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at Q
  simpa [T,mul_comm] using Q

theorem thin_count (H:Rainbow 3 (3^(b+1)) f w) (A:3≤Fintype.card I)
    (B:∀c,Thin f w c (d c) (g c)):
    Fintype.card I≤2*t+2 ∧ 2*Fintype.card I≤2*t+6+3*3^b:=by
  constructor
  · have L:=(B 0).twice univ univ (by intros;exact mem_univ _)
    rwa [card_univ,card_univ,Fintype.card_fin] at L
  let V:=univ.filter fun i=>w i∉univ.image g
  have V₁:∀i∈V,w i∉univ.image g:=fun _ J=>(mem_filter.mp J).2
  have X:=unused H A B V₁
  have Y:=unused_count B V₁
  have Z:=marked B
  have C:=card_filter_add_card_filter_not (s:=univ) (fun i=>w i∈univ.image g)
  rw [card_univ] at C
  unfold V at X Y
  omega

end Torus.Near.Trit

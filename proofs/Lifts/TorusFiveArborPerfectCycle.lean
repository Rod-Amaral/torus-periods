import TorusFiveArborPerfectFive
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}

namespace Five
variable {i l h:Fin 5} {B:Finset (Dir p)}


def Model (R:Fin 5→Fin 5→Prop) :=
  ∀i l:Fin 5,i≠l → (R i l ↔ edge i l)

def Fails (R:Fin 5→Fin 5→Prop) :=
  Bound R univ (fun _=>1) 2 ∧ ¬ Layers R univ (fun _=>1) 2

theorem Model.both {R:Fin 5→Fin 5→Prop} (A:Model R) :
    Bound R univ (fun _=>1) 2 ∧ Bound (Opp R) univ (fun _=>1) 2:=by
  constructor
  · intro S _ C
    simp only [sum_const,smul_eq_mul,mul_one]
    by_contra! L
    obtain ⟨i,l,h,X,Y,Z,I,J,K⟩:=two_lt_card_iff.mp L
    exact (cycle i l h I J K).1 ⟨(A i l I).mp (C _ X _ Y I),
      (A i h J).mp (C _ X _ Z J),(A l h K).mp (C _ Y _ Z K)⟩
  intro S _ C
  simp only [sum_const,smul_eq_mul,mul_one]
  by_contra! L
  obtain ⟨i,l,h,X,Y,Z,I,J,K⟩:=two_lt_card_iff.mp L
  exact (cycle i l h I J K).2 ⟨mt (A i l I).mpr (C _ X _ Y I),
    mt (A i h J).mpr (C _ X _ Z J),mt (A l h K).mpr (C _ Y _ Z K)⟩

theorem blocked' [Fintype ι] (Z:Fintype.card ι=5)
    (H:Bound (Opp R) univ (fun _=>1) 2) :
    ¬ Layers R univ (fun _=>1) 2 := by
  rintro ⟨C,B,A⟩
  have K:=sum_congr (s₁:=univ) (s₂:=univ) rfl A
  have L (j) (J:j∈range 2) :
      (∑i:ι,if i∈C j then 1 else (0:ℕ)) ≤ 2 := by
    rw [←sum_filter,show univ.filter (fun i=>i∈C j) = C j by ext;simp]
    exact H _ (subset_univ _) (B _ (mem_range.mp J)).2
  have Q:=sum_le_sum L
  rw [sum_comm,K] at Q
  norm_num [Z] at Q

theorem blocked {R:Fin 5→Fin 5→Prop} (H:Bound (Opp R) univ (fun _=>1) 2) :
    ¬ Layers R univ (fun _=>1) 2 := blocked' (Fintype.card_fin 5) H

theorem failure {R:Fin 5→Fin 5→Prop} (V:Model R ∨ Model (Opp R)) : Fails R :=by
  rcases V with A|A
  · exact ⟨A.both.1,blocked A.both.2⟩
  obtain ⟨L,K⟩:=A.both
  rw [opp_opp] at K
  exact ⟨K,blocked L⟩

end Five

end Torus.Decomposition

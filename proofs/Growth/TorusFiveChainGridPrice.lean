import TorusFiveChainGridCodes
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable (B:Board) {i j k:I23} {r d:ℤ}

def Board.size := (B.band 0).card
def Board.next (i:I23):= B.part (B.x i%2) ((B.y i+2)%4)

theorem Board.neighbor (h:B.y i%2=0) :
    (B.band 1).card + 2*(B.next i).card≤16:=by
  have E:∀j∈B.next i,(B.y j%2=0 ∧ B.x j%2=B.x i%2) ∧ B.y j%4=(B.y i+2)%4:=
    fun j hj=>(B.part_mem _ _ _).mp hj
  have q:= B.spend i (B.next i) (fun u=>by have:=E i u;omega)
    (fun j hj=>(E j hj).1.1.trans h.symm) 1 (by omega)
  refine le_trans (Nat.add_le_add_left ?_ _) q
  calc
    _ = ∑ _j∈B.next i, (2:ℕ):=by simp [mul_comm]
    _ ≤ _ :=sum_le_sum fun j hj=>by
      have:=E j hj
      exact (B.rules i j).2.1 (by omega) (by omega) (by omega)

theorem Board.neighbor_pair (h:B.y i%2=0) (g:B.y j%4=B.y i%4) (ne:i≠j) :
    (B.band 1).card + (B.cost i j+2*(B.next i).card)≤16:=by
  have E:∀k∈B.next i,(B.y k%2=0 ∧ B.x k%2=B.x i%2) ∧ B.y k%4=(B.y i+2)%4:=
    fun k hk=>(B.part_mem _ _ _).mp hk
  have l:j∉B.next i:=fun u=>by have:=E j u;omega
  have z:i∉B.next i:=fun u=>by have:=E i u;omega
  have q:= B.spend i (insert j (B.next i)) (by simp [ne,z])
    (by intro k hk;rcases mem_insert.mp hk with rfl|u
        · omega
        exact (E k u).1.1.trans h.symm) 1 (by omega)
  rw [sum_insert l] at q
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _) q
  calc
    _ = ∑ _k∈B.next i,(2:ℕ):=by simp [mul_comm]
    _ ≤ _ :=sum_le_sum fun k hk=>by
      have:=E k hk
      exact (B.rules i k).2.1 (by omega) (by omega) (by omega)

theorem Board.opposite (p:i∈B.part r d) : B.next i=B.part r (2-d):=by
  rw [B.part_mem] at p
  unfold next
  rw [p.1.2,show (B.y i+2)%4=2-d by omega]

theorem Board.cap_part (a:0<(B.part r d).card) :
    (B.band 1).card + 2*(B.part r (2-d)).card≤16:=by
  obtain ⟨i,h⟩:=card_pos.mp a
  rw [←B.opposite h]
  exact B.neighbor ((B.part_mem _ _ _).mp h).1.1

theorem Board.costly (d:9≤(B.band 1).card) (ii:B.y i%2=0) (jj:B.y j%2=0)
    (kk:B.y k%2=0) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (x:B.x j%4=B.x i%4) (x':B.x k%4=B.x i%4)
    (y:B.y j%4=B.y i%4) (y':B.y k%4=B.y i%4) : B.y j%8=B.y i%8 ∧ B.y k%8=B.y i%8:=by
  have q {a b c:I23} (p:B.y a%2=0) (r:B.y b%2=0) (s:B.y c%2=0) (ab:a≠b) (ac:a≠c) (bc:b≠c)
      (u:B.x b%4=B.x a%4) (v:B.x c%4=B.x a%4)
      (w:B.y b%4=B.y a%4) (z:B.y c%4=B.y a%4)
      (l:B.y b%8≠B.y a%8) (m:B.y c%8≠B.y a%8) : False:=by
    have e:=(B.rules a b).2.2.1 u w l
    have f:=(B.rules a c).2.2.1 v z m
    have t:=B.two ab ac bc (r.trans p.symm) (s.trans p.symm) p
    omega
  by_cases a:B.y j%8=B.y i%8
  · exact ⟨a,by
      by_contra e
      exact q kk ii jj ik.symm jk.symm ij x'.symm (x.trans x'.symm) y'.symm
        (y.trans y'.symm) (Ne.symm e) (by omega)⟩
  by_cases b:B.y k%8=B.y i%8
  · exact False.elim (q jj ii kk ij.symm jk ik x.symm (x'.trans x.symm) y.symm
      (y'.trans y.symm) (Ne.symm a) (by omega))
  exact False.elim (q ii jj kk ij ik jk x x' y y' a b)

end

end Torus.Chain

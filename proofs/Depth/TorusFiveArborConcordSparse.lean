import TorusFiveArborConcordRows
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

open Torus.Pencil.Fuse.Arbor

theorem eight_of_nine {c K:ℕ} (H:Feasible 3 (a+3) (2*(a+3)+c) z)
    (ha:0<a) (kp:0<K) (ks:K≤a+1)
    (bound:∀v:ℕ,K≤v → v≤a+2 → 2*v+c≤heightIndex 3 v)
    (large:4*3^(3*(K-1+c)+4)≤3+2*(a+1)):
    ¬Active (root 3 z) ∧ EightCells (a+1) z:=by
  have flat:¬Active (root 3 z):=by
    intro M
    have :=length_limit (a:=a+1) H M kp (by omega) bound
    omega
  have Q:=bound (a+1+1) (by omega) le_rfl
  refine ⟨flat,?_⟩
  rw [show 2*(a+3)+c=2*(a+2)+c+1+1 by omega] at H
  by_cases live:∃i:ZMod 3,Varies z i
  · obtain ⟨i,V⟩:=live
    apply isolatedRow (i:=i) (by omega:0<a+1) H (by omega) flat
    intro l li W
    rw [show 2*(a+2)+c+1+1=2*(a+3)+c by omega] at H
    exact (two_rows_limit H flat V li W ha kp ks
      (fun v j k=>bound v j (by omega))).not_ge large
  exact isolatedRow (by omega:0<a+1) H (by omega) flat
    (i:=0) (fun l _ W=>live ⟨l,W⟩)

theorem sparse_square {A:ℕ} (L:2324522935≤A) (H:Feasible 3 A (2*A+2) z):
    ¬Active (root 3 z) ∧ EightCells (A-2) z:=by
  obtain ⟨a,E⟩:=Nat.exists_eq_add_of_le (show 3≤A by omega)
  rw [add_comm] at E
  subst A
  rw [show a+3-2=a+1 by omega]
  exact eight_of_nine H (by omega) (by decide:0<4) (by omega)
    (fun v j _=>ternaryLower j) (by norm_num;omega)
end Torus.Pencil.Arbor.Depth

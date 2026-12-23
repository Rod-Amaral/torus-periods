import TorusFiveShapeFour
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

variable (P:Layer 2)

theorem Layer.no_affine (h:2≤x) (hx:x<4) :
    ¬ (4:ℤ) ∣ P.z x-P.z 0-x*(P.z 1-P.z 0) := by
  intro d
  apply P.ok.free 0 (by decide) 1 (by decide) x hx (by decide) (by omega) (by omega)
  refine ⟨1,x,1,2*(P.z 1-P.z 0),by simp [Torus.Tree.pt],?_,by simp [Torus.Tree.pt],?_⟩
  · simp [Torus.Tree.pt,mul_sub]
  change 2*P.z x-2*P.z 0≡(x:ℤ)*(2*(P.z 1-P.z 0)) [ZMOD 8]
  rw [mul_left_comm,Int.modEq_iff_dvd]
  omega

def Layer.digit (x:ℕ) : Fin 4 := ⟨(P.z x).toNat,by have g:=P.lim x;norm_num at g;omega⟩

theorem Layer.base_form : base (P.digit 0) (P.digit 1)=P := by
  have g : ∀ i:ℕ,0≤P.z i ∧ P.z i<4:=P.lim
  have g0:=g 0
  have g1:=g 1
  have g2:=g 2
  have g3:=g 3
  have even : (2:ℤ)∣P.z 2-P.z 0:=P.ok.lip (i:=1) (x:=0) (y:=2) (by decide)
  have odd : (2:ℤ)∣P.z 3-P.z 1:=P.ok.lip (i:=1) (x:=1) (y:=3) (by decide)
  have u:=P.no_affine (by decide:2≤2) (by decide)
  have v:=P.no_affine (by decide:2≤3) (by decide)
  norm_num at u v
  apply Layer.ext
  intro x
  rw [←P.rep x,← (base (P.digit 0) (P.digit 1)).rep x]
  have lt:=Nat.mod_lt x (by decide:0<2^2)
  generalize x%2^2=k at lt ⊢
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [base,quartet,digit] <;> omega

def baseEquiv : Fin 4 × Fin 4 ≃ Layer 2 where
  toFun p:=base p.1 p.2
  invFun P:=(P.digit 0,P.digit 1)
  left_inv p:=by
    obtain ⟨u,v⟩:=p
    apply Prod.ext <;> apply Fin.ext <;> norm_num [Layer.digit,base,quartet] <;> omega
  right_inv P:=P.base_form

theorem layer_count (a:ℕ) : Nat.card (Layer (a+2))=2^(7*2^a-3) := by
  induction a with
  | zero =>
    rw [show 0+2=2 by decide,←Nat.card_congr baseEquiv,Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_fin];decide
  | succ a ih =>
    rw [show a+1+2=a+3 by omega,←Nat.card_congr (branchEquiv a),Nat.card_prod,
      Nat.card_fun,Nat.card_eq_fintype_card (α:=Sign),signs,ih,
      Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card,←pow_mul,
      show (8:ℕ)=2^3 by decide,←pow_add]
    have := Nat.two_pow_pos a
    rw [pow_succ 2 a]
    congr 1
    omega

#print axioms Layer.base_form
#print axioms baseEquiv
#print axioms layer_count
end Torus.Dyadic

import TorusFiveArborBranchRayMomentConnect
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tide
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment

theorem cycle (u:F) (V:u≠0) (k:F→ℕ) (S:∀a:F,k a=k (a+u)) (a:F):k a=k 0:=by
  have E (t:ℕ):k ((t:F)*u)=k 0:=by
    induction t with
    | zero=>simp
    | succ t ih=>rw [Nat.cast_succ,add_mul,one_mul,←S,ih]
  simpa [div_mul_cancel₀ _ V] using E (a/u).val

variable {g₁:ℕ→ZMod p}

theorem rotate (D:∀y∈V,g₁ y=0 ∨ g₁ y=o) (N:o≠0) (J:u≠0)
    (Q:∀a:F,#(V.filter (fun y=>f y=a))=c)
    (P:∀a:F,#(V.filter (fun y=>f y-u*g₁ y=a))=c):
    #(V.filter (fun y=>g₁ y=0))=p*#(V.filter (fun y=>g₁ y=0 ∧ f y=0)):=by
  let L:=V.filter (fun y=>g₁ y=0)
  let K:=V.filter (fun y=>g₁ y≠0)
  let w (a:F):=#(L.filter (fun y=>f y=a))
  let v (a:F):=#(K.filter (fun y=>f y=a))
  have A (a:F):w a+v a=c:=by
    rw [←Q a]
    unfold w v L K
    rw [filter_filter,filter_filter]
    simpa [filter_filter,and_comm] using
      card_filter_add_card_filter_not (s:=V.filter (fun y=>f y=a)) (p:=fun y=>g₁ y=0)
  have B (a:F):w a+v (a+u*o)=c:=by
    rw [←P a]
    have T:=card_filter_add_card_filter_not (s:=V.filter (fun y=>f y-u*g₁ y=a)) (p:=fun y=>g₁ y=0)
    rw [←T]
    unfold w v L K
    rw [filter_filter,filter_filter,filter_filter,filter_filter]
    congr 1
    · apply congrArg Finset.card
      apply filter_congr
      intro y Y
      rcases D y Y with D|D <;>simp [D,N]
    apply congrArg Finset.card
    apply filter_congr
    intro y Y
    rcases D y Y with D|D <;>simp [D,N,sub_eq_iff_eq_add]
  have E (a:F):w a=w 0:=by
    apply cycle (u*o) (mul_ne_zero J N)
    intro s
    have :=A (s+u*o)
    have :=B s
    omega
  have Y:∑a:F,w a=#L:=by
    simp [w,sum_card_fiberwise_eq_card_filter]
  rw [←Y,sum_congr rfl (fun a _=>E a),sum_const,card_univ,ZMod.card,smul_eq_mul]
  simp [w,L,filter_filter]

end Torus.Pencil.Arbor.Depth.BranchRay.Tide

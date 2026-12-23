import TorusFiveArborBranchRayScaledFifth
namespace Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve

def ConstantClass (m t:ℕ) (f:ℕ→F):Prop :=
  ∃x:ℕ,x<3^m ∧ ∀y:ℕ,y<3^m→(3:ℤ)^t∣(y:ℤ)-x→f y=f x

theorem ConstantClass.up (H:ConstantClass m t (f ∘ put i)):
    ConstantClass (m+1) (t+1) f:=by
  obtain ⟨x,X,P⟩:=H
  refine ⟨put i x,put_lt i X,?_⟩
  intro y Y Q
  obtain ⟨l,u,U,rfl⟩:=breakdown Y
  have K:(↑(3:ℕ):ℤ)∣(put l u:ℤ)-put i x:=by
    simpa using (pow_dvd_pow _ (show 1≤t+1 by omega)).trans Q
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
    put_cast,put_cast] at K
  subst l
  rw [dx,pow_succ',Nat.cast_ofNat,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)] at Q
  exact P u U Q

theorem one_color (V:Binary (k+1) f A B)
    (Q:groupSize 3 (k+1) f A=0):ConstantClass (k+1) 0 f:=by
  have P (x:ℕ) (X:x<3^(k+1)):f x=B:=by
    apply (V x X).resolve_left
    intro K
    have H:0<groupSize 3 (k+1) f A:=card_pos.mpr
      ⟨x,mem_filter.mpr ⟨mem_range.mpr X,K⟩⟩
    omega
  have X:=Nat.pow_pos (by decide:0<3) (n:=k+1)
  exact ⟨0,X,fun y Y _=>(P y Y).trans (P _ X).symm⟩

theorem split_leaf (L:Lip 3 z) (T:Tint 3 (k+1) 0 z f) (V:Binary (k+1) f A B)
    (N:A≠B) (Q:¬ConstantClass (k+1) 0 f):Split k A 0 f:=by
  have P:groupSize 3 (k+1) f A≠0:=fun K=>Q (one_color V K)
  have R:groupSize 3 (k+1) f B≠0:=fun K=>Q (one_color V.swap K)
  obtain ⟨a,E⟩:=(Canopy.blocks (k:=k) (t:=0) L T A).multiple
  have M:=V.total N
  rw [pow_succ',E] at M
  have K:a<3:=Nat.lt_of_mul_lt_mul_left (a:=3^k) (by rw [mul_comm _ 3];omega)
  have J:a≠0:=by rintro rfl;rw [mul_zero] at E;exact P E
  rw [Split]
  rcases (show a=1 ∨ a=2 by omega) with rfl|rfl <;> simp [E,mul_comm]
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled

import TorusFiveArborTransversalFill
namespace Torus.Pencil.Arbor.Depth.Transversal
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
open Torus.Shear

theorem decompose (T:t<p^m) (b:ℕ):
    ∃j≤b,∃u<p^m,t=p^j*u ∧ ((u:ZMod p)≠0 ∨ j=b):=by
  induction b generalizing t with
  | zero=>exact ⟨0,le_rfl,t,T,by simp,.inr rfl⟩
  | succ b ih=>
    by_cases V:(t:ZMod p)=0
    · obtain ⟨u,rfl⟩:=(ZMod.natCast_eq_zero_iff t p).mp V
      have W:u<p^m:=(Nat.le_mul_of_pos_left u (prime p).pos).trans_lt T
      obtain ⟨j,J,v,U,E,B₁⟩:=ih W
      exact ⟨j+1,by omega,v,U,by rw [E,pow_succ',mul_assoc],B₁.imp_right (by omega)⟩
    exact ⟨0,Nat.zero_le _,t,T,by simp,.inl V⟩

omit [Fact p.Prime] in
theorem reduce_fit {X Z:ℤ} (L:fits p m (j+D) u X Z):
    fits p m D (p^j*u) X Z:=by
  rw [fits,Nat.cast_mul,Nat.cast_pow,←mul_assoc,←pow_add,add_comm D j]
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:m+D≤m+(j+D))) L

omit [Fact p.Prime] in
theorem symmetric (p m d t:ℕ) (z:ℕ→ℤ):
    partner p m d t z x y↔partner p m d t z y x:=by
  have K (x y:ℕ) (H:partner p m d t z x y):partner p m d t z y x:=by
    refine ⟨H.1.symm,?_⟩
    simpa only [fits,←mul_neg,neg_sub] using Int.ModEq.neg H.2
  exact ⟨K _ _,K _ _⟩

def Full (p m b D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Prop:=
  ∀w∈Torus.Tree.Allowed p (b+1),p^(m-1)≤load m (w.1+D) w.2 z x

theorem Full.pairs (G:Full p (a+1) b D z x)
    (H:Free p (a+1) (p^n) z) (J:n≤a+1+(b+D+1)) (X:x<p^(a+1))
    (W:j≤b) (T:u<p^(a+1)) (R:(u:ZMod p)≠0 ∨ j=b):
    (∑y∈range (p^(a+1)),if partner p (a+1) (j+D) u z x y then 1 else 0 : ℕ)=1:=by
  have L:(j,(u:ZMod p))∈Torus.Tree.Allowed p (b+1):=
    allowed_iff.mpr ⟨by omega,R.imp_right (by omega)⟩
  have K:=G _ L
  simp only [Nat.add_sub_cancel] at K
  exact filled (d:=j+D) (ρ:=(u:ZMod p)) H X (R.imp_right (by omega)) K T rfl
end Torus.Pencil.Arbor.Depth.Transversal

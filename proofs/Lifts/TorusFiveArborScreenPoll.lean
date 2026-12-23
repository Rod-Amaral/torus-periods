import TorusFiveArborScreenPairs
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Screen
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {u₀ v₀:ℕ→ℤ} {c:ℕ→ℕ}

noncomputable def pick (p a k d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):ℤ:=
  poll p (a+1) k d z (x%p^(a+1))

theorem chosen (X:x<p^(a+1)):Winner p (a+1) k d z x (pick p a k d z x):=by
  rw [pick,Nat.mod_eq_of_lt X]
  exact result X

theorem picked (a k d:ℕ) (H:Lip p z):Lip p (pick p a k d z):=by
  have P:Preserve p (a+1) (pick p a k d z) (pick p a k d z) (fun _=>0):=
    fun _ _=>Int.ModEq.refl _
  apply Prune.lip (k:=k) P H (fun _ X=>(chosen X).1)
  intro x
  simp only [pick,Nat.mod_mod]

omit [Fact p.Prime] in
theorem active_back (P:Low p a d z w) (X:x<p^(a+1)) (A:Active p a d w x S):
    Active p a d z x S:=by
  obtain ⟨i,Y,j,Z,I,J,K,M,N⟩:=A
  exact ⟨i,Y,j,Z,I,J,K,((P _ Y).sub (P _ X)).symm.trans M,
    ((P _ Z).sub (P _ X)).symm.trans N⟩

omit [Fact p.Prime] in
theorem demand_eq (P:Low p a d z w) (X:x<p^(a+1)):
    demand p a d w x=demand p a d z x:=by
  have A:Busy p a d w x ↔ Busy p a d z x:=
    ⟨fun ⟨_,V⟩=>⟨_,active_back P X V⟩,fun ⟨_,V⟩=>⟨_,active_back (reverse P) X V⟩⟩
  simp only [demand,A]

abbrev Tally (p a k d:ℕ) (z w:ℕ→ℤ) :=
  Popular p (a+1) k z w (demand p a d w)

def Check (p a d:ℕ) (w:ℕ→ℤ):Prop:=
  Apart p a d w ∧ Small p a d w ∧ Single p a d w

def Pass (p a k d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  let w:=pick p a k d z
  Tally p a k d z w ∧ Check p a d w

theorem appoint (D:0<d) (V:Tally p a k d z w):
    Low p a d w (pick p a k d z) ∧ Tally p a k d z (pick p a k d z):=by
  have A (i:ℕ) (X:i<p^(a+1)):= (chosen (p:=p) (d:=d) X).2 _ (by
    unfold demand
    split <;>omega:demand p a d w i≤d) _ (V _ X)
  have B:Low p a d w (pick p a k d z):=by
    intro i X
    have := baseline p a d w i
    exact (A i X).of_dvd (pow_dvd_pow _ (by omega))
  refine ⟨B,?_⟩
  intro i X
  rw [demand_eq B X]
  exact (V _ X).change (A i X)

theorem canonical (D:0<d):Pass p a k d z ↔ ∃w,Tally p a k d z w ∧ Check p a d w:=by
  constructor
  · exact fun E=>⟨_,E⟩
  rintro ⟨w,V,B,Q,C⟩
  obtain ⟨P,K⟩:=appoint D V
  exact ⟨K,slide P B Q C⟩

end Screen

end View

end Switch

end Torus.Compression.Repair.Prune

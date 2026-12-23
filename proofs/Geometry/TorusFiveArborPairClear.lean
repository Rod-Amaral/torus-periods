import TorusFiveArborPairLaw
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

open Orders Peaks

theorem internal (I:Within p 0 0 a z w x):
    DeepAt p a (a+1) d z x ↔ Prefix p 1 d w:=by
  rw [←lastClass I.1]
  constructor
  · intro E i hi j hj
    have B (u:ℕ) (hu:u<p^1):(p:ℤ)^(a+d) ∣ z (x+p^a*u)-z x:=
      E _ (I.lt hu) (by simp [Nat.ModEq,Nat.add_mod])
    have Q:=dvd_sub (B j hj) (B i hi)
    rw [sub_sub_sub_cancel_right,I.2 _ hi _ hj,zero_add,pow_add,
      Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at Q
    exact Q
  intro E u hu B
  have K:u=x+p^a*(u/p^a):=by
    have A:u%p^a=x:=Eq.trans B.symm (Nat.mod_eq_of_lt I.1)
    rw [←A]
    exact (Nat.mod_add_div u (p^a)).symm
  have L:u/p^a<p^1:=(Nat.div_lt_iff_lt_mul (Nat.pow_pos (prime p).pos)).mpr
    (by rwa [mul_comm,←pow_add])
  have Z:=I.2 0 (Nat.pow_pos (prime p).pos) _ L
  rw [mul_zero,add_zero,zero_add,←K] at Z
  rw [Z,pow_add]
  exact mul_dvd_mul_left _ (E 0 (Nat.pow_pos (prime p).pos) _ L)

theorem internal_last (odd:2<p) (H:Feasible p (a+1) n z) (X:x<p^a):
    ∃d,a+d+2≤n ∧ DeepAt p a (a+1) d z x ∧ ¬DeepAt p a (a+1) (d+1) z x ∧
      Clear p a d a z x:=by
  have:=H.high_odd odd
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le' (show a≤n by omega)
  obtain ⟨w,W,I⟩:=sectionGraph (a:=0) H X
  obtain ⟨d,N,P,B⟩:=earliest odd W
  have R:=localStart I W P B
  exact ⟨d,by omega,(internal I).mpr P,mt (internal I).mp B,(R.final odd H).2.1⟩

theorem DeepAt.next (odd:2<p) (H:Feasible p (a+1) n z)
    (X:x<p^a) (E:DeepAt p a (a+1) d z x):
    Clear p a d a z x ∨ DeepAt p a (a+1) (d+1) z x:=by
  obtain ⟨c,_,K,N,R⟩:=internal_last odd H X
  have L:d≤c:=le_of_not_gt (fun U=>N (E.lower U))
  rcases L.eq_or_lt with rfl|U
  · exact .inl R
  exact .inr (K.lower U)

theorem DeepAt.move (odd:2<p) (H:Feasible p (a+1) n z)
    (X:x<p^a) (Y:y<p^a) (E:DeepAt p a (a+1) d z x) (F:Fast p a (d+1) z x y):
    ∃c,Fast p a c z x y ∧ DeepAt p a (a+1) c z x:=by
  rcases E.next odd H X with R|R
  · refine ⟨d,?_,E⟩
    intro j J A T
    exact R _ (Y.trans_le (Nat.pow_le_pow_right (prime p).pos (Nat.le_succ a))) _ J A
      ⟨T,by rw [add_assoc];exact F _ J A⟩
  exact ⟨d+1,F,R⟩

#print axioms internal_last
#print axioms DeepAt.move

end Divide

end Chain

end Torus

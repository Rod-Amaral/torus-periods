import TorusFiveArborOrbitRayShedTrunk
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

variable {k m:ℕ} {h:ℤ} {U:Finset (Fin t)}


theorem combine (xy:x≠y)
    (H:∀z,funded q m ((piece F x T k z).card+(piece F y U k z).card)
      ((cash F x (piece F x T k z)).card+(cash F y (piece F y U k z)).card)):
    funded q (q*m) (T.card+U.card) ((cash F x T).card+(cash F y U).card):=by
  unfold funded at H ⊢
  have B:=sum_le_sum (s:=univ) (fun z _=>H z)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,piece_total,piece_total,
    sum_const,card_univ,ZMod.card,smul_eq_mul,sum_add_distrib,←mul_sum,
    sum_add_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
    ←mul_sum,sum_add_distrib,piece_total,piece_total] at B
  rw [mul_left_comm q 4,mul_left_comm q (2*(q+1))] at B
  exact B.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add (piece_cost F xy T k) (piece_cost F xy.symm U k)) _)) _)

theorem Trunk.child (G:Trunk F x T k h) (J:(piece F x T k c).Nonempty):
    ∃z:ℤ,z ≡ h [ZMOD (q^k:ℕ)] ∧ dig q (q^k) z=c:=by
  obtain ⟨i,I⟩:=J
  obtain ⟨A,B⟩:=mem_filter.mp I
  exact ⟨_,(G.mem i).mp A,B⟩

theorem branch_sum (odd:17≤q) (xy:x≠y)
    (A:Trunk F x T k h) (B:Trunk F y U k h)
    (K:k≤b) (M:3≤T.card) (N:3≤U.card)
    (I:∀Z W z,Trunk F x Z (k+1) z→Trunk F y W (k+1) z→
      funded q m (Z.card+W.card) ((cash F x Z).card+(cash F y W).card)):
    funded q (q*m) (T.card+U.card) ((cash F x T).card+(cash F y U).card):=by
  apply combine (k:=k) xy
  intro c
  by_cases D:∃z:ℤ,z ≡ h [ZMOD (q^k:ℕ)] ∧ dig q (q^k) z=c
  · obtain ⟨z,V,E⟩:=D
    exact I _ _ z (A.branch M K V E) (B.branch N K V E)
  have V:=(not_nonempty_iff_eq_empty.mp (mt (A.child (c:=c)) D))
  have W:=(not_nonempty_iff_eq_empty.mp (mt (B.child (c:=c)) D))
  rw [V,W,card_empty]
  exact basic odd (by omega) (by omega)

end
end Torus.Duplex.Ridge.Peel

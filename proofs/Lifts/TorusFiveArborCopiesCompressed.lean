import TorusFiveArborCopiesTensor
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

theorem compressed (hr:0<r) (hs:0<s) (ha:0<a) (co:(r*s).Coprime p)
    (T:2<tau r s):
    (∃(ι:Type) (I:Fintype ι) (f:ι→Point),@Fintype.card ι I=p^a*tau r s ∧
      Cap (r*p^a) (s*p^b) f ∧ (support r s f).card≤tau r s) ↔
      heightIndex p a+Nat.clog p (tau r s)≤b+1:=by
  rw [←optimum ha T.le,valid_iff ha T.le]
  have M:=Nat.one_lt_pow ha.ne' (prime p).one_lt
  constructor
  · rintro ⟨ι,I,f,E,H,K⟩
    have B:=spread (d:=0) hr ha co H (by omega) (by omega)
    have D:=B.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (p^a-1) K) _)
    rw [E,show p^a*tau r s=tau r s*(p^a-1)+tau r s by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel M.le,mul_comm]] at D
    exact Nat.le_of_add_le_add_left D
  intro X
  obtain ⟨F,Q⟩:=(valid_iff ha T.le).mpr X
  obtain ⟨g,G⟩:=tau_spec hr hs
  obtain ⟨f,K,L,_⟩:=tensor M T ((co.pow_right a).mul_right (co.pow_right b)) G Q
  exact ⟨Fin (tau r s)×Fin (p^a),inferInstance,f,by simp [mul_comm],K,L.le⟩

#print axioms compressed

end Torus.Projection.Box.Copies.Secant

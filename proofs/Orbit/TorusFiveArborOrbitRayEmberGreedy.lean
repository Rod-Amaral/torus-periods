import TorusFiveArborOrbitRayEmberPool
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def threshold (h:ℕ):ℕ:=8^h*(2*(cost h+1))

omit [Fact q.Prime] in
theorem pool_nonempty (Q:17≤q) (L:threshold h<q) (H:n≤h) (A:q^2≤8^n*(S.card+2*room h q)):
    0<S.card:=by
  by_contra! R
  rw [Nat.eq_zero_of_le_zero R,zero_add] at A
  have E:8^n*(2*(cost h+1))<q:=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<8) H)) L
  have U:=Nat.mul_lt_mul_of_pos_right E (show 0<q by omega)
  rw [mul_assoc,mul_assoc 2,←sq q] at U
  exact U.not_ge A

theorem reach (Q:17≤q) (L:threshold h<q) (H:n≤h):
    ∃S W:Finset (Spot q),Bank S ∧ S.card=n ∧ (∀p∈W,Fresh S p) ∧ q^2≤8^n*(W.card+2*room h q):=by
  induction n with
  | zero=>
    obtain ⟨W,R,E⟩:=initial q h
    exact ⟨∅,W,empty_bank q,rfl,R,by simpa only [pow_zero,one_mul] using E⟩
  | succ n ih=>
    obtain ⟨S,W,B,I,F₀,A⟩:=ih (by omega)
    obtain ⟨T,U,K,J,X,D⟩:=replenish Q B (show S.card<h by omega) F₀
      (pool_nonempty Q L (by omega) A)
    refine ⟨T,U,K,by omega,X,?_⟩
    rw [pow_succ 8,mul_assoc]
    exact A.trans (Nat.mul_le_mul_left _ (by omega))

theorem frames (Q:17≤q) (L:threshold h<q):Nonempty (Frame q h):=by
  obtain ⟨S,_,B,I,_⟩:=reach Q L (le_refl h)
  exact B.frame (by omega) I

end
end Torus.Duplex.Dusk

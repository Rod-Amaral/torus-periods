import TorusFiveDuoPrefix
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

theorem unique (hc:c.Prime) (ha:0<a) (s:Rigid a b p)
    (h:Uniform (a*c*p) (b*c^k*p^2) G) (cp:(a*c*(b*c^k)).Coprime (p*p^2))
    (co:(a*b).Coprime (c*c^k)) (sz:Sufficient c p) (lowHeight:c^k<p)
    (e:low p (G i)=low p (G j)) (x:col p (G i)=col p (G j)) : i=j := by
  have v:=(cp.of_dvd_left (show c*c^k∣a*c*(b*c^k) by
    rw [mul_mul_mul_comm];exact dvd_mul_left _ _))
  by_cases eq:col (a*c) (G i)=col (a*c) (G j)
  · exact (h.local_stable co v ha hc.pos (Tree.prime p).pos s i j
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp eq) e).2 x
  obtain ⟨A,u⟩:=flow_exists h co v ha hc.pos s i
  obtain ⟨B,w⟩:=flow_exists h co v ha hc.pos s j
  have t:=color_needed hc sz (u.arc h cp) (w.arc h cp)
    (clear_of u w h cp co e eq) (clear_of w u h cp co e.symm (Ne.symm eq))
  exact False.elim (lowHeight.not_ge t)

theorem required (hc:c.Prime) (ha:0<a) (hb:0<b) (s:Rigid a b p)
    (cp:(a*c*(b*c^k)).Coprime p)
    (co:(a*b).Coprime (c*c^k)) (sz:Sufficient c p) (lowHeight:c^k<p)
    (peak:tau (a*c*p) (b*c^k*p^2)=2*(a*c*p)) : 2*(a*c)≤p := by
  have hp:=(Tree.prime p).pos
  have e:= tau_spec (Nat.mul_pos (Nat.mul_pos ha hc.pos) hp)
    (Nat.mul_pos (Nat.mul_pos hb (Nat.pow_pos hc.pos (n:=k))) (Nat.pow_pos hp (n:=2)))
  rw [peak] at e
  obtain ⟨f,cap⟩:=e
  have h:Uniform (a*c*p) (b*c^k*p^2) f:=⟨Fintype.card_fin _,cap⟩
  have pp:=cp.mul_right (cp.pow_right 2)
  have w:=(h.slice pp (Nat.mul_pos ha hc.pos) hp 0).1
  have inj : Function.Injective (fun i:portion f (0:ZMod p) => low p (f i.val)) :=
    fun i j eq => Subtype.ext (unique hc ha s h pp co sz lowHeight eq
      ((part.mp i.property).trans (part.mp j.property).symm))
  have t:= Fintype.card_le_of_injective _ inj
  rwa [w,ZMod.card] at t

#print axioms required
end
end Torus.Mirror.Spin.Duo
